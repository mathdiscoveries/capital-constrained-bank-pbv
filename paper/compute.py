"""Hermetic exact rational computations for the bank equity valuation paper.

Every quantity is computed in exact rational arithmetic (`fractions.Fraction`)
with zero reads of any manuscript or metadata file. Outward-rounded decimal
bounds use exact integer floor/ceiling division on the scaled rational numerator
and denominator rather than intermediate floating-point or fixed-precision
division.
"""

# Standard Library
import ast
from decimal import Decimal
from decimal import ROUND_CEILING
from decimal import ROUND_FLOOR
from fractions import Fraction as Fr

# First Party
from ouropen_emit import Emitter

QUANT4 = Decimal('0.0001')
QUANT2 = Decimal('0.01')
WITNESS_BOX_CODE = """\
from fractions import Fraction as Fr
r0, r, lam, N = Fr(0), Fr(1, 10), Fr(21, 100), 4
c, rho, g, A0 = Fr(1, 10), Fr(3, 250), Fr(1, 5), Fr(100)
mu = [(1+lam)*((1+r0)/(1+r))**k for k in range(N+1)]
ks = max(k for k in range(N+1) if mu[k] > 1)
D = [(c*g-rho)*A0*(1+g)**(t-1) for t in range(1, N+1)]
H = [sum(D[j-1]/(1+r0)**j for j in range(1, k+1))
     for k in range(ks+2)]
pv = lambda x: (H[2]-x) - (1+lam)*(
    (1+r0)**2*(H[2]-x)/(1+r)**2
    + sum(D[t-1]/(1+r)**t for t in (3, 4)))
print(ks, mu[ks+1], H[1], pv(H[1]) - pv(H[2]))
"""
WITNESS_STATEMENTS = len(ast.parse(WITNESS_BOX_CODE).body)
WITNESS_PHYSICAL_LINES = len(WITNESS_BOX_CODE.strip().splitlines())


def dec(x: Fr, rounding: str, quant: Decimal = QUANT4) -> Decimal:
    """Render an exact rational to fixed decimals via exact integer division."""
    places = -quant.as_tuple().exponent
    if not isinstance(places, int) or places < 0:
        raise ValueError(f'Unsupported decimal quantum: {quant}')
    scaled = x * (10 ** places)
    p, q = scaled.numerator, scaled.denominator
    if rounding == ROUND_FLOOR:
        k = p // q
    elif rounding == ROUND_CEILING:
        k = -((-p) // q)
    else:
        raise ValueError(f'Unsupported rounding mode: {rounding}')
    return Decimal(k).scaleb(-places).quantize(quant)


def fmt_dec_interval(x: Fr) -> str:
    """Format exact terminating 4-decimal value or outward bracket [lo, hi]."""
    lo = dec(x, ROUND_FLOOR)
    hi = dec(x, ROUND_CEILING)
    if lo == hi:
        return f'${lo}$'
    return f'$[{lo},\\, {hi}]$'


def pct_outward(lo: Fr, hi: Fr) -> tuple[Decimal, Decimal]:
    """Return outward-rounded two-decimal percentage bounds for [lo, hi]."""
    return dec(lo * 100, ROUND_FLOOR, QUANT2), dec(hi * 100, ROUND_CEILING, QUANT2)


def fmt_fr(x: Fr) -> str:
    """Format an exact Fraction for LaTeX math mode."""
    if x.denominator == 1:
        return str(x.numerator)
    return f'{x.numerator}/{x.denominator}'


def rwa(A0: Fr, g: Fr, t: int) -> Fr:
    return A0 * ((1 + g) ** t)


def terminal_multiple(R_star: Fr, r: Fr, gT: Fr) -> Fr:
    return (R_star - gT) / (r - gT)


def core_value(N: int, A0: Fr, c_bar: Fr, rho: Fr, r: Fr, g: Fr, gT: Fr) -> Fr:
    R_star = rho / c_bar
    return c_bar * rwa(A0, g, N) * terminal_multiple(R_star, r, gT) / ((1 + r) ** N)


def headroom_surplus(K0: Fr, A0: Fr, c_bar: Fr, rho: Fr, g: Fr, N: int) -> list[Fr]:
    b = [K0 - c_bar * A0]
    for t in range(1, N + 1):
        b.append((rho - c_bar * g) * rwa(A0, g, t - 1))
    return b


def eval_plan(H: list[Fr], d: list[Fr], e: list[Fr], r: Fr, lam: Fr, Vc: Fr) -> Fr:
    N = len(H) - 1
    pv = sum((d[t] - (1 + lam) * e[t]) / ((1 + r) ** t) for t in range(N + 1))
    return pv + H[N] / ((1 + r) ** N) + Vc


def primal_feasible(H: list[Fr], d: list[Fr], e: list[Fr], b: list[Fr], r0: Fr) -> bool:
    N = len(H) - 1
    if any(x < 0 for x in H + d + e):
        return False
    if H[0] + d[0] - e[0] != b[0]:
        return False
    for t in range(1, N + 1):
        if H[t] - (1 + r0) * H[t - 1] + d[t] - e[t] != b[t]:
            return False
    return True


def dual_feasible(q: list[Fr], r0: Fr, r: Fr, lam: Fr) -> bool:
    N = len(q) - 1
    if any(not (1 <= qt <= 1 + lam) for qt in q):
        return False
    fac = (1 + r0) / (1 + r)
    return all(q[t] >= fac * q[t + 1] for t in range(N))


def duality_gap(
    H: list[Fr], d: list[Fr], e: list[Fr], b: list[Fr], q: list[Fr],
    r0: Fr, r: Fr, lam: Fr, Vc: Fr,
) -> tuple[Fr, Fr, Fr]:
    """Return (dual_val, primal_val, four_sum_rhs)."""
    N = len(H) - 1
    dual_val = sum((q[t] / ((1 + r) ** t)) * b[t] for t in range(N + 1)) + Vc
    primal_val = eval_plan(H, d, e, r, lam, Vc)
    fac = (1 + r0) / (1 + r)
    rhs = sum(
        (H[t] / ((1 + r) ** t)) * (q[t] - fac * q[t + 1]) for t in range(N)
    )
    rhs += (H[N] / ((1 + r) ** N)) * (q[N] - 1)
    rhs += sum((d[t] / ((1 + r) ** t)) * (q[t] - 1) for t in range(N + 1))
    rhs += sum((e[t] / ((1 + r) ** t)) * (1 + lam - q[t]) for t in range(N + 1))
    return dual_val, primal_val, rhs


def shadow_ladder(r0: Fr, r: Fr, lam: Fr, N: int) -> tuple[int, list[Fr]]:
    ratio = (1 + r0) / (1 + r)
    mu = [(1 + lam) * (ratio ** k) for k in range(N + 1)]
    k_star = max(k for k in range(N + 1) if mu[k] > 1)
    return k_star, mu


def headroom_knots(A0: Fr, c_bar: Fr, rho: Fr, r0: Fr, g: Fr, k_max: int) -> list[Fr]:
    knots = [Fr(0)]
    acc = Fr(0)
    for j in range(1, k_max + 1):
        Dj = (c_bar * g - rho) * rwa(A0, g, j - 1)
        acc += Dj / ((1 + r0) ** j)
        knots.append(acc)
    return knots


def bellman_pieces(
    N: int, A0: Fr, c_bar: Fr, rho: Fr, r0: Fr, r: Fr, lam: Fr, g: Fr, b0: Fr,
) -> list[Fr]:
    k_star, mu = shadow_ladder(r0, r, lam, N)
    knots = headroom_knots(A0, c_bar, rho, r0, g, k_star)
    D = [Fr(0)] + [(c_bar * g - rho) * rwa(A0, g, t - 1) for t in range(1, N + 1)]
    phis = []
    for m in range(k_star + 1):
        tail = sum(D[t] / ((1 + r) ** t) for t in range(m + 1, N + 1))
        phis.append(mu[m] * (b0 - knots[m]) - (1 + lam) * tail)
    tail_k = sum(D[t] / ((1 + r) ** t) for t in range(k_star + 1, N + 1))
    phis.append((b0 - knots[k_star]) - (1 + lam) * tail_k)
    return phis


def solve_exact(
    K0: Fr, A0: Fr, c_bar: Fr, rho: Fr, r0: Fr, r: Fr, lam: Fr, g: Fr, gT: Fr, N: int,
) -> tuple[Fr, list[Fr], list[Fr], list[Fr], list[Fr]]:
    """Construct exact optimal primal (H, d, e) and dual q; return value and certificate."""
    R_star = rho / c_bar
    b = headroom_surplus(K0, A0, c_bar, rho, g, N)
    Vc = core_value(N, A0, c_bar, rho, r, g, gT)
    H = [Fr(0)] * (N + 1)
    d = [Fr(0)] * (N + 1)
    e = [Fr(0)] * (N + 1)

    if g <= R_star:
        if b[0] >= 0:
            d[0] = b[0]
            q = [Fr(1)] * (N + 1)
        else:
            e[0] = -b[0]
            q = [1 + lam] + [Fr(1)] * N
        for t in range(1, N + 1):
            d[t] = b[t]
        return eval_plan(H, d, e, r, lam, Vc), H, d, e, q

    k_star, _ = shadow_ladder(r0, r, lam, N)
    knots = headroom_knots(A0, c_bar, rho, r0, g, k_star)
    D = [Fr(0)] + [-b[t] for t in range(1, N + 1)]

    if b[0] < 0:
        e[0] = -b[0]
        for t in range(1, N + 1):
            e[t] = D[t]
        q = [1 + lam] * (N + 1)
    elif b[0] >= knots[k_star]:
        d[0] = b[0] - knots[k_star]
        H[0] = knots[k_star]
        for t in range(1, k_star + 1):
            H[t] = (1 + r0) * H[t - 1] - D[t]
        for t in range(k_star + 1, N + 1):
            e[t] = D[t]
        q = [((1 + r) / (1 + r0)) ** t for t in range(k_star + 1)] + [1 + lam] * (N - k_star)
    else:
        m = next(j for j in range(1, k_star + 1) if knots[j - 1] <= b[0] < knots[j])
        H[0] = b[0]
        for t in range(1, m):
            H[t] = (1 + r0) * H[t - 1] - D[t]
        e[m] = D[m] - (1 + r0) * H[m - 1]
        for t in range(m + 1, N + 1):
            e[t] = D[t]
        q = (
            [(1 + lam) * (((1 + r0) / (1 + r)) ** (m - t)) for t in range(m)]
            + [1 + lam] * (N + 1 - m)
        )
    return eval_plan(H, d, e, r, lam, Vc), H, d, e, q


def v_minus(N: int, R_star: Fr, r: Fr, gT: Fr, g: Fr) -> Fr:
    x = (1 + g) / (1 + r)
    return 1 + (R_star - r) * (sum(x ** k for k in range(N)) / (1 + r) + (x ** N) / (r - gT))


def v_plus(N: int, R_star: Fr, r: Fr, lam: Fr, gT: Fr, g: Fr) -> Fr:
    x = (1 + g) / (1 + r)
    M_T = terminal_multiple(R_star, r, gT)
    return (
        (1 + lam)
        + ((1 + lam) * (R_star - r) / (1 + r)) * sum(x ** k for k in range(N))
        + (M_T - (1 + lam)) * (x ** N)
    )


def v_growth(N: int, R_star: Fr, r: Fr, lam: Fr, gT: Fr, g: Fr) -> Fr:
    return v_minus(N, R_star, r, gT, g) if g <= R_star else v_plus(N, R_star, r, lam, gT, g)


def dv_minus(N: int, R_star: Fr, r: Fr, gT: Fr, g: Fr) -> Fr:
    x = (1 + g) / (1 + r)
    dv_dx = (R_star - r) * (
        sum(k * (x ** (k - 1)) for k in range(1, N)) / (1 + r) + N * (x ** (N - 1)) / (r - gT)
    )
    return dv_dx / (1 + r)


def dv_plus(N: int, R_star: Fr, r: Fr, lam: Fr, gT: Fr, g: Fr) -> Fr:
    x = (1 + g) / (1 + r)
    M_T = terminal_multiple(R_star, r, gT)
    dv_dx = (
        ((1 + lam) * (R_star - r) / (1 + r)) * sum(k * (x ** (k - 1)) for k in range(1, N))
        + N * (M_T - (1 + lam)) * (x ** (N - 1))
    )
    return dv_dx / (1 + r)


def bisect_root(fn, lo: Fr, hi: Fr, steps: int = 36) -> tuple[Fr, Fr]:
    """Exact rational bisection returning [lo, hi] bracketing a sign change."""
    flo = fn(lo)
    fhi = fn(hi)
    if flo == 0:
        return lo, lo
    if fhi == 0:
        return hi, hi
    assert (flo > 0 and fhi < 0) or (flo < 0 and fhi > 0)
    for _ in range(steps):
        mid = (lo + hi) / 2
        fmid = fn(mid)
        if fmid == 0:
            return mid, mid
        if (flo > 0 and fmid > 0) or (flo < 0 and fmid < 0):
            lo, flo = mid, fmid
        else:
            hi, fhi = mid, fmid
    return lo, hi


def witness_box() -> tuple[int, Fr, Fr, Fr, Fr]:
    """Exact Section 1 witness box, statement for statement (boundary tie + ladder)."""
    r0, r, lam, N = Fr(0), Fr(1, 10), Fr(21, 100), 4
    c, rho, g, A0 = Fr(1, 10), Fr(3, 250), Fr(1, 5), Fr(100)
    mu = [(1 + lam) * ((1 + r0) / (1 + r)) ** k for k in range(N + 1)]
    ks = max(k for k in range(N + 1) if mu[k] > 1)
    D = [(c * g - rho) * A0 * (1 + g) ** (t - 1) for t in range(1, N + 1)]
    H = [sum(D[j - 1] / (1 + r0) ** j for j in range(1, k + 1)) for k in range(ks + 2)]
    pv = lambda H0: (H[2] - H0) - (1 + lam) * (  # noqa: E731
        ((1 + r0) ** 2 * (H[2] - H0)) / (1 + r) ** 2 + sum(D[t - 1] / (1 + r) ** t for t in (3, 4))
    )
    return ks, mu[ks + 1], H[1], H[2], pv(H[1]) - pv(H[2])


def main() -> None:
    e = Emitter()

    # 1. Section 1 Python witness box (boundary tie at mu_2 = 1, k* = 1).
    w_ks, w_mu2, w_H1, w_H2, w_tie_diff = witness_box()
    e.check('witness_kstar', w_ks == 1)
    e.check('witness_mu2_tie', w_mu2 == 1)
    e.check('witness_H1', w_H1 == Fr(4, 5))
    e.check('witness_H2_exact', w_H2 == Fr(44, 25))
    e.check('witness_tie_exact_zero', w_tie_diff == 0)
    e.check('witness_stmt_count', WITNESS_STATEMENTS == 9)
    e.check('witness_phys_lines', WITNESS_PHYSICAL_LINES == 12)
    e.emit('witness_lines', WITNESS_STATEMENTS, note='Python statements in Section 1 witness box')
    _words = {12: 'twelve'}
    _phys_phrase = f'{_words[WITNESS_PHYSICAL_LINES]} physical lines'
    e.emit('witness_phys_lines', _phys_phrase,
           tex=_phys_phrase,
           note='physical line count of Section 1 witness box')
    e.emit('witness_ks', w_ks, note='k* printed by Section 1 witness box')
    e.emit('witness_mu2', w_mu2, note='mu_{k*+1} tie value printed by witness box')
    e.emit('witness_H1', w_H1, note='first knot H^(1) in witness box')
    e.emit('witness_H2', w_H2, note='second knot H^(2) derived from witness knot sum')
    e.emit('witness_tie_diff', w_tie_diff, note='pv(H^(1)) - pv(H^(2)) exact tie zero')

    # Verify witness H^(2) independently from headroom_knots
    w_knots = headroom_knots(Fr(100), Fr(1, 10), Fr(3, 250), Fr(0), Fr(1, 5), 2)
    e.check('witness_H2_match', w_knots[2] == Fr(44, 25))

    # 2. Comprehensive exact primal-dual & min-affine envelope grid (Propositions 1-3, Theorems 4-5).
    grid_models = 0
    grid_deficit_models = 0  # g > R*: min-affine Bellman envelope
    grid_sf_models = 0  # g <= R*: 2-piece self-funding value
    for N_g in [1, 2, 3, 4, 6]:
        for g_g in [Fr(-3, 10), Fr(1, 10), Fr(12, 100), Fr(2, 10), Fr(22, 100)]:
            for lam_g in [Fr(1, 20), Fr(21, 100), Fr(1, 4)]:
                for K0_g in [Fr(-5), Fr(0), Fr(10), Fr(23, 2), Fr(25)]:
                    c_g = Fr(1, 10)
                    rho_g = Fr(3, 250)  # R* = 12%
                    r0_g = Fr(0) if lam_g == Fr(21, 100) else Fr(3, 100)
                    r_g = Fr(1, 10)
                    gT_g = Fr(-1, 20) if N_g == 1 else Fr(3, 100)
                    A0_g = Fr(100)
                    b_g = headroom_surplus(K0_g, A0_g, c_g, rho_g, g_g, N_g)
                    Vc_g = core_value(N_g, A0_g, c_g, rho_g, r_g, g_g, gT_g)
                    val, H_g, d_g, e_g, q_g = solve_exact(
                        K0_g, A0_g, c_g, rho_g, r0_g, r_g, lam_g, g_g, gT_g, N_g,
                    )
                    assert primal_feasible(H_g, d_g, e_g, b_g, r0_g)
                    assert dual_feasible(q_g, r0_g, r_g, lam_g)
                    dv, pv, rhs = duality_gap(H_g, d_g, e_g, b_g, q_g, r0_g, r_g, lam_g, Vc_g)
                    assert dv - pv == rhs == 0
                    # Homogeneity check at alpha = 5/7
                    alpha = Fr(5, 7)
                    val_s, _, _, _, _ = solve_exact(
                        alpha * K0_g, alpha * A0_g, c_g, rho_g, r0_g, r_g, lam_g, g_g, gT_g, N_g,
                    )
                    assert val_s == alpha * val
                    if g_g > rho_g / c_g:
                        phis = bellman_pieces(N_g, A0_g, c_g, rho_g, r0_g, r_g, lam_g, g_g, b_g[0])
                        assert val == Vc_g + min(phis)
                        grid_deficit_models += 1
                    else:
                        v_sf = c_g * A0_g * v_minus(N_g, rho_g / c_g, r_g, gT_g, g_g) + (
                            b_g[0] if b_g[0] >= 0 else (1 + lam_g) * b_g[0]
                        )
                        assert val == v_sf
                        grid_sf_models += 1
                    grid_models += 1
    e.check('primal_dual_grid_all_exact', grid_models == 375)
    e.emit('grid_models', grid_models, note='exact rational models checked for T1-T5')
    assert grid_deficit_models == 150 and grid_sf_models == 225
    assert grid_deficit_models + grid_sf_models == grid_models
    e.check('grid_split_exact', grid_deficit_models == 150 and grid_sf_models == 225
            and grid_deficit_models + grid_sf_models == grid_models)
    e.emit('grid_deficit_models', grid_deficit_models,
           note='deficit-growth (g > R*) min-affine Bellman comparisons in the grid')
    e.emit('grid_sf_models', grid_sf_models,
           note='self-funding (g <= R*) value comparisons in the grid')

    # Verify exact boundary-tie family at 4 interior/endpoint values of H0 in [H^(1), H^(2)]
    b0_tie = Fr(5)
    K0_tie = Fr(10) + b0_tie
    V_tie, _, _, _, _ = solve_exact(
        K0_tie, Fr(100), Fr(1, 10), Fr(3, 250), Fr(0), Fr(1, 10), Fr(21, 100), Fr(1, 5), Fr(3, 100), 4,
    )
    b_tie = headroom_surplus(K0_tie, Fr(100), Fr(1, 10), Fr(3, 250), Fr(1, 5), 4)
    Vc_tie = core_value(4, Fr(100), Fr(1, 10), Fr(3, 250), Fr(1, 10), Fr(1, 5), Fr(3, 100))
    for w_frac in [Fr(0), Fr(1, 3), Fr(1, 2), Fr(1)]:
        H0_w = w_knots[1] + w_frac * (w_knots[2] - w_knots[1])
        H_w = [H0_w, H0_w + b_tie[1], Fr(0), Fr(0), Fr(0)]
        d_w = [b0_tie - H0_w, Fr(0), Fr(0), Fr(0), Fr(0)]
        e_w = [Fr(0), Fr(0), w_knots[2] - H0_w, -b_tie[3], -b_tie[4]]
        e.check(f'tie_family_feas_{w_frac}', primal_feasible(H_w, d_w, e_w, b_tie, Fr(0)))
        e.check(f'tie_family_opt_{w_frac}', eval_plan(H_w, d_w, e_w, Fr(1, 10), Fr(21, 100), Vc_tie) == V_tie)

    # 3. Benchmark Bellman Ladder Table (Theorems 4-6):
    # N=6, A0=100, c_bar=10%, rho=1.2% (R*=12%), r0=3%, r=10%, lam=25%, g=20%, gT=3%.
    N_bm = 6
    A0_bm = Fr(100)
    c_bm = Fr(1, 10)
    rho_bm = Fr(3, 250)
    R_bm = rho_bm / c_bm
    r0_bm = Fr(3, 100)
    r_bm = Fr(1, 10)
    lam_bm = Fr(1, 4)
    g_bm = Fr(1, 5)
    gT_bm = Fr(3, 100)
    ks_bm, mu_bm = shadow_ladder(r0_bm, r_bm, lam_bm, N_bm)
    knots_bm = headroom_knots(A0_bm, c_bm, rho_bm, r0_bm, g_bm, ks_bm)
    e.check('bm_kstar_eq_3', ks_bm == 3)
    e.check('bm_pieces_eq_5', ks_bm + 2 == 5)
    e.check('bm_mu3_gt_1', mu_bm[3] > 1)
    e.check('bm_mu4_lt_1', mu_bm[4] < 1)
    e.emit('bm_N', N_bm, note='input_param: benchmark horizon N')
    e.emit('bm_ks', ks_bm, note='benchmark hoarding horizon k*')
    e.emit('bm_pieces', ks_bm + 2, note='benchmark Bellman affine piece count k*+2')
    e.emit('bm_mu0', mu_bm[0], tex=fmt_fr(mu_bm[0]), note='benchmark slope mu_0')
    e.emit('bm_mu1', mu_bm[1], tex=fmt_fr(mu_bm[1]), note='benchmark slope mu_1')
    e.emit('bm_mu3_lo', dec(mu_bm[3], ROUND_FLOOR), tex=str(dec(mu_bm[3], ROUND_FLOOR)),
           note='benchmark mu_3 lower 4-dec bound')
    e.emit('bm_mu3_hi', dec(mu_bm[3], ROUND_CEILING), tex=str(dec(mu_bm[3], ROUND_CEILING)),
           note='benchmark mu_3 upper 4-dec bound')
    e.emit('bm_mu4_lo', dec(mu_bm[4], ROUND_FLOOR), tex=str(dec(mu_bm[4], ROUND_FLOOR)),
           note='benchmark mu_4 lower 4-dec bound')
    e.emit('bm_mu4_hi', dec(mu_bm[4], ROUND_CEILING), tex=str(dec(mu_bm[4], ROUND_CEILING)),
           note='benchmark mu_4 upper 4-dec bound')
    e.emit('bm_H3_lo', dec(knots_bm[3], ROUND_FLOOR), tex=str(dec(knots_bm[3], ROUND_FLOOR)),
           note='benchmark hoarding cap H^(3) lower bound')
    e.emit('bm_H3_hi', dec(knots_bm[3], ROUND_CEILING), tex=str(dec(knots_bm[3], ROUND_CEILING)),
           note='benchmark hoarding cap H^(3) upper bound')
    # Exact threshold lambda_min = (r - r0) / (1 + r0)
    lam_thresh_bm = (r_bm - r0_bm) / (1 + r0_bm)
    e.check('bm_lam_thresh', lam_thresh_bm == Fr(7, 103))
    e.emit('bm_lam_thresh', lam_thresh_bm, tex=fmt_fr(lam_thresh_bm),
           note='exact hoarding threshold (r-r0)/(1+r0)')
    e.emit('bm_lam_thresh_lo', dec(lam_thresh_bm * 100, ROUND_FLOOR, QUANT2),
           tex=str(dec(lam_thresh_bm * 100, ROUND_FLOOR, QUANT2)),
           note='threshold percent lower bound')
    e.emit('bm_lam_thresh_hi', dec(lam_thresh_bm * 100, ROUND_CEILING, QUANT2),
           tex=str(dec(lam_thresh_bm * 100, ROUND_CEILING, QUANT2)),
           note='threshold percent upper bound')

    ladder_rows = []
    # Piece 0: deficit b0 < 0
    ladder_rows.append(
        f'$0$ & $(-\\infty,\\, 0)$ & ${fmt_fr(mu_bm[0])}$ & '
        f'{fmt_dec_interval(mu_bm[0])} & '
        f'Issue at $t=0$ \\\\'
    )
    for m in range(1, ks_bm + 1):
        lo_k = dec(knots_bm[m - 1], ROUND_FLOOR, QUANT2)
        hi_k = dec(knots_bm[m], ROUND_CEILING, QUANT2)
        ladder_rows.append(
            f'${m}$ & $(H^{{({m - 1})}},\\, H^{{({m})}}) \\subset [{lo_k},\\, {hi_k}]$ & '
            f'${fmt_fr(mu_bm[m])}$ & {fmt_dec_interval(mu_bm[m])} & '
            f'Hoard; issue $t={m}$ \\\\'
        )
    k3_lo = dec(knots_bm[ks_bm], ROUND_FLOOR, QUANT2)
    ladder_rows.append(
        f'${ks_bm + 1}$ & $(H^{{({ks_bm})}},\\, \\infty)$ ($H^{{({ks_bm})}} \\ge {k3_lo}$) & '
        f'$1$ & $1.0000$ & '
        f'Hoard $H^{{({ks_bm})}}$; pay excess \\\\'
    )
    e.emit_table('ladder_rows', '\n'.join(ladder_rows))

    # 4. Theorems 7-9: Growth-kink jump, N=2 rational witnesses, and N=10 4-regime phase diagram.
    # N=2 exact witnesses (r=10%, gT=0, R*=11%) showing Regime (ii) strict, equality, and Regime (iii)
    r_w2, gT_w2, R_w2 = Fr(1, 10), Fr(0), Fr(11, 100)
    dv0_w2 = dv_plus(2, R_w2, r_w2, Fr(0), gT_w2, R_w2)
    dv1_w2 = dv_plus(2, R_w2, r_w2, Fr(1), gT_w2, R_w2)
    lam_w2_boundary = -dv0_w2 / (dv1_w2 - dv0_w2)
    e.check('n2_lam_boundary_exact', lam_w2_boundary == Fr(116, 1105))
    n2_cases = [
        ('ii_strict', Fr(12089, 10940) - 1, -1),
        ('ii_boundary', lam_w2_boundary, 0),
        ('iii_smooth', Fr(1342, 1215) - 1, 1),
    ]
    for tag, lam_w, exp_sign in n2_cases:
        R_crit_w = r_w2 + lam_w * (r_w2 - gT_w2)
        e.check(f'n2_{tag}_band', r_w2 < R_w2 < R_crit_w)
        dvp_w = dv_plus(2, R_w2, r_w2, lam_w, gT_w2, R_w2)
        sgn = 1 if dvp_w > 0 else (-1 if dvp_w < 0 else 0)
        e.check(f'n2_{tag}_sign', sgn == exp_sign)
    e.emit('n2_lam_boundary', lam_w2_boundary, tex=fmt_fr(lam_w2_boundary),
           note='exact N=2 Regime (ii)/(iii) boundary lambda derived from dv_plus(R*)=0')
    e.emit('n2_lam_iii', Fr(1342, 1215) - 1, tex=fmt_fr(Fr(1342, 1215) - 1),
           note='exact N=2 Regime (iii) witness lambda')

    # N=10 banking phase diagram (r=10%, gT=3%, lam=35% => R_crit = 12.45% = 249/2000)
    N_ph = 10
    r_ph = Fr(1, 10)
    gT_ph = Fr(3, 100)
    lam_ph = Fr(7, 20)
    R_crit_ph = r_ph + lam_ph * (r_ph - gT_ph)
    e.check('ph_R_crit', R_crit_ph == Fr(249, 2000))
    e.emit('ph_R_crit_pct', dec(R_crit_ph * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec(R_crit_ph * 100, ROUND_FLOOR, QUANT2)}\\%',
           note='exact R_crit = 12.45% in N=10 phase diagram')

    # Regime (ii) at R* = 11%
    R_ii = Fr(11, 100)
    dvp_ii = dv_plus(N_ph, R_ii, r_ph, lam_ph, gT_ph, R_ii)
    dvm_ii = dv_minus(N_ph, R_ii, r_ph, gT_ph, R_ii)
    jump_ii = -lam_ph * sum(((1 + R_ii) ** t) / ((1 + r_ph) ** (t + 1)) for t in range(N_ph))
    e.check('ph_ii_jump_identity', dvp_ii - dvm_ii == jump_ii)
    e.check('ph_ii_kink_peak', dvm_ii > 0 and dvp_ii < 0)
    v_ii_pk = v_growth(N_ph, R_ii, r_ph, lam_ph, gT_ph, R_ii)
    e.emit('ph_ii_vpk_lo', dec(v_ii_pk, ROUND_FLOOR), tex=str(dec(v_ii_pk, ROUND_FLOOR)),
           note='Regime (ii) peak v(11%) lower bound')
    e.emit('ph_ii_vpk_hi', dec(v_ii_pk, ROUND_CEILING), tex=str(dec(v_ii_pk, ROUND_CEILING)),
           note='Regime (ii) peak v(11%) upper bound')
    e.emit('ph_ii_jump_lo', dec(jump_ii, ROUND_FLOOR), tex=str(dec(jump_ii, ROUND_FLOOR)),
           note='Regime (ii) slope jump lower bound')
    e.emit('ph_ii_jump_hi', dec(jump_ii, ROUND_CEILING), tex=str(dec(jump_ii, ROUND_CEILING)),
           note='Regime (ii) slope jump upper bound')

    # Regime (iii) at R* = 12%
    R_iii = Fr(12, 100)
    dvp_iii = dv_plus(N_ph, R_iii, r_ph, lam_ph, gT_ph, R_iii)
    dvm_iii = dv_minus(N_ph, R_iii, r_ph, gT_ph, R_iii)
    jump_iii = -lam_ph * sum(((1 + R_iii) ** t) / ((1 + r_ph) ** (t + 1)) for t in range(N_ph))
    e.check('ph_iii_jump_identity', dvp_iii - dvm_iii == jump_iii)
    e.check('ph_iii_smooth_peak_cond', dvp_iii > 0)
    gpk_lo, gpk_hi = bisect_root(
        lambda g: dv_plus(N_ph, R_iii, r_ph, lam_ph, gT_ph, g), R_iii, Fr(1, 2), steps=40,
    )
    e.check('ph_iii_gpk_bracket', dv_plus(N_ph, R_iii, r_ph, lam_ph, gT_ph, gpk_lo) > 0
            and dv_plus(N_ph, R_iii, r_ph, lam_ph, gT_ph, gpk_hi) < 0)
    # Outward bounds on v(g_peak): since v_+ is increasing on [R*, g_peak] and decreasing on [g_peak, inf),
    # max(v(gpk_lo), v(gpk_hi)) <= v(g_peak). For an exact concavity-free upper bound on [gpk_lo, gpk_hi],
    # since x = (1+g)/(1+r) increases in g while Q(x) decreases in x, we have for every g in [gpk_lo, gpk_hi]:
    # dv_plus(g) = (x^{N-1}/(1+r)) Q(x) <= (x_hi^{N-1}/(1+r)) Q(x_lo) = dv_plus(gpk_lo) * (x_hi/x_lo)^{N-1}.
    x_lo = (1 + gpk_lo) / (1 + r_ph)
    x_hi = (1 + gpk_hi) / (1 + r_ph)
    slope_ub = dv_plus(N_ph, R_iii, r_ph, lam_ph, gT_ph, gpk_lo) * ((x_hi / x_lo) ** (N_ph - 1))
    vpk_iii_lo = max(v_plus(N_ph, R_iii, r_ph, lam_ph, gT_ph, gpk_lo),
                     v_plus(N_ph, R_iii, r_ph, lam_ph, gT_ph, gpk_hi))
    vpk_iii_hi = v_plus(N_ph, R_iii, r_ph, lam_ph, gT_ph, gpk_lo) + slope_ub * (gpk_hi - gpk_lo)
    e.check('ph_iii_vpk_tight', vpk_iii_hi - vpk_iii_lo < Fr(1, 10**6))

    vmin_iii = (1 + R_iii) / (1 + r_ph)  # 112/110 = 56/55
    v0_iii = v_growth(N_ph, R_iii, r_ph, lam_ph, gT_ph, Fr(0))
    vRs_iii = v_growth(N_ph, R_iii, r_ph, lam_ph, gT_ph, R_iii)
    e.check('ph_iii_ordering', vmin_iii < v0_iii < vRs_iii < vpk_iii_lo)

    gpk_pct_lo, gpk_pct_hi = pct_outward(gpk_lo, gpk_hi)
    e.emit('ph_iii_gpk_lo', gpk_pct_lo, tex=f'{gpk_pct_lo}\\%', note='Regime (iii) g_peak lower pct bound')
    e.emit('ph_iii_gpk_hi', gpk_pct_hi, tex=f'{gpk_pct_hi}\\%', note='Regime (iii) g_peak upper pct bound')
    e.emit('ph_iii_vmin', vmin_iii, tex=fmt_fr(vmin_iii), note='v_min^- = (1+R*)/(1+r) at R*=12%')
    e.emit('ph_iii_vmin_lo', dec(vmin_iii, ROUND_FLOOR), tex=str(dec(vmin_iii, ROUND_FLOOR)),
           note='v_min^- lower bound')
    e.emit('ph_iii_vmin_hi', dec(vmin_iii, ROUND_CEILING), tex=str(dec(vmin_iii, ROUND_CEILING)),
           note='v_min^- upper bound')
    e.emit('ph_iii_v0_lo', dec(v0_iii, ROUND_FLOOR), tex=str(dec(v0_iii, ROUND_FLOOR)),
           note='v(0) lower bound in Regime (iii)')
    e.emit('ph_iii_v0_hi', dec(v0_iii, ROUND_CEILING), tex=str(dec(v0_iii, ROUND_CEILING)),
           note='v(0) upper bound in Regime (iii)')
    e.emit('ph_iii_vRs_lo', dec(vRs_iii, ROUND_FLOOR), tex=str(dec(vRs_iii, ROUND_FLOOR)),
           note='v(R*) lower bound in Regime (iii)')
    e.emit('ph_iii_vRs_hi', dec(vRs_iii, ROUND_CEILING), tex=str(dec(vRs_iii, ROUND_CEILING)),
           note='v(R*) upper bound in Regime (iii)')
    e.emit('ph_iii_vpk_lo', dec(vpk_iii_lo, ROUND_FLOOR), tex=str(dec(vpk_iii_lo, ROUND_FLOOR)),
           note='v(g_peak) lower bound in Regime (iii)')
    e.emit('ph_iii_vpk_hi', dec(vpk_iii_hi, ROUND_CEILING), tex=str(dec(vpk_iii_hi, ROUND_CEILING)),
           note='v(g_peak) upper bound in Regime (iii)')

    # Two-branch reverse-P/TBV witnesses in Regime (iii):
    # Slice A (mixed self-funding + dilutive): P_mix = 7/5 = 1.40 in (v(0), v(R*))
    P_mix = Fr(7, 5)
    e.check('rev_Pmix_band', v0_iii < P_mix < vRs_iii)
    g1m_lo, g1m_hi = bisect_root(
        lambda g: v_minus(N_ph, R_iii, r_ph, gT_ph, g) - P_mix, Fr(0), R_iii, steps=36,
    )
    g2m_lo, g2m_hi = bisect_root(
        lambda g: v_plus(N_ph, R_iii, r_ph, lam_ph, gT_ph, g) - P_mix, gpk_hi, Fr(3, 5), steps=36,
    )
    e.check('rev_Pmix_roots', g1m_hi < R_iii and g2m_lo > gpk_hi)
    g1m_p_lo, g1m_p_hi = pct_outward(g1m_lo, g1m_hi)
    g2m_p_lo, g2m_p_hi = pct_outward(g2m_lo, g2m_hi)
    e.emit('rev_Pmix', P_mix, tex=fmt_fr(P_mix), note='mixed-branch target multiple P = 7/5')
    e.emit('rev_g1m_lo', g1m_p_lo, tex=f'{g1m_p_lo}\\%', note='mixed-branch g1 lower pct')
    e.emit('rev_g1m_hi', g1m_p_hi, tex=f'{g1m_p_hi}\\%', note='mixed-branch g1 upper pct')
    e.emit('rev_g2m_lo', g2m_p_lo, tex=f'{g2m_p_lo}\\%', note='mixed-branch g2 lower pct')
    e.emit('rev_g2m_hi', g2m_p_hi, tex=f'{g2m_p_hi}\\%', note='mixed-branch g2 upper pct')

    # Slice B (two distinct dilutive roots!): P_dil = 39/25 = 1.56 in (v(R*), v(g_peak))
    P_dil = Fr(39, 25)
    e.check('rev_Pdil_band', vRs_iii < P_dil < vpk_iii_lo)
    g1d_lo, g1d_hi = bisect_root(
        lambda g: v_plus(N_ph, R_iii, r_ph, lam_ph, gT_ph, g) - P_dil, R_iii, gpk_lo, steps=36,
    )
    g2d_lo, g2d_hi = bisect_root(
        lambda g: v_plus(N_ph, R_iii, r_ph, lam_ph, gT_ph, g) - P_dil, gpk_hi, Fr(3, 5), steps=36,
    )
    e.check('rev_Pdil_both_dilutive', R_iii < g1d_lo and g1d_hi < gpk_lo and gpk_hi < g2d_lo)
    g1d_p_lo, g1d_p_hi = pct_outward(g1d_lo, g1d_hi)
    g2d_p_lo, g2d_p_hi = pct_outward(g2d_lo, g2d_hi)
    e.emit('rev_Pdil', P_dil, tex=fmt_fr(P_dil), note='two-dilutive-root target multiple P = 39/25')
    e.emit('rev_g1d_lo', g1d_p_lo, tex=f'{g1d_p_lo}\\%', note='two-dilutive g1 lower pct')
    e.emit('rev_g1d_hi', g1d_p_hi, tex=f'{g1d_p_hi}\\%', note='two-dilutive g1 upper pct')
    e.emit('rev_g2d_lo', g2d_p_lo, tex=f'{g2d_p_lo}\\%', note='two-dilutive g2 lower pct')
    e.emit('rev_g2d_hi', g2d_p_hi, tex=f'{g2d_p_hi}\\%', note='two-dilutive g2 upper pct')

    # Regime (iv) check at R* = 14% >= R_crit = 12.45%
    R_iv = Fr(14, 100)
    e.check('ph_iv_above_Rcrit', R_iv >= R_crit_ph)
    e.check('ph_iv_dvp_pos', dv_plus(N_ph, R_iv, r_ph, lam_ph, gT_ph, R_iv) > 0)

    # 5. Proposition 10: Dual CET1 / Leverage Ratio Risk-Density Kink (CARW).
    c_carw, l_carw = Fr(1, 10), Fr(1, 20)
    a0_carw, a1_carw = Fr(1, 250), Fr(4, 250)  # 0.4% and 1.6%
    w_star = l_carw / c_carw  # 1/2 = 50%
    R_req_peak = a0_carw / l_carw + a1_carw / c_carw  # 8% + 16% = 24% = 6/25
    tail_lo = a0_carw / l_carw  # 8% = 2/25
    tail_hi = a1_carw / c_carw  # 16% = 4/25
    slope_jump_carw = -R_req_peak / w_star  # -48% = -12/25
    e.check('carw_wstar', w_star == Fr(1, 2))
    e.check('carw_peak', R_req_peak == Fr(6, 25))
    e.check('carw_jump', -a0_carw / (c_carw * w_star ** 2) - a1_carw / l_carw == slope_jump_carw)
    e.emit('carw_wstar_pct', dec(w_star * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec(w_star * 100, ROUND_FLOOR, QUANT2)}\\%', note='Basel III CARW w* = l_bar / c_bar')
    e.emit('carw_peak_pct', dec(R_req_peak * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec(R_req_peak * 100, ROUND_FLOOR, QUANT2)}\\%', note='peak R_req(w*)')
    e.emit('carw_tail0_pct', dec(tail_lo * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec(tail_lo * 100, ROUND_FLOOR, QUANT2)}\\%', note='low-risk tail limit a0/l_bar')
    e.emit('carw_tailinf_pct', dec(tail_hi * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec(tail_hi * 100, ROUND_FLOOR, QUANT2)}\\%', note='high-risk tail limit a1/c_bar')
    e.emit('carw_jump_pct', dec(slope_jump_carw * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec(slope_jump_carw * 100, ROUND_FLOOR, QUANT2)}\\%', note='exact slope jump -R_req(w*)/w*')
    # Fixed-gT local vs global self-funding domain witness (a0=a1=c=l=1, r=3, gT=3/2 -> Omega=(1/2,2))
    gT_loc = Fr(3, 2)
    om_lo = gT_loc - Fr(1)  # (1+w)/1 > 3/2 => w > 1/2
    om_hi = Fr(1) / (gT_loc - Fr(1))  # (1+w)/w > 3/2 => w < 2
    e.check('carw_local_domain_witness',
            (1 + Fr(1, 10)) / max(Fr(1, 10), Fr(1)) < gT_loc
            and (1 + Fr(10)) / max(Fr(10), Fr(1)) < gT_loc
            and (1 + Fr(1)) / max(Fr(1), Fr(1)) > gT_loc)
    e.emit('carw_witness_lo', om_lo, tex=fmt_fr(om_lo), note='Omega(3/2) lower endpoint')
    e.emit('carw_witness_hi', om_hi, tex=fmt_fr(om_hi), note='Omega(3/2) upper endpoint')

    # 6. Theorem 11: Exact Unadjusted-ROTCE Distortion & Two-Bank Ranking-Inversion Cone.
    c_bar_11, r_11, r0_11, gT_11 = Fr(1, 10), Fr(1, 10), Fr(3, 100), Fr(3, 100)
    cA, RA = Fr(1, 10), Fr(13, 100)
    cB, RB = Fr(3, 20), Fr(16, 100)
    theta_11 = cB / cA  # 3/2
    L_11 = r_11 + theta_11 * (RA - r_11)  # 14.5% = 29/200
    UB_11 = r0_11 + theta_11 * (RA - r0_11)  # 18% = 9/50
    rotA = (c_bar_11 * RA + r0_11 * (cA - c_bar_11)) / cA
    rotB = (c_bar_11 * RB + r0_11 * (cB - c_bar_11)) / cB
    mtA = 1 + (c_bar_11 / cA) * (RA - r_11) / (r_11 - gT_11)
    mtB = 1 + (c_bar_11 / cB) * (RB - r_11) / (r_11 - gT_11)
    mnA = (rotA - gT_11) / (r_11 - gT_11)
    mnB = (rotB - gT_11) / (r_11 - gT_11)
    e.check('t11_cone_membership', L_11 < RB < UB_11)
    e.check('t11_inversion_holds', mtB > mtA and rotB < rotA and mnB < mnA)
    e.check('t11_bias_exact', mtB - mnB == ((cB - c_bar_11) / cB) * ((r_11 - r0_11) / (r_11 - gT_11)))
    e.emit('t11_L_pct', dec(L_11 * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec(L_11 * 100, ROUND_FLOOR, QUANT2)}\\%', note='cone lower bound L')
    e.emit('t11_UB_pct', dec(UB_11 * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec(UB_11 * 100, ROUND_FLOOR, QUANT2)}\\%', note='cone upper bound U_B')
    e.emit('t11_width_pct', dec((UB_11 - L_11) * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec((UB_11 - L_11) * 100, ROUND_FLOOR, QUANT2)}\\%',
           note='full cone width (theta-1)(r-r0)')
    e.emit('t11_rotA', rotA, tex=f'{dec(rotA * 100, ROUND_FLOOR, QUANT2)}\\%', note='Bank A opening pre-payout ROTCE proxy')
    e.emit('t11_rotB_fr', rotB, tex=fmt_fr(rotB), note='Bank B opening pre-payout ROTCE proxy exact fraction')
    e.emit('t11_rotB_lo', dec(rotB * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec(rotB * 100, ROUND_FLOOR, QUANT2)}\\%', note='Bank B ROTCE lower pct')
    e.emit('t11_rotB_hi', dec(rotB * 100, ROUND_CEILING, QUANT2),
           tex=f'{dec(rotB * 100, ROUND_CEILING, QUANT2)}\\%', note='Bank B ROTCE upper pct')
    e.emit('t11_mtA', mtA, tex=fmt_fr(mtA), note='Bank A true P/TBV')
    e.emit('t11_mtB', mtB, tex=fmt_fr(mtB), note='Bank B true P/TBV')
    e.emit('t11_mnB', mnB, tex=fmt_fr(mnB), note='Bank B naive P/TBV')
    e.emit('t11_biasB', mtB - mnB, tex=fmt_fr(mtB - mnB), note='Bank B exact valuation distortion')

    # Negative-gT clipping check + exhaustive 2,412-pair grid
    pair_count = 0
    inv_count = 0
    for gT_v in [Fr(-1, 10), Fr(0), Fr(3, 100)]:
        for r0_v in [Fr(0), Fr(4, 100)]:
            r_v = Fr(1, 10)
            c_vals = [Fr(10, 100), Fr(12, 100), Fr(20, 100)]
            R_vals = [Fr(k, 100) for k in [1, 4, 6, 10, 13, 15, 18] if Fr(k, 100) > max(Fr(0), gT_v)]
            for c1 in c_vals:
                for R1 in R_vals:
                    for c2 in c_vals:
                        for R2 in R_vals:
                            pair_count += 1
                            r1 = (c_bar_11 * R1 + r0_v * (c1 - c_bar_11)) / c1
                            r2 = (c_bar_11 * R2 + r0_v * (c2 - c_bar_11)) / c2
                            t1 = 1 + (c_bar_11 / c1) * (R1 - r_v) / (r_v - gT_v)
                            t2 = 1 + (c_bar_11 / c2) * (R2 - r_v) / (r_v - gT_v)
                            n1 = (r1 - gT_v) / (r_v - gT_v)
                            n2 = (r2 - gT_v) / (r_v - gT_v)
                            assert t1 - n1 == ((c1 - c_bar_11) / c1) * (r_v - r0_v) / (r_v - gT_v)
                            assert (r2 < r1) == (n2 < n1)
                            actual = (t2 > t1) and (r2 < r1)
                            th = c2 / c1
                            Lv = r_v + th * (R1 - r_v)
                            Uv = r0_v + th * (R1 - r0_v)
                            cone = (c2 > c1) and (max(Fr(0), gT_v, Lv) < R2 < Uv)
                            assert actual == cone
                            if actual:
                                inv_count += 1
    e.check('t11_grid_total', pair_count == 2412)
    e.emit('t11_pairs', pair_count, note='exhaustive admissible two-bank pairs checked')
    e.emit('t11_inversions', inv_count, note='inversions in exhaustive two-bank grid')

    # Negative-gT clipping example: cA=10%, cB=20%, r=10%, r0=RA=4%, gT=-10%
    L_clip = Fr(1, 10) + 2 * (Fr(4, 100) - Fr(1, 10))
    UB_clip = Fr(4, 100) + 2 * (Fr(4, 100) - Fr(4, 100))
    e.check('t11_clip_example', L_clip == Fr(-1, 50) and UB_clip == Fr(4, 100))
    e.emit('t11_clip_L_pct', dec(L_clip * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec(L_clip * 100, ROUND_FLOOR, QUANT2)}\\%',
           note='clipped witness L')
    e.emit('t11_clip_w_eff_pct', dec(UB_clip * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec(UB_clip * 100, ROUND_FLOOR, QUANT2)}\\%',
           note='clipped effective width')
    e.emit('t11_clip_w_full_pct', dec((UB_clip - L_clip) * 100, ROUND_FLOOR, QUANT2),
           tex=f'{dec((UB_clip - L_clip) * 100, ROUND_FLOOR, QUANT2)}\\%',
           note='unclipped full width')

    # 7. Corollary 12: Charge-Off Shock Amplification & Pre-Floor Buffer Cliff.
    # Benchmark deficit-growth bank (N=6, c_bar=10%, R*=12%, r0=3%, r=10%, lam=25%, g=20%, A0=100, H^(3)~2.7358)
    # Start at c0 = 13.5% (K0 = 13.5, h0 = 3.5% > H^(3)/A0 ~ 2.7358%, cliff at h0 - H^(3)/A0 ~ 0.7642%).
    c0_sh = Fr(27, 200)  # 13.5%
    K0_sh = c0_sh * A0_bm
    V0_sh, _, _, _, _ = solve_exact(K0_sh, A0_bm, c_bm, rho_bm, r0_bm, r_bm, lam_bm, g_bm, gT_bm, N_bm)
    V0_sf, _, _, _, _ = solve_exact(K0_sh, A0_bm, c_bm, rho_bm, r0_bm, r_bm, lam_bm, Fr(1, 20), gT_bm, N_bm)
    shocks = [Fr(5, 1000), Fr(15, 1000), Fr(25, 1000), Fr(35, 1000), Fr(50, 1000)]  # 0.5%, 1.5%, 2.5%, 3.5%, 5.0%
    shock_rows = []
    prev_amp = Fr(0)
    pre_floor_amp = None
    for xi in shocks:
        V_def, _, _, _, _ = solve_exact(
            K0_sh - xi * A0_bm, A0_bm, c_bm, rho_bm, r0_bm, r_bm, lam_bm, g_bm, gT_bm, N_bm,
        )
        V_sf, _, _, _, _ = solve_exact(
            K0_sh - xi * A0_bm, A0_bm, c_bm, rho_bm, r0_bm, r_bm, lam_bm, Fr(1, 20), gT_bm, N_bm,
        )
        amp_def = (V0_sh - V_def) / (xi * A0_bm)
        amp_sf = (V0_sf - V_sf) / (xi * A0_bm)
        e.check(f'shock_bounds_{xi}', 1 <= amp_def <= 1 + lam_bm and amp_def >= prev_amp)
        e.check(f'shock_sf_bounds_{xi}', 1 <= amp_sf <= 1 + lam_bm)
        post_c = c0_sh - xi
        if xi == Fr(25, 1000):  # 2.5% shock => post-shock CET1 = 11.0% >= 10% floor, yet amp_def > 1!
            e.check('shock_prefloor_strict_amp', post_c > c_bm and amp_def > 1 and amp_sf == 1)
            pre_floor_amp = amp_def
        if xi == Fr(35, 1000):  # 3.5% shock => post-shock CET1 = 10.0% exact floor, amp_sf == 1, amp_def > 1!
            e.check('shock_at_floor_amp', post_c == c_bm and amp_def > 1 and amp_sf == 1)
        prev_amp = amp_def
        shock_rows.append(
            f'${dec(xi * 100, ROUND_FLOOR, QUANT2)}\\%$ & '
            f'${dec(post_c * 100, ROUND_FLOOR, QUANT2)}\\%$ & '
            f'{fmt_dec_interval(amp_sf)} & '
            f'{fmt_dec_interval(amp_def)} \\\\'
        )
    e.emit_table('shock_rows', '\n'.join(shock_rows))
    assert pre_floor_amp is not None
    shock_buf_bps = int((c0_sh - c_bm) * 10000)
    shock_xi_ex = Fr(25, 1000)
    shock_post_ex = c0_sh - shock_xi_ex
    V_sf_ex, _, _, _, _ = solve_exact(
        K0_sh - shock_xi_ex * A0_bm, A0_bm, c_bm, rho_bm, r0_bm, r_bm, lam_bm, Fr(1, 20), gT_bm, N_bm,
    )
    amp_sf_ex = (V0_sf - V_sf_ex) / (shock_xi_ex * A0_bm)
    e.check('shock_buf_bps_exact', shock_buf_bps == 350 and (c0_sh - c_bm) * 10000 == 350)
    e.check('shock_post_ex_exact', shock_post_ex == Fr(11, 100))
    e.check('shock_sf_ex_par', amp_sf_ex == 1)
    e.emit('shock_buf_bps', shock_buf_bps, note='starting CET1 buffer above 10% floor in basis points')
    e.emit('shock_post_cet1', float(shock_post_ex * 100),
           tex=f'{dec(shock_post_ex * 100, ROUND_FLOOR, Decimal("0.1"))}\\%',
           note='post-shock CET1 ratio after 2.5% charge-off')
    e.emit('shock_par_amp', str(dec(amp_sf_ex, ROUND_FLOOR)),
           tex=str(dec(amp_sf_ex, ROUND_FLOOR)),
           note='exact par amplification 1.0000 under self-funding 2.5% shock')
    e.emit('shock_pf_lo', dec(pre_floor_amp, ROUND_FLOOR), tex=str(dec(pre_floor_amp, ROUND_FLOOR)),
           note='pre-floor 2.5% shock amplification lower bound')
    e.emit('shock_pf_hi', dec(pre_floor_amp, ROUND_CEILING), tex=str(dec(pre_floor_amp, ROUND_CEILING)),
           note='pre-floor 2.5% shock amplification upper bound')

    e.save()


if __name__ == '__main__':
    main()
