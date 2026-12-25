"""Page-1 hero figure: (k*+2)-piece Bellman ladder and 4-regime growth-kink phase diagram.

Standalone: recomputes every plotted value with exact rationals.
Writes hero.png (6.51 in x 1.56 in at 300 DPI, aspect 4.17:1) next to this script.
"""

# Standard Library
from fractions import Fraction as Fr
import os

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({
    'font.size': 8,
    'font.family': 'serif',
    'mathtext.fontset': 'cm',
})


def shadow_ladder(r0: Fr, r: Fr, lam: Fr, N: int):
    ratio = (1 + r0) / (1 + r)
    mu = [(1 + lam) * (ratio ** k) for k in range(N + 1)]
    ks = max(k for k in range(N + 1) if mu[k] > 1)
    return ks, mu


def knots_fn(A0: Fr, c_bar: Fr, rho: Fr, r0: Fr, g: Fr, k_max: int):
    ks = [Fr(0)]
    acc = Fr(0)
    for j in range(1, k_max + 1):
        Dj = (c_bar * g - rho) * A0 * ((1 + g) ** (j - 1))
        acc += Dj / ((1 + r0) ** j)
        ks.append(acc)
    return ks


def bellman_minus_core(N: int, A0: Fr, c_bar: Fr, rho: Fr, r0: Fr, r: Fr, lam: Fr, g: Fr, b0: Fr):
    ks, mu = shadow_ladder(r0, r, lam, N)
    knots = knots_fn(A0, c_bar, rho, r0, g, ks)
    D = [Fr(0)] + [(c_bar * g - rho) * A0 * ((1 + g) ** (t - 1)) for t in range(1, N + 1)]
    phis = []
    for m in range(ks + 1):
        tail = sum(D[t] / ((1 + r) ** t) for t in range(m + 1, N + 1))
        phis.append(mu[m] * (b0 - knots[m]) - (1 + lam) * tail)
    tail_k = sum(D[t] / ((1 + r) ** t) for t in range(ks + 1, N + 1))
    phis.append((b0 - knots[ks]) - (1 + lam) * tail_k)
    return min(phis)


def v_growth(N: int, R_star: Fr, r: Fr, lam: Fr, gT: Fr, g: Fr):
    x = (1 + g) / (1 + r)
    M_T = (R_star - gT) / (r - gT)
    if g <= R_star:
        return 1 + (R_star - r) * (sum(x ** k for k in range(N)) / (1 + r) + (x ** N) / (r - gT))
    return (
        (1 + lam)
        + ((1 + lam) * (R_star - r) / (1 + r)) * sum(x ** k for k in range(N))
        + (M_T - (1 + lam)) * (x ** N)
    )


def dv_plus(N: int, R_star: Fr, r: Fr, lam: Fr, gT: Fr, g: Fr):
    x = (1 + g) / (1 + r)
    M_T = (R_star - gT) / (r - gT)
    return (
        ((1 + lam) * (R_star - r) / (1 + r)) * sum(k * (x ** (k - 1)) for k in range(1, N))
        + N * (M_T - (1 + lam)) * (x ** (N - 1))
    ) / (1 + r)


def main() -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.51, 1.56), gridspec_kw={'width_ratios': [1.0, 1.08]}
    )

    # Panel A: (k*+2)-piece concave Bellman hoarding premium (k* = 3 -> 5 pieces)
    N, A0, c_bar, rho = 6, Fr(100), Fr(1, 10), Fr(3, 250)
    r0, r, lam, g = Fr(3, 100), Fr(1, 10), Fr(1, 4), Fr(1, 5)
    ks, _ = shadow_ladder(r0, r, lam, N)
    knots = knots_fn(A0, c_bar, rho, r0, g, ks)
    v0 = bellman_minus_core(N, A0, c_bar, rho, r0, r, lam, g, Fr(0))
    xs_knot = [Fr(-12, 10)] + knots + [Fr(40, 10)]
    ys_prem = [float(bellman_minus_core(N, A0, c_bar, rho, r0, r, lam, g, x) - v0 - x) for x in xs_knot]
    xf = [float(x) for x in xs_knot]

    ax1.plot([-1.2, 0.0, 4.0], [-0.3, 0.0, 0.0], color='0.55', ls='--', lw=0.85,
             label=r'self-funding ($g\leq R^*$, 2 pieces)')
    ax1.plot(xf, ys_prem, '-', color='#1f4e79', lw=1.35,
             label=r'deficit growth ($k^*=3$, 5 pieces)')
    knot_x = [float(k) for k in knots]
    knot_y = [float(bellman_minus_core(N, A0, c_bar, rho, r0, r, lam, g, k) - v0 - k) for k in knots]
    ax1.plot(knot_x, knot_y, 'o', color='#b03a2e', ms=3.3, zorder=5)
    offsets = [(6, -10.5), (-3, 6.0), (0, 6.0), (0, 6.0)]
    for idx, (kx, ky) in enumerate(zip(knot_x, knot_y)):
        ax1.vlines(kx, 0.0, ky, color='0.82', lw=0.6, ls=':', zorder=1)
        ax1.annotate(
            rf'$H^{{({idx})}}$', (kx, ky), xytext=offsets[idx],
            textcoords='offset points', fontsize=6.5, color='#7b241c', ha='center'
        )

    ax1.text(-0.68, -0.02, r'slope $\lambda$', fontsize=6.1, color='#1f4e79', ha='center')
    ax1.text(1.78, -0.095, r'slopes $\mu_1{-}1>\mu_2{-}1>\mu_3{-}1>0$', fontsize=5.8, color='#1f4e79', ha='center')
    ax1.text(3.52, 0.185, r'slope $0$', fontsize=6.2, color='#1f4e79', ha='center')

    ax1.set_xlim(-1.25, 4.05)
    ax1.set_ylim(-0.39, 0.42)
    ax1.set_xlabel(r'initial CET1 headroom $b_0 = K_0 - \underline{c}A_0$', labelpad=1.0, fontsize=7.4)
    ax1.set_ylabel(r'excess gain $G(b_0)$', labelpad=1.5, fontsize=7.2)
    ax1.set_title(r'$(k^*+2)$-piece gain $G(b_0)=V_N^*(\underline{c}A_0{+}b_0)-V_N^*(\underline{c}A_0)-b_0$', fontsize=6.5, pad=3)
    ax1.legend(loc='lower right', fontsize=5.9, frameon=False, handlelength=1.5, borderaxespad=0.32, labelspacing=0.24)
    ax1.tick_params(labelsize=6.7, pad=1.5)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Panel B: 4-regime growth-kink phase diagram v(g) at N=10, r=10%, gT=3%, lam=35%
    N2, r2, gT2, lam2 = 10, Fr(1, 10), Fr(3, 100), Fr(7, 20)
    gs = [Fr(k, 100) for k in range(-10, 61)]  # -10% to +60%
    g_pct = [float(g_v) * 100.0 for g_v in gs]

    regimes = [
        (Fr(8, 100), '#7f8c8d', ':', r'(i) $R^*=8\%<r$'),
        (Fr(11, 100), '#2e7d32', '-.', r'(ii) $11\%$ kink peak'),
        (Fr(12, 100), '#b03a2e', '-', r'(iii) $12\%$ smooth peak'),
        (Fr(14, 100), '#1f4e79', '-', r'(iv) $14\%\geq R_{\mathrm{crit}}$'),
    ]
    for R_val, col, ls, lab in regimes:
        ys = [float(v_growth(N2, R_val, r2, lam2, gT2, g_v)) for g_v in gs]
        ax2.plot(g_pct, ys, color=col, ls=ls, lw=1.2, label=lab)
        yk = float(v_growth(N2, R_val, r2, lam2, gT2, R_val))
        ax2.plot([float(R_val) * 100.0], [yk], 'o', color=col, ms=3.1, zorder=5)

    # Mark smooth peak for Regime (iii) at R* = 12%
    lo, hi = Fr(12, 100), Fr(1, 2)
    for _ in range(36):
        mid = (lo + hi) / 2
        if dv_plus(N2, Fr(12, 100), r2, lam2, gT2, mid) > 0:
            lo = mid
        else:
            hi = mid
    gpk = (lo + hi) / 2
    vpk = float(v_growth(N2, Fr(12, 100), r2, lam2, gT2, gpk))
    ax2.plot([float(gpk) * 100.0], [vpk], '^', color='#b03a2e', ms=4.0, zorder=6)
    ax2.annotate(
        r'$g_{\mathrm{peak}}$', (float(gpk) * 100.0, vpk),
        xytext=(0, -4.5), textcoords='offset points', fontsize=6.4, color='#b03a2e', ha='center', va='top'
    )

    ax2.axhline(1.0, color='0.72', lw=0.65, ls=':', zorder=1)
    ax2.set_xlim(-10.0, 58.0)
    ax2.set_ylim(0.55, 2.88)
    ax2.set_xlabel('stage-1 RWA growth rate $g$ (%)', labelpad=1.0, fontsize=7.4)
    ax2.set_ylabel(r'justified P/TBV $v(g)$', labelpad=1.5, fontsize=7.2)
    ax2.set_title(r'four-regime growth-kink diagram ($N=10,\,R_{\mathrm{crit}}=12.45\%$)', fontsize=7.3, pad=3)
    ax2.legend(loc='upper right', fontsize=5.7, frameon=False,
               handlelength=1.4, labelspacing=0.26, borderaxespad=0.35)
    ax2.tick_params(labelsize=6.7, pad=1.5)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    fig.subplots_adjust(left=0.085, right=0.985, bottom=0.25, top=0.86, wspace=0.25)
    fig.savefig(os.path.join(HERE, 'hero.png'), dpi=300)


if __name__ == '__main__':
    main()
