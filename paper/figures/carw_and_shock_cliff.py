"""Body figure: Basel III CARW risk-density kink (Prop. 10) and pre-floor charge-off cliff (Cor. 12).

Standalone: recomputes every curve in exact rational arithmetic.
Writes carw_and_shock_cliff.png (6.51 in x 2.30 in at 300 DPI).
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


def val_minus_core(N: int, A0: Fr, c_bar: Fr, rho: Fr, r0: Fr, r: Fr, lam: Fr, g: Fr, b0: Fr) -> Fr:
    if g <= rho / c_bar:
        return b0 if b0 >= 0 else (1 + lam) * b0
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


def main() -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.51, 2.30), gridspec_kw={'width_ratios': [1.0, 1.05]}
    )

    # Panel A: Proposition 10 Basel III CARW risk-density kink
    c_bar, l_bar = Fr(1, 10), Fr(1, 20)
    a0, a1 = Fr(1, 250), Fr(4, 250)  # 0.4% and 1.6%
    ws_left = [Fr(k, 100) for k in range(2, 51)]
    ws_right = [Fr(k, 100) for k in range(50, 155, 2)]

    def R_req(w: Fr) -> Fr:
        return (a0 + a1 * w) / max(c_bar * w, l_bar)

    ax1.plot([float(w) * 100 for w in ws_left], [float(R_req(w)) * 100 for w in ws_left],
             color='#1f4e79', lw=1.45, label=r'SLR binding ($\bar w \leq \bar w^*$, linear)')
    ax1.plot([float(w) * 100 for w in ws_right], [float(R_req(w)) * 100 for w in ws_right],
             color='#b03a2e', lw=1.45, label=r'CET1 binding ($\bar w \geq \bar w^*$, convex)')
    ax1.axvline(50.0, color='0.65', lw=0.75, ls=':')
    ax1.axhline(8.0, color='#1f4e79', lw=0.65, ls='--', alpha=0.6)
    ax1.axhline(16.0, color='#b03a2e', lw=0.65, ls='--', alpha=0.6)
    ax1.plot([50.0], [24.0], 'o', color='#222222', ms=4.2, zorder=6)
    ax1.annotate(
        r'CARW peak $\bar w^*=50\%$' '\n' r'$R_{\mathrm{req}}=24\%$, jump $-48\%$',
        (50.0, 24.0), xytext=(72.0, 22.8), fontsize=6.4,
        arrowprops={'arrowstyle': '->', 'lw': 0.65, 'color': '#222222'}
    )
    ax1.text(148.0, 16.3, r'$a_1/\underline{c}=16\%$', fontsize=6.3, ha='right', va='bottom', color='#b03a2e')
    ax1.text(5.0, 8.3, r'$a_0/\underline{\ell}=8\%$', fontsize=6.3, ha='left', va='bottom', color='#1f4e79')

    ax1.set_xlim(0.0, 152.0)
    ax1.set_ylim(5.5, 26.5)
    ax1.set_xlabel('average risk weight $\\bar w = A/L$ (%)', labelpad=1.5, fontsize=7.5)
    ax1.set_ylabel('return on required capital $R_{\\mathrm{req}}(\\bar w)$ (%)', labelpad=1.5, fontsize=7.3)
    ax1.set_title(r'Proposition 10: stylized CARW kink ($\underline{\ell}=5\%,\,\underline{c}=10\%$)', fontsize=7.3, pad=4)
    # Legend sits in the clear band between the 8% and 16% guides, right of the CARW peak.
    ax1.legend(loc='center right', bbox_to_anchor=(0.985, 0.36), fontsize=6.4, frameon=True,
               facecolor='white', framealpha=0.92, edgecolor='0.8', handlelength=1.4,
               borderaxespad=0.35)
    ax1.tick_params(labelsize=6.8)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Panel B: Corollary 12 charge-off shock amplification Lambda(xi) and pre-floor buffer cliff
    N, A0, c_bm, rho = 6, Fr(100), Fr(1, 10), Fr(3, 250)
    r0, r, lam = Fr(3, 100), Fr(1, 10), Fr(1, 4)
    g_def, g_sf = Fr(1, 5), Fr(1, 20)
    c0 = Fr(27, 200)  # 13.5%, so h0 = 3.5%
    b0 = (c0 - c_bm) * A0
    ks, _ = shadow_ladder(r0, r, lam, N)
    J = knots_fn(A0, c_bm, rho, r0, g_def, ks)[ks]
    xi_cliff = float((b0 - J) / A0) * 100.0  # ~0.7642%
    xi_floor = float(b0 / A0) * 100.0        # 3.5%

    V0_def = val_minus_core(N, A0, c_bm, rho, r0, r, lam, g_def, b0)
    V0_sf = val_minus_core(N, A0, c_bm, rho, r0, r, lam, g_sf, b0)
    xis = [Fr(k, 1000) for k in range(1, 81)]
    xi_pct = [float(x) * 100.0 for x in xis]
    lam_def = [float((V0_def - val_minus_core(N, A0, c_bm, rho, r0, r, lam, g_def, b0 - x * A0)) / (x * A0)) for x in xis]
    lam_sf = [float((V0_sf - val_minus_core(N, A0, c_bm, rho, r0, r, lam, g_sf, b0 - x * A0)) / (x * A0)) for x in xis]

    ax2.axvspan(xi_cliff, xi_floor, color='#f6dedb', alpha=0.65, zorder=0,
                label=r'pre-floor ($c_0{-}\xi\geq\underline{c}$, $\Lambda>1$)')
    ax2.plot(xi_pct, lam_def, color='#b03a2e', lw=1.45, label=r'deficit ($g=20\%$, $k^*=3$)')
    ax2.plot(xi_pct, lam_sf, color='#1f4e79', lw=1.35, ls='--', label=r'self-funding ($g=5\%$, $J=0$)')
    ax2.axhline(1.25, color='0.55', lw=0.7, ls=':')
    ax2.axvline(xi_floor, color='#1f4e79', lw=0.75, ls=':')
    ax2.text(7.9, 1.254, r'$1+\lambda = 1.25$', fontsize=6.3, ha='right', va='bottom', color='0.35')
    ax2.text(xi_floor + 0.18, 1.185, 'CET1 floor\n' r'($c_0{-}\xi=\underline{c}$)', fontsize=6.1,
             color='#1f4e79', ha='left', va='center')
    ax2.annotate(
        r'cliff $h_0{-}H^{(3)}/A_0$', (xi_cliff + 0.04, 1.004), xytext=(1.05, 1.132),
        fontsize=5.9, color='#7b241c',
        arrowprops={'arrowstyle': '->', 'lw': 0.65, 'color': '#7b241c'}
    )

    ax2.set_xlim(0.0, 8.0)
    ax2.set_ylim(0.985, 1.385)
    ax2.set_xlabel('charge-off shock $\\xi$ (% of initial RWA $A_0$)', labelpad=1.5, fontsize=7.5)
    ax2.set_ylabel(r'average amplification $\Lambda(\xi)=L(\xi)/(\xi A_0)$', labelpad=1.5, fontsize=7.3)
    ax2.set_title(r'Corollary 12: pre-floor shock amplification ($c_0=13.5\%$)', fontsize=7.3, pad=4)
    ax2.legend(loc='upper left', fontsize=5.9, frameon=True, facecolor='white', framealpha=0.95,
               edgecolor='0.8', handlelength=1.2, labelspacing=0.20, borderaxespad=0.52)
    ax2.tick_params(labelsize=6.8)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    fig.subplots_adjust(left=0.078, right=0.985, bottom=0.18, top=0.88, wspace=0.24)
    fig.savefig(os.path.join(HERE, 'carw_and_shock_cliff.png'), dpi=300)


if __name__ == '__main__':
    main()
