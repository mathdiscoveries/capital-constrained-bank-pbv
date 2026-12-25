"""Body figure: two-branch reverse-P/TBV non-injectivity (Thm. 9) and ROTCE ranking-inversion cone (Thm. 11).

Standalone: recomputes every curve and root in exact rational arithmetic.
Writes reverse_ptbv_and_rotce_cone.png (6.51 in x 2.38 in at 300 DPI).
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


def v_growth(N: int, R_star: Fr, r: Fr, lam: Fr, gT: Fr, g: Fr) -> Fr:
    x = (1 + g) / (1 + r)
    M_T = (R_star - gT) / (r - gT)
    if g <= R_star:
        return 1 + (R_star - r) * (sum(x ** k for k in range(N)) / (1 + r) + (x ** N) / (r - gT))
    return (
        (1 + lam)
        + ((1 + lam) * (R_star - r) / (1 + r)) * sum(x ** k for k in range(N))
        + (M_T - (1 + lam)) * (x ** N)
    )


def dv_plus(N: int, R_star: Fr, r: Fr, lam: Fr, gT: Fr, g: Fr) -> Fr:
    x = (1 + g) / (1 + r)
    M_T = (R_star - gT) / (r - gT)
    return (
        ((1 + lam) * (R_star - r) / (1 + r)) * sum(k * (x ** (k - 1)) for k in range(1, N))
        + N * (M_T - (1 + lam)) * (x ** (N - 1))
    ) / (1 + r)


def bisect(fn, lo: Fr, hi: Fr, steps: int = 36) -> Fr:
    flo = fn(lo)
    for _ in range(steps):
        mid = (lo + hi) / 2
        fmid = fn(mid)
        if fmid == 0:
            return mid
        if (flo > 0 and fmid > 0) or (flo < 0 and fmid < 0):
            lo, flo = mid, fmid
        else:
            hi = mid
    return (lo + hi) / 2


def main() -> None:
    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(6.51, 2.38), gridspec_kw={'width_ratios': [1.08, 1.0]}
    )

    # Panel A: Theorem 9 reverse P/TBV fold in Regime (iii)
    N, R_s, r, lam, gT = 10, Fr(12, 100), Fr(1, 10), Fr(7, 20), Fr(3, 100)
    g_pk = bisect(lambda g: dv_plus(N, R_s, r, lam, gT, g), R_s, Fr(1, 2))
    v_min = float((1 + R_s) / (1 + r))  # 56/55 ~ 1.0182
    v_Rs = float(v_growth(N, R_s, r, lam, gT, R_s))  # ~1.5396
    v_pk = float(v_growth(N, R_s, r, lam, gT, g_pk))  # ~1.5909

    # Shade preimage multiplicity bands
    ax1.axhspan(v_Rs, v_pk, color='#f6dedb', alpha=0.72, zorder=0,
                label=r'2 dilutive roots ($v(R^*)<P<v_{\max}$)')
    ax1.axhspan(v_min, v_Rs, color='#dbe7f3', alpha=0.50, zorder=0,
                label=r'1 self-funding + 1 dilutive')

    gs_left = [Fr(k, 100) for k in range(-15, 13)]   # -15%..12%
    gs_right = [Fr(k, 100) for k in range(12, 62)]   # 12%..61%
    ax1.plot([float(g) * 100 for g in gs_left],
             [float(v_growth(N, R_s, r, lam, gT, g)) for g in gs_left],
             color='#1f4e79', lw=1.45, label=r'$v_-(g)$ ($g\leq R^*$)')
    ax1.plot([float(g) * 100 for g in gs_right],
             [float(v_growth(N, R_s, r, lam, gT, g)) for g in gs_right],
             color='#b03a2e', lw=1.45, label=r'$v_+(g)$ ($g\geq R^*$)')

    # Horizontal witness lines: P_mix = 7/5 (1.40) and P_dil = 39/25 (1.56)
    P_mix, P_dil = Fr(7, 5), Fr(39, 25)
    g1m = bisect(lambda g: v_growth(N, R_s, r, lam, gT, g) - P_mix, Fr(0), R_s)
    g2m = bisect(lambda g: v_growth(N, R_s, r, lam, gT, g) - P_mix, g_pk, Fr(3, 5))
    g1d = bisect(lambda g: v_growth(N, R_s, r, lam, gT, g) - P_dil, R_s, g_pk)
    g2d = bisect(lambda g: v_growth(N, R_s, r, lam, gT, g) - P_dil, g_pk, Fr(3, 5))

    ax1.axhline(float(P_mix), color='#1f4e79', lw=0.75, ls='--', zorder=2)
    ax1.axhline(float(P_dil), color='#7b241c', lw=0.75, ls='--', zorder=2)
    ax1.axhline(v_min, color='0.45', lw=0.7, ls=':', zorder=2)

    ax1.plot([float(g1m) * 100, float(g2m) * 100], [float(P_mix)] * 2, 's', color='#1f4e79', ms=3.8, zorder=5)
    ax1.plot([float(g1d) * 100, float(g2d) * 100], [float(P_dil)] * 2, 'D', color='#7b241c', ms=3.8, zorder=5)
    ax1.plot([float(R_s) * 100], [v_Rs], 'o', color='#222222', ms=3.5, zorder=6)
    ax1.plot([float(g_pk) * 100], [v_pk], '^', color='#b03a2e', ms=4.5, zorder=6)

    ax1.text(51.5, v_min + 0.015, r'$v_{\min}^-=56/55$', fontsize=6.2, ha='right', va='bottom', color='0.35')
    ax1.text(-13.5, float(P_dil) + 0.015, r'$P=39/25$', fontsize=6.2, ha='left', va='bottom', color='#7b241c')
    ax1.text(-13.5, float(P_mix) + 0.015, r'$P=7/5$', fontsize=6.2, ha='left', va='bottom', color='#1f4e79')
    ax1.annotate(r'kink $R^*=12\%$', (12.2, v_Rs - 0.010), xytext=(17.5, 1.445), fontsize=6.1,
                 arrowprops={'arrowstyle': '->', 'lw': 0.6, 'color': '0.3'})
    ax1.annotate(r'smooth peak $g_{\mathrm{peak}}$', (float(g_pk) * 100, v_pk), xytext=(37.0, 1.665), fontsize=6.2,
                 color='#b03a2e', arrowprops={'arrowstyle': '->', 'lw': 0.6, 'color': '#b03a2e'})

    ax1.set_xlim(-15.0, 60.0)
    ax1.set_ylim(0.58, 1.76)
    ax1.set_xlabel('stage-1 RWA growth rate $g$ (%)', labelpad=1.5, fontsize=7.5)
    ax1.set_ylabel(r'justified P/TBV $v(g)$', labelpad=1.5, fontsize=7.5)
    ax1.set_title(r'Theorem 9: two-branch reverse P/TBV ($N=10,\,R^*=12\%$)', fontsize=7.4, pad=4)
    ax1.legend(loc='lower left', fontsize=6.5, frameon=True, facecolor='white', framealpha=0.94,
               edgecolor='0.8', handlelength=1.4, labelspacing=0.22, borderaxespad=0.60)
    ax1.tick_params(labelsize=6.8)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # Panel B: Theorem 11 ROTCE ranking-inversion cone in (c_B, R_B*) plane
    r_11, r0_11 = Fr(1, 10), Fr(3, 100)
    cA, RA = Fr(1, 10), Fr(13, 100)
    cBs = [Fr(k, 1000) for k in range(100, 221, 5)]  # 10% to 22%
    cB_pct = [float(c) * 100 for c in cBs]
    L_pct = [float(r_11 + (c / cA) * (RA - r_11)) * 100 for c in cBs]
    U_pct = [float(r0_11 + (c / cA) * (RA - r0_11)) * 100 for c in cBs]

    ax2.fill_between(cB_pct, L_pct, U_pct, color='#f6dedb', alpha=0.85,
                     label=r'inversion cone: $M_{\mathrm{true}}(B)>M_{\mathrm{true}}(A)$' '\n'
                           r'but $\mathrm{ROTCE}_0(B)<\mathrm{ROTCE}_0(A)$')
    ax2.plot(cB_pct, U_pct, color='#b03a2e', lw=1.25, label=r'upper ray $U_B = r_0 + \theta(R_A^*-r_0)$')
    ax2.plot(cB_pct, L_pct, color='#1f4e79', lw=1.25, label=r'lower ray $L = r + \theta(R_A^*-r)$')

    ax2.plot([10.0], [13.0], 'o', color='#222222', ms=4.3, zorder=6)
    ax2.annotate(r'Bank $A$' '\n' r'$(10\%, 13\%)$', (10.0, 13.0), xytext=(10.5, 10.6),
                 fontsize=6.4, arrowprops={'arrowstyle': '->', 'lw': 0.6, 'color': '#222222'})
    ax2.plot([15.0], [16.0], 'D', color='#7b241c', ms=4.3, zorder=6)
    ax2.annotate(r'Bank $B$ $(15\%, 16\%)$' '\n' r'$M_{\mathrm{true}}\uparrow$, $\mathrm{ROTCE}_0\downarrow$',
                 (15.25, 16.05), xytext=(16.1, 17.3), fontsize=5.8, color='#7b241c', va='center',
                 arrowprops={'arrowstyle': '->', 'lw': 0.65, 'color': '#7b241c'})

    L202 = float(r_11 + Fr(202, 100) * (RA - r_11)) * 100
    U202 = float(r0_11 + Fr(202, 100) * (RA - r0_11)) * 100
    ax2.annotate('', xy=(20.2, U202), xytext=(20.2, L202),
                 arrowprops={'arrowstyle': '<->', 'lw': 0.75, 'color': '#444444'})
    ax2.text(20.4, 0.5 * (L202 + U202), r'$(\theta{-}1)(r{-}r_0)$', fontsize=5.7, va='center', color='#333333')

    ax2.set_xlim(9.5, 23.4)
    ax2.set_ylim(9.5, 30.2)
    ax2.set_xlabel('Bank $B$ initial CET1 ratio $c_B$ (%)', labelpad=1.5, fontsize=7.5)
    ax2.set_ylabel('Bank $B$ core return $R_B^*$ (%)', labelpad=1.5, fontsize=7.5)
    ax2.set_title(r'Theorem 11: ROTCE inversion cone ($\underline{c}=c_A=10\%$)', fontsize=7.4, pad=4)
    ax2.legend(loc='upper left', fontsize=6.0, frameon=True, facecolor='white', framealpha=0.94,
               edgecolor='0.8', handlelength=1.4, labelspacing=0.20, borderaxespad=0.45)
    ax2.tick_params(labelsize=6.8)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    fig.subplots_adjust(left=0.078, right=0.985, bottom=0.18, top=0.88, wspace=0.23)
    fig.savefig(os.path.join(HERE, 'reverse_ptbv_and_rotce_cone.png'), dpi=300)


if __name__ == '__main__':
    main()
