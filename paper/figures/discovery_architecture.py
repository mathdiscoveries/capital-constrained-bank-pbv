"""Section 1 figure: discovery and proof architecture of the paper.

Standalone box-and-arrow diagram. Writes discovery_architecture.png
(3.35 in wide, one column, 300 DPI) next to this script.
"""

# Standard Library
import os

# Third Party
import matplotlib

matplotlib.use('Agg')
import matplotlib.pyplot as plt  # noqa: E402
from matplotlib.patches import FancyArrowPatch  # noqa: E402
from matplotlib.patches import FancyBboxPatch  # noqa: E402

HERE = os.path.dirname(os.path.abspath(__file__))
plt.rcParams.update({
    'font.size': 7.0,
    'font.family': 'serif',
    'mathtext.fontset': 'cm',
})

BLUE = '#dbe7f3'
RED = '#f6dedb'
GREEN = '#e2efe3'
GREY = '#ececec'

# (key, x, y, w, h, text, colour) on a 100 x 118 canvas;
# central vertical gutter x in [47, 53] and outer margins x < 3, x > 97 keep routing clean.
BOXES = [
    ('search', 50, 111.5, 92, 9.5,
     'exact LP probes over bank capital plans\n'
     'and independent adversarial falsification pass', GREY),
    ('found', 50, 95.0, 92, 10.5,
     'foundations (Propositions 1–3): headroom balance,\n'
     r'4-sum weak duality, 2-piece self-funding ($g\leq R^*$)', BLUE),
    ('ladder', 25, 73.5, 43.5, 14.5,
     'hoarding (Thms. 4–5)\n'
     r'$(k^*+2)$-piece envelope,' '\n'
     r'slopes $\mu_m$, tie $\mu_{k^*+1}=1$', RED),
    ('kink', 75, 73.5, 43.5, 14.5,
     'growth kink (Thms. 7–8)\n'
     r'slope jump at $g=R^*$ &' '\n'
     r'4-regime diagram ($N\geq 2$)', RED),
    ('mono', 25, 51.0, 43.5, 13.5,
     'Cor. 6 & Cor. 12\n'
     r'$k^*$ statics, marginal $V^{\prime}>1$,' '\n'
     r'pre-floor shock cliff $\Lambda>1$', GREEN),
    ('rev', 75, 51.0, 43.5, 13.5,
     'reverse P/TBV (Thm. 9)\n'
     r'$0/1/2/1$ root counts &' '\n'
     'two-dilutive-root band', RED),
    ('carw', 25, 29.5, 43.5, 13.5,
     'CARW kink (Prop. 10)\n'
     r'jump $-R_{\mathrm{req}}(\bar w^*)/\bar w^*$' '\n'
     r'& domain $\Omega(g_T)$', GREEN),
    ('rotce', 75, 29.5, 43.5, 13.5,
     'ROTCE cone (Thm. 11)\n'
     'exact Gordon bias &\n'
     r'cone $(\max(0,g_T,L),U_B)$', RED),
    ('lean', 50, 8.5, 92, 10.5,
     'pure-kernel Lean 4 check: all 12 of 12 compared results\n'
     '(6 main, 4 propositions, 2 corollaries) + exact compute.py', GREY),
]


def draw_polyline(ax, pts, style='solid'):
    xs = [p[0] for p in pts[:-1]]
    ys = [p[1] for p in pts[:-1]]
    if len(pts) > 2:
        ax.plot(xs, ys, color='0.28', lw=0.65, linestyle=style, solid_joinstyle='round')
    ax.add_patch(
        FancyArrowPatch(
            pts[-2], pts[-1], arrowstyle='-|>', mutation_scale=6.5,
            lw=0.65, color='0.28', linestyle=style
        )
    )


def main() -> None:
    fig, ax = plt.subplots(figsize=(3.35, 3.65))
    ax.set_xlim(0, 100)
    ax.set_ylim(0, 118)
    ax.axis('off')
    pos = {}
    for key, x, y, w, h, text, col in BOXES:
        ax.add_patch(
            FancyBboxPatch(
                (x - w / 2, y - h / 2), w, h,
                boxstyle='round,pad=0.35,rounding_size=2',
                fc=col, ec='0.32', lw=0.6
            )
        )
        ax.text(x, y, text, ha='center', va='center', fontsize=6.8, linespacing=1.15)
        pos[key] = (x, y, w, h)

    # Clean non-crossing arrows using central gutter (x=50) and outer rails (x=1.4, x=98.6)
    draw_polyline(ax, [(50, 106.2), (50, 100.8)], style='dashed')    # search -> found
    draw_polyline(ax, [(38, 89.2), (25, 81.4)])                      # found -> ladder
    draw_polyline(ax, [(62, 89.2), (75, 81.4)])                      # found -> kink
    draw_polyline(ax, [(47.5, 73.5), (52.5, 73.5)])                  # ladder (Thm. 5) -> kink (Thm. 7)
    draw_polyline(ax, [(25, 65.6), (25, 58.4)])                      # ladder -> mono
    draw_polyline(ax, [(75, 65.6), (75, 58.4)])                      # kink -> rev
    # found (Prop. 3) -> rotce (Thm. 11) via clean right outer rail (x=98.6)
    draw_polyline(ax, [(97.25, 95.0), (98.6, 95.0), (98.6, 29.5), (97.5, 29.5)])
    # mono -> lean via clean left outer rail (x=1.4)
    draw_polyline(ax, [(2.5, 51.0), (1.4, 51.0), (1.4, 18.5), (18.0, 18.5), (18.0, 14.3)])
    # rev -> lean via clean central gutter (x=50)
    draw_polyline(ax, [(52.5, 51.0), (50.0, 51.0), (50.0, 14.3)])
    # carw -> lean and rotce -> lean straight down
    draw_polyline(ax, [(32.0, 22.1), (32.0, 14.3)])
    draw_polyline(ax, [(68.0, 22.1), (68.0, 14.3)])

    fig.subplots_adjust(left=0.01, right=0.99, bottom=0.01, top=0.99)
    fig.savefig(os.path.join(HERE, 'discovery_architecture.png'), dpi=300)


if __name__ == '__main__':
    main()
