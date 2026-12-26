"""Generate Page-1 wide hero graphic (3.62:1) for oriented cubic map Rubik groups."""

# Standard Library
from math import factorial, log10
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch, Polygon


OUT = Path(__file__).resolve().parent / 'hero_rubik_covering.png'

NAVY = '#1B365D'
STEEL = '#2A6F97'
CORAL = '#C85A32'
GREEN = '#2E7D5B'
SLATE = '#4A5568'
BG = '#F7F9FC'
BORDER = '#D2DCE8'


def draw_panel_a(ax):
    """Base tetrahedron Q (n=4, m=6, f=4) with spanning tree and voltage edges."""
    ax.set_xlim(-0.02, 1.02)
    ax.set_ylim(-0.11, 1.06)
    ax.axis('off')
    ax.add_patch(FancyBboxPatch(
        (0.0, -0.08), 1.0, 1.11, boxstyle='round,pad=0.012,rounding_size=0.04',
        facecolor=BG, edgecolor=BORDER, linewidth=0.9, zorder=0
    ))
    ax.text(
        0.50, 0.99, 'A. Base quotient $Q$ ($n=4, m=6$)',
        ha='center', va='top', fontsize=6.3, fontweight='bold', color=NAVY
    )
    pts = {0: (0.50, 0.77), 1: (0.17, 0.17), 2: (0.83, 0.17), 3: (0.50, 0.41)}
    ax.add_patch(Polygon([pts[0], pts[1], pts[3]], closed=True, facecolor='#DCEAF7', alpha=0.55, edgecolor='none', zorder=1))
    ax.add_patch(Polygon([pts[0], pts[2], pts[3]], closed=True, facecolor='#FDE8DF', alpha=0.55, edgecolor='none', zorder=1))
    ax.add_patch(Polygon([pts[1], pts[2], pts[3]], closed=True, facecolor='#DFF2E8', alpha=0.55, edgecolor='none', zorder=1))

    for u, v in [(0, 2), (0, 3), (1, 2), (1, 3)]:
        ax.plot([pts[u][0], pts[v][0]], [pts[u][1], pts[v][1]], color=NAVY, linewidth=1.6, zorder=2)
    for u, v in [(0, 1), (2, 3)]:
        ax.plot([pts[u][0], pts[v][0]], [pts[u][1], pts[v][1]], color=CORAL, linewidth=2.2, linestyle='--', zorder=3)

    ax.text(0.24, 0.56, 'flip $(0\\,1)$', fontsize=6.7, color=CORAL, fontweight='bold', ha='right')
    ax.text(0.84, 0.44, 'flip\n$(0\\,1)$', fontsize=6.5, color=CORAL, fontweight='bold', ha='center', va='center', linespacing=1.05)

    for idx, (x, y) in pts.items():
        ax.scatter([x], [y], s=95, facecolor='white', edgecolor=NAVY, linewidth=1.5, zorder=4)
        ax.text(x, y, f'${idx}$', ha='center', va='center', fontsize=7.4, fontweight='bold', color=NAVY, zorder=5)

    ax.text(
        0.50, 0.01, '4 triangles; 2 twisted edges',
        ha='center', va='center', fontsize=6.9, color=SLATE
    )


def draw_panel_b(ax):
    """Degree-2 cover M -> Q (torus, 4 hexagons, v=8, e=12) showing fiber lockstep."""
    ax.set_xlim(-0.02, 1.02)
    ax.set_ylim(-0.11, 1.06)
    ax.axis('off')
    ax.add_patch(FancyBboxPatch(
        (0.0, -0.08), 1.0, 1.11, boxstyle='round,pad=0.012,rounding_size=0.04',
        facecolor=BG, edgecolor=BORDER, linewidth=0.9, zorder=0
    ))
    ax.text(
        0.50, 0.99, 'B. Torus cover $M$ ($v=8, e=12$)',
        ha='center', va='top', fontsize=7.6, fontweight='bold', color=NAVY
    )

    xs = [0.15, 0.383, 0.617, 0.85]
    y_top, y_bot = 0.68, 0.28
    for i, x in enumerate(xs):
        ax.add_patch(FancyBboxPatch(
            (x - 0.082, y_bot - 0.095), 0.164, (y_top - y_bot) + 0.19,
            boxstyle='round,pad=0.01,rounding_size=0.03',
            facecolor='#E8F1F8', edgecolor=STEEL, linewidth=0.85, linestyle=':', zorder=1
        ))
        ax.text(x, 0.11, f'fiber ${i}$', ha='center', va='center', fontsize=6.6, color=STEEL)

    for u, v in [(0, 2), (0, 3), (1, 2), (1, 3)]:
        rad = 0.22 if abs(u - v) > 1 else 0.0
        for y in (y_top, y_bot):
            arc = FancyArrowPatch(
                (xs[u], y), (xs[v], y),
                connectionstyle=f'arc3,rad={rad if y == y_top else -rad}',
                arrowstyle='-', color=NAVY, linewidth=1.0, alpha=0.65, zorder=2
            )
            ax.add_patch(arc)
    for u, v in [(0, 1), (2, 3)]:
        ax.plot([xs[u], xs[v]], [y_top, y_bot], color=CORAL, linewidth=1.5, linestyle='--', zorder=3)
        ax.plot([xs[u], xs[v]], [y_bot, y_top], color=CORAL, linewidth=1.5, linestyle='--', zorder=3)

    for i, x in enumerate(xs):
        ax.scatter([x], [y_top], s=78, facecolor=NAVY, edgecolor='white', linewidth=0.7, zorder=4)
        ax.scatter([x], [y_bot], s=78, facecolor=CORAL, edgecolor='white', linewidth=0.7, zorder=4)
        ax.text(x, y_top, f'${i}_0$', ha='center', va='center', fontsize=6.2, color='white', fontweight='bold', zorder=5)
        ax.text(x, y_bot, f'${i}_1$', ha='center', va='center', fontsize=6.2, color='white', fontweight='bold', zorder=5)

    ax.text(
        0.50, 0.01, '$|R|\\approx 1.91\\times 10^9$ vs. Conj. 1 ($\\approx 4.33\\times 10^{19}$)',
        ha='center', va='center', fontsize=6.0, color=CORAL, fontweight='bold'
    )


def draw_panel_c(ax):
    """Exact log10|R| envelope for 3-face maps (k = 1, 3, 5, 7, 9, 11)."""
    ks = [1, 3, 5, 7, 9, 11]
    min_y, max_y, conj_y = [], [], []
    for k in ks:
        if k == 1:
            mn = mx = 24
        elif k == 3:
            mn = mx = 648
        else:
            mn = (8 if k % 3 == 0 else 24) * (k ** 4)
            mx = 24 * ((factorial(k) // 2) ** 5)
        v_c, e_c = 2 * k, 3 * k
        conj = factorial(v_c) * (3 ** (v_c - 1)) * (factorial(e_c) // 2) * (2 ** (e_c - 1))
        min_y.append(log10(mn))
        max_y.append(log10(mx))
        conj_y.append(log10(conj))

    ax.set_facecolor(BG)
    for spine in ('top', 'right'):
        ax.spines[spine].set_visible(False)
    ax.spines['left'].set_color(BORDER)
    ax.spines['bottom'].set_color(BORDER)

    ax.fill_between(ks, min_y, max_y, color='#D6E6F2', alpha=0.65, zorder=1)
    ax.plot(ks, conj_y, color=CORAL, linestyle='--', marker='s', markersize=3.8, linewidth=1.5, label='Conj. 1 bound', zorder=3)
    ax.plot(ks, max_y, color=NAVY, marker='o', markersize=3.8, linewidth=1.7, label='Thm. B max ($A_k$)', zorder=4)
    ax.plot(ks, min_y, color=GREEN, marker='^', markersize=4.0, linewidth=1.7, label='Thm. B min ($C_k$)', zorder=4)

    ax.set_title('C. Three-face orders ($f=3$)', fontsize=7.6, fontweight='bold', color=NAVY, pad=4)
    ax.set_xlabel('odd $k = v/2 = 2g+1$', fontsize=7.0, color=SLATE, labelpad=1)
    ax.set_ylabel('$\\log_{10}|R|$', fontsize=7.0, color=SLATE, labelpad=1)
    ax.set_xticks(ks)
    ax.set_ylim(0, 84)
    ax.set_yticks([0, 20, 40, 60, 80])
    ax.tick_params(labelsize=6.8, colors=SLATE, length=2.5)
    ax.grid(axis='y', linestyle=':', color='#D5DEE8', linewidth=0.7, zorder=0)
    ax.legend(loc='upper left', fontsize=6.4, frameon=True, facecolor='white', edgecolor=BORDER, borderpad=0.3, handlelength=1.4)


def main():
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'mathtext.fontset': 'dejavusans',
    })
    fig = plt.figure(figsize=(6.51, 1.80), dpi=300)
    gs = fig.add_gridspec(1, 3, width_ratios=[1.02, 1.15, 1.18], wspace=0.18, left=0.012, right=0.985, top=0.91, bottom=0.19)
    ax_a = fig.add_subplot(gs[0, 0])
    ax_b = fig.add_subplot(gs[0, 1])
    ax_c = fig.add_subplot(gs[0, 2])
    draw_panel_a(ax_a)
    draw_panel_b(ax_b)
    draw_panel_c(ax_c)
    fig.savefig(OUT, dpi=300, facecolor='white')
    plt.close(fig)


if __name__ == '__main__':
    main()
