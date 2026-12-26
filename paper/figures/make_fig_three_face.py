"""Generate Section 5 three-face bipartite matching & non-monotone extrema figure."""

# Standard Library
from math import factorial, log10
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyBboxPatch


OUT_PDF = Path(__file__).resolve().parent / 'fig_three_face_model.pdf'
OUT_PNG = Path(__file__).resolve().parent / 'fig_three_face_model.png'

NAVY = '#1B365D'
STEEL = '#2A6F97'
CORAL = '#C85A32'
GREEN = '#2E7D5B'
SLATE = '#334155'
BG = '#F7F9FC'
BORDER = '#D2DCE8'


def draw_bipartite(ax):
    """Draw the k=5 maximal A_5 3-face bipartite 3-matching model."""
    ax.set_xlim(-0.12, 1.12)
    ax.set_ylim(-0.22, 1.16)
    ax.axis('off')
    ax.add_patch(FancyBboxPatch(
        (-0.10, -0.19), 1.20, 1.24, boxstyle='round,pad=0.015,rounding_size=0.03',
        facecolor=BG, edgecolor=BORDER, linewidth=0.9, zorder=0
    ))
    ax.text(
        0.50, 1.13, 'A. Bipartite $3$-matching model ($k=5, G=A_5$)',
        ha='center', va='center', fontsize=8.3, fontweight='bold', color=NAVY
    )

    k = 5
    # Right-to-left: a(x) = (x+1) mod 5, t = (4 2 1), b = t * a^{-1}
    a_map = [(x + 1) % k for x in range(k)]
    t_map = {0: 0, 1: 4, 2: 1, 3: 3, 4: 2}
    b_map = [t_map[(x - 1) % k] for x in range(k)]
    assert b_map == [2, 0, 4, 1, 3]

    ys = [0.80, 0.63, 0.46, 0.29, 0.12]
    x_a, x_b = 0.18, 0.82

    # Column labels
    ax.text(x_a, 0.94, 'Part $A$', ha='center', va='center', fontsize=8.0, fontweight='bold', color=NAVY)
    ax.text(x_b, 0.94, 'Part $B_0$', ha='center', va='center', fontsize=8.0, fontweight='bold', color=STEEL)

    # Matching 0: p_0 = id (solid navy)
    for x in range(k):
        ax.plot([x_a, x_b], [ys[x], ys[x]], color=NAVY, linewidth=1.4, alpha=0.85, zorder=2)
    # Matching 1: p_1 = a (dashed steel)
    for x in range(k):
        ax.plot([x_a, x_b], [ys[x], ys[a_map[x]]], color=STEEL, linewidth=1.3, linestyle='--', alpha=0.85, zorder=2)
    # Matching 2: p_2 = b = t a^{-1} (dotted/solid coral)
    for x in range(k):
        ax.plot([x_a, x_b], [ys[x], ys[b_map[x]]], color=CORAL, linewidth=1.45, linestyle=':', alpha=0.95, zorder=3)

    for x in range(k):
        ax.scatter([x_a], [ys[x]], s=140, facecolor='white', edgecolor=NAVY, linewidth=1.5, zorder=4)
        ax.text(x_a, ys[x], f'${x}$', ha='center', va='center', fontsize=8.0, fontweight='bold', color=NAVY, zorder=5)
        ax.scatter([x_b], [ys[x]], s=140, facecolor='white', edgecolor=STEEL, linewidth=1.5, zorder=4)
        ax.text(x_b, ys[x], f'${x}\'$', ha='center', va='center', fontsize=8.0, fontweight='bold', color=STEEL, zorder=5)

    # Manual legend at bottom
    ax.plot([0.00, 0.10], [-0.04, -0.04], color=NAVY, linewidth=1.6)
    ax.text(0.12, -0.04, '$p_0=1$', va='center', fontsize=7.5, color=NAVY)
    ax.plot([0.34, 0.44], [-0.04, -0.04], color=STEEL, linewidth=1.5, linestyle='--')
    ax.text(0.46, -0.04, '$p_1=a$', va='center', fontsize=7.5, color=STEEL)
    ax.plot([0.67, 0.77], [-0.04, -0.04], color=CORAL, linewidth=1.7, linestyle=':')
    ax.text(0.79, -0.04, '$p_2=t a^{-1}$', va='center', fontsize=7.5, color=CORAL)

    ax.text(
        0.50, -0.14, 'Three $10$-gon faces; $|R|=18{,}662{,}400{,}000$',
        ha='center', va='center', fontsize=7.3, color=SLATE
    )


def draw_nonmonotone_min(ax):
    """Plot exact sharp minimum |R| for k = 1, 3, 5, 7, 9, 11 highlighting k=7 -> k=9 drop."""
    ks = [1, 3, 5, 7, 9, 11]
    mins = []
    deltas = []
    for k in ks:
        if k == 1:
            mins.append(24)
            deltas.append(3)
        elif k == 3:
            mins.append(648)
            deltas.append(1)
        else:
            d = 1 if k % 3 == 0 else 3
            mins.append(8 * d * (k ** 4))
            deltas.append(d)

    ax.set_facecolor(BG)
    for spine in ('top', 'right'):
        ax.spines[spine].set_visible(False)
    ax.spines['left'].set_color(BORDER)
    ax.spines['bottom'].set_color(BORDER)

    # Plot on linear k-axis vs log10(min |R|) with crisp value callouts
    colors = [CORAL if d == 1 else GREEN for d in deltas]
    ax.plot(ks, [log10(m) for m in mins], color=SLATE, linewidth=1.4, linestyle='-', zorder=2)
    for k, m, d, col in zip(ks, mins, deltas, colors):
        marker = 'D' if d == 1 else 'o'
        ax.scatter([k], [log10(m)], s=52, facecolor=col, edgecolor='white', linewidth=0.9, marker=marker, zorder=4)

    # Highlight the non-monotone drop from k=7 (57,624) to k=9 (52,488)
    ax.annotate(
        '$k=7$ ($g=3$)\n$57{,}624$ ($\\delta=3$)',
        xy=(7, log10(57624)), xytext=(4.55, 5.25),
        fontsize=7.3, color=GREEN, fontweight='bold', ha='center',
        arrowprops={'arrowstyle': '->', 'color': GREEN, 'lw': 1.1}
    )
    ax.annotate(
        '$k=9$ ($g=4$)\n$52{,}488$ ($\\delta=1$)\nnon-monotone drop',
        xy=(9, log10(52488)), xytext=(8.6, 3.20),
        fontsize=7.3, color=CORAL, fontweight='bold', ha='center',
        arrowprops={'arrowstyle': '->', 'color': CORAL, 'lw': 1.1}
    )
    ax.text(1.42, log10(24) - 0.08, '$24$', fontsize=7.3, color=GREEN, ha='left', va='center')
    ax.text(3.38, log10(648) - 0.14, '$648$', fontsize=7.3, color=CORAL, ha='left', va='center')
    ax.text(4.65, log10(15000) + 0.18, '$15{,}000$', fontsize=7.1, color=GREEN, ha='right', va='bottom')
    ax.text(11.0, log10(351384) + 0.24, '$351{,}384$', fontsize=7.3, color=GREEN, ha='right', va='bottom')

    ax.set_title('B. Sharp minimum $|R|$ across odd $k = 2g+1$', fontsize=8.5, fontweight='bold', color=NAVY, pad=6)
    ax.set_xlabel('odd $k = v/2$ (green circle: $3 \\nmid k$, $\\delta=3$; red diamond: $3 \\mid k$, $\\delta=1$)', fontsize=7.3, color=SLATE)
    ax.set_ylabel('$\\log_{10}(\\min |R|)$', fontsize=7.8, color=SLATE)
    ax.set_xticks(ks)
    ax.set_ylim(1.0, 6.2)
    ax.set_xlim(0.4, 11.7)
    ax.tick_params(labelsize=7.6, colors=SLATE)
    ax.grid(axis='y', linestyle=':', color='#D5DEE8', linewidth=0.7, zorder=0)


def main():
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'mathtext.fontset': 'dejavusans',
    })
    fig = plt.figure(figsize=(6.45, 2.60), dpi=300)
    gs = fig.add_gridspec(1, 2, width_ratios=[1.0, 1.18], wspace=0.20, left=0.02, right=0.985, top=0.90, bottom=0.17)
    ax1 = fig.add_subplot(gs[0, 0])
    ax2 = fig.add_subplot(gs[0, 1])
    draw_bipartite(ax1)
    draw_nonmonotone_min(ax2)
    fig.savefig(OUT_PDF, facecolor='white')
    fig.savefig(OUT_PNG, dpi=300, facecolor='white')
    plt.close(fig)


if __name__ == '__main__':
    main()
