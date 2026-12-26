"""Generate Section 1 Discovery & Proof Architecture figure (PDF + PNG)."""

# Standard Library
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import FancyArrowPatch, FancyBboxPatch


OUT_PDF = Path(__file__).resolve().parent / 'fig_proof_architecture.pdf'
OUT_PNG = Path(__file__).resolve().parent / 'fig_proof_architecture.png'

NAVY = '#1B365D'
STEEL = '#2A6F97'
CORAL = '#C85A32'
GREEN = '#2E7D5B'
AMBER = '#9C6615'
SLATE = '#334155'


TITLE_SIZE = 7.2
BODY_SIZE = 7.0
# Four equal stage boxes per branch, left edge to right edge
STAGE_X0, STAGE_X1, STAGE_GAP = 0.182, 0.995, 0.042
STAGE_W = (STAGE_X1 - STAGE_X0 - 3 * STAGE_GAP) / 4


def _box(ax, x, y, w, h, title, body, fc, ec, title_color=NAVY):
    ax.add_patch(FancyBboxPatch(
        (x, y), w, h, boxstyle='round,pad=0.012,rounding_size=0.025',
        facecolor=fc, edgecolor=ec, linewidth=1.2, zorder=2
    ))
    ax.text(x + w / 2, y + h - 0.04, title, ha='center', va='top',
            fontsize=TITLE_SIZE, fontweight='bold', color=title_color,
            zorder=3)
    ax.text(x + w / 2, y + h / 2 - 0.035, body, ha='center', va='center',
            fontsize=BODY_SIZE, color=SLATE, linespacing=1.25, zorder=3)


def _arrow(ax, x1, y1, x2, y2, color=NAVY):
    ax.add_patch(FancyArrowPatch(
        (x1, y1), (x2, y2), arrowstyle='-|>,head_length=4.5,head_width=2.6',
        color=color, linewidth=1.3, zorder=3
    ))


def _stage_x(i):
    return STAGE_X0 + i * (STAGE_W + STAGE_GAP)


def main():
    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'mathtext.fontset': 'dejavusans',
    })
    fig, ax = plt.subplots(figsize=(6.45, 3.0), dpi=300)
    ax.set_xlim(-0.015, 1.015)
    ax.set_ylim(-0.02, 1.01)
    ax.axis('off')

    # Root input box on far left
    _box(
        ax, 0.005, 0.30, 0.135, 0.42,
        'Oriented\ncubic map $M$',
        'Connected,\ncellular,\nsimple faces\n$(v, e, f)$',
        '#EEF3F9', NAVY
    )

    # Top lane label: f >= 4 (Theorem A)
    ax.text(0.185, 0.975, 'Branch I: $f \\geq 4$ faces (Theorem A, '
            'parameterized only by atomic Jones 2014 / CFSG)',
            fontsize=7.7, fontweight='bold', color=NAVY, ha='left',
            va='top')
    # Bottom lane label: f = 3 (Theorem B)
    ax.text(0.185, 0.525, 'Branch II: $f = 3$ faces (Theorem B & Extrema, '
            'unconditional and CFSG-free)',
            fontsize=7.7, fontweight='bold', color=GREEN, ha='left',
            va='top')

    # Top branch boxes (y=0.585..0.905)
    top_y, top_h = 0.585, 0.32
    top = [
        ('1. Color refinement',
         'Quotient $M \\to Q$\ndegree $d$, $n\\geq 4$\nvertex & edge\n'
         'actions primitive',
         '#F4F8FC', STEEL, NAVY),
        ('2. Base image $P$',
         'Jones Thm. 1.2 (CFSG)\n$+\\,s_F^3$ rules out\n'
         '$\\mathrm{PGL}_2(7)$ at $n=8$\n'
         '$\\Rightarrow P \\leq S_n\\times S_m$',
         '#FEF4EE', CORAL, CORAL),
        ('3. Separation',
         'Coboundary $D=0$\nPair projections +\nLCS descent:\n'
         '$[L_V,L_V]^n\\times[L_E,L_E]^m$',
         '#F4F8FC', STEEL, NAVY),
        ('4. Exact $R$ & Cor.',
         '$H_1\\cong W_m(2)$\n$H_2\\cong D_m(G)\\,\\rtimes\\,A_m$\n'
         '$H_3\\cong W_n(3)$\nPlanar $\\Rightarrow d=1$',
         '#EBF4EC', GREEN, GREEN),
    ]
    # Bottom branch boxes (y=0.03..0.45). Box 3 follows the written
    # proof of Theorem B: Y' <= Z(Y) alone does not force Y abelian
    # (D_8); the proof adds that r_0 r_1 acts trivially on Y/Y', so the
    # pairwise commuting factors X_0, X_1, X_2 have equal images there.
    # Box 4 states Theorem B extrema exactly (odd k >= 5).
    bot_y, bot_h = 0.03, 0.42
    bot = [
        ('1. Bipartite model',
         '$v=2k$ ($k$ odd)\n3 matchings $1,a,b$\n$a,b,b^{-1}a$ full\n'
         '$k$-cycles in $S_k$'),
        ('2. Corners & $\\delta$',
         '$R_V\\cong G^2\\rtimes S_2$\n$\\delta\\in\\{1,3\\}$ via\n'
         '$\\chi:G\\to C_3$\n$H_3\\cong C_\\delta$'),
        ('3. Edge freedom',
         '$Y=(G^3\\times W_3(2))/Z$\n$Y\'\\leq Z(Y)$, and the\n'
         'commuting $X_0,X_1,X_2$\nagree in $Y/Y\'$\n'
         '$\\Rightarrow Y$ abelian, so\n$Z=D_3(G)\\times W_3(2)$'),
        ('4. Sharp extrema',
         '$|R|=8\\delta|G|^5/|B|$\nFor odd $k\\geq 5$:\n'
         'min $8k^4$ if $3\\mid k$,\nelse $24k^4$;\n'
         'max $24(k!/2)^5$\nDisproof at $k=3$'),
    ]
    for i, (title, body, fc, ec, tc) in enumerate(top):
        _box(ax, _stage_x(i), top_y, STAGE_W, top_h, title, body, fc, ec,
             title_color=tc)
    for i, (title, body) in enumerate(bot):
        fc = '#EBF4EC' if i == 3 else '#F2F9F4'
        _box(ax, _stage_x(i), bot_y, STAGE_W, bot_h, title, body, fc,
             GREEN, title_color=GREEN)

    # Connecting arrows sitting cleanly inside inter-box gaps
    _arrow(ax, 0.153, 0.62, 0.173, 0.72, NAVY)
    _arrow(ax, 0.153, 0.40, 0.173, 0.27, GREEN)
    top_mid, bot_mid = top_y + top_h / 2, bot_y + bot_h / 2
    for i in range(3):
        # FancyBboxPatch pad (0.012) widens each drawn box
        x_start = _stage_x(i) + STAGE_W + 0.012
        x_end = _stage_x(i + 1) - 0.012
        _arrow(ax, x_start, top_mid, x_end, top_mid, STEEL)
        _arrow(ax, x_start, bot_mid, x_end, bot_mid, GREEN)

    fig.subplots_adjust(left=0.0, right=1.0, top=1.0, bottom=0.0)
    fig.savefig(OUT_PDF, facecolor='white')
    fig.savefig(OUT_PNG, dpi=300, facecolor='white')
    plt.close(fig)


if __name__ == '__main__':
    main()
