"""Render the paper's two-panel vector figure and GitHub preview.

Run with Python, NumPy and Matplotlib. The theorem and exact checks have
no dependency on the plotting software.
"""
import os
from pathlib import Path

os.environ.setdefault("SOURCE_DATE_EPOCH", "1797033600")
import matplotlib as mpl
mpl.use("Agg")
import matplotlib.pyplot as plt
import numpy as np

ROOT = Path(__file__).resolve().parents[1]
BLUE, TEAL, GOLD = "#254D8D", "#007B72", "#B74B0B"
INK, GRAY, GRID = "#162A40", "#627385", "#DAE4EA"
mpl.rcParams.update({
    "font.family": "DejaVu Sans", "font.size": 9, "axes.labelsize": 10,
    "axes.titlesize": 10.2, "axes.titleweight": "bold",
    "axes.titlelocation": "left", "axes.titlepad": 11,
    "mathtext.fontset": "dejavusans", "text.color": INK, "axes.labelcolor": INK,
    "axes.edgecolor": GRID, "xtick.color": GRAY, "ytick.color": GRAY,
    "pdf.fonttype": 42, "svg.hashsalt": "passage-v1", "svg.fonttype": "path",
    "axes.spines.right": False, "axes.spines.top": False,
})


def render():
    fig, (a, d) = plt.subplots(1, 2, figsize=(8.28, 3.42))
    fig.subplots_adjust(top=.86, left=.077, bottom=.174, right=.977, wspace=.29)
    for ax in (a, d):
        ax.tick_params(length=0, pad=5, labelsize=8.5)
        ax.grid(axis="y", color=GRID, linewidth=.6)
        ax.set_axisbelow(True)

    A = np.linspace(.001, 5.2, 2001)
    ts = 4*np.arctanh(1/np.sqrt(3))
    tk = 4*np.arctanh(np.sqrt(np.sqrt(2)-1))
    c, b = 1/np.tanh(A/2), 2*np.tanh(A/4)
    a.set(title="(a)  Optimizing the two statistics", xlabel=r"Cycle affinity  $A$",
          ylabel=r"Reciprocal variance  $y$", xlim=(0, 5.2), ylim=(0, 1.96),
          xticks=range(6), yticks=[0, .5, 1, 1.5])
    a.fill_between(A, 1/c, b, color="#E8F1F4")
    a.plot(A, 1/c, color=GRAY, lw=1.2, ls=(0, (3, 2.5)))
    a.plot(A, b, color=GRAY, lw=1.3)
    a.plot(A[A <= ts], b[A <= ts], color=INK, lw=2.3)
    a.plot(A[A >= ts], np.minimum(b, c)[A >= ts], color=BLUE, lw=2)
    a.plot(A[A >= ts], np.minimum(b, 2*c-1/c)[A >= ts], color=GOLD, lw=2)
    for x, color, t, align in [(ts, BLUE, "S", "right"), (tk, GOLD, "K", "left")]:
        y = 2*np.tanh(x/4)
        a.vlines(x, .02, y, colors=color, lw=.85, linestyles="dotted")
        a.scatter(x, y, s=23, color=color, zorder=4, edgecolor="white", linewidth=.7)
        a.text(x + (.07 if align == "left" else -.07), .15, "$A_"+t+"$",
               ha=align, va="bottom", color=color, fontsize=10)
    a.text(4.51, 1.74, r"$b$", color=GRAY, fontsize=11)
    a.text(4.60, 1.19, r"$y_K$", color=GOLD, fontsize=11)
    a.text(4.66, .815, r"$y_S$", color=BLUE, fontsize=11)
    a.text(1.25, .325, r"$1/c$", color=GRAY, fontsize=10)
    a.text(.39, 1.32, r"$y_S=y_K=b$", color=INK, fontsize=10)
    a.annotate("", xy=(1.93, .90), xytext=(1.48, 1.26),
               arrowprops={"arrowstyle": "-", "color": INK, "lw": .75})

    fixed = 3.45
    c, b = 1/np.tanh(fixed/2), 2*np.tanh(fixed/4)
    lo, v = 1/c, 2*c-1/c

    def point(y):
        return y*(3*c-y)**2, 3*c + 6*(2*c**2-1)*y - 3*c*y**2

    d.set(title=r"(b)  Joint image at $A=3.45$", xlabel=r"Squared skewness  $S^2/A$",
          ylabel=r"Excess kurtosis  $K/A$", xlim=(4.497, 4.888),
          ylim=(7.503, 7.793), xticks=[4.5, 4.6, 4.7, 4.8],
          yticks=[7.55, 7.6, 7.65, 7.7, 7.75])
    d.plot(*point(np.linspace(lo, b, 401)), color=GRAY, lw=1.6)
    d.plot(*point(np.linspace(c, v, 200)), color=TEAL, lw=3.5)
    for y, color, label, xy in [
        (lo, GRAY, r"$1/c$  (limit)", (4.628, 7.534)),
        (c, BLUE, r"$y_S$", (4.854, 7.672)),
        (v, GOLD, r"$y_K$", (4.753, 7.760)),
        (b, INK, r"$b$  (uniform)", (4.514, 7.576)),
    ]:
        d.scatter(*point(y), edgecolor=color, facecolor="white" if y == lo else color,
                  s=24, zorder=5, linewidth=1.15)
        d.text(*xy, label, color=color, va="center", fontsize=9.3)
    d.annotate("Pareto frontier", xy=point((c+v)/2), xytext=(4.515, 7.759),
               color=TEAL, ha="left", va="center", fontsize=9.1,
               arrowprops={"arrowstyle": "-", "lw": .8, "color": TEAL})
    path = ROOT / "paper" / "figures"
    path.mkdir(parents=True, exist_ok=True)
    fig.savefig(path / "joint.pdf", metadata={"Title": "The optimizers and the joint image"})
    svg = ROOT / "docs" / "joint.svg"
    fig.savefig(svg, metadata={"Date": None})
    lines = svg.read_text(encoding="utf-8").splitlines()
    svg.write_text("\n".join(line.rstrip() for line in lines) + "\n", encoding="utf-8", newline="\n")
    plt.close(fig)


if __name__ == "__main__":
    render()
