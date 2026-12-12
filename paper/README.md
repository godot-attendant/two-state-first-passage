# Building the research note

The [11-page PDF](main.pdf) is distributed with the [LaTeX source](main.tex). The source includes one file per section, a TikZ diagram of the lifted chain and a vector plot. Bibliographic entries are in [sections/references.tex](sections/references.tex).

## Compile the paper

Run these commands from the repository root with [Tectonic](https://tectonic-typesetting.github.io/) installed. The release was typeset with Tectonic 0.17.0. A first build can download packages and fonts.

```sh
cd paper
tectonic --keep-logs main.tex
```

The plot is already included, so no Python packages are required for this step. An alternative is to run XeLaTeX from this directory until references stabilize.

## Regenerate the plot

From the repository root, use a separate Python environment with NumPy and Matplotlib. The release used NumPy 2.4.3 and Matplotlib 3.10.8.

```sh
python -m pip install numpy==2.4.3 matplotlib==3.10.8
python scripts/figures.py
```

The script writes [figures/joint.pdf](figures/joint.pdf) and the [SVG preview](../docs/joint.svg). Both show the exact parameterization sampled for display. The plot plays no role in the formal proofs.

## Reading guide

| Pages | Content |
| --- | --- |
| 1–2 | Model, counting convention and Theorem 1 |
| 3–5 | Truncation, two-sided transform, differentiation and maximization |
| 6–7 | Pareto frontier, inverse problem and lower envelopes |
| 8 | Rational comparisons and local sensitivity |
| 9 | General entropy thresholds and the initial phase |
| 10–11 | Verification boundary, reproduction, related work and references |

The PDF links to the versioned code in `v1.0.0`. The [theorem index](../docs/proof-map.md) is also available locally.
