# Sharp first-passage bounds for a two-state Markov ring

[![Lean 4.36.0](https://img.shields.io/badge/Lean-4.36.0-274D87)](lean-toolchain)
[![Mathlib v4.36.0](https://img.shields.io/badge/Mathlib-v4.36.0-006F68)](lake-manifest.json)
[![Research note](https://img.shields.io/badge/preprint-v1.0.0-65467E)](paper/main.pdf)

**[Read the paper](paper/main.pdf)** · [LaTeX source](paper/main.tex) · [Main theorem](Passage/Physical.lean#L127) · [Proof map](docs/proof-map.md) · [Exact examples](docs/examples.txt) · [Literature search](docs/literature.md)

At a fixed thermodynamic affinity, do uniform transition rates maximize both the skewness and the excess kurtosis of a cycle completion time? On a two-state ring the answer depends on the affinity. Uniform rates lose optimality for skewness first and for excess kurtosis later. The calculation also solves an inverse problem. Given the affinity, the two shape statistics determine the entire passage-time distribution up to its time scale.

This repository contains an English research note, a Lean 4 formalization and independent rational-arithmetic checks. It is an AI-assisted preprint without independent peer review.

## Results

Start at site 1. The forward cycle uses rates $u,v$ and the reverse cycle uses $w,z$, all strictly positive. On each visit to site 1 the outgoing rates are $u,w$, and on each visit to site 2 they are $v,z$. Only the $v$ and $w$ jumps change the cycle count, by $+1$ and $-1$, respectively. Set $A=\log(uv/(wz))>0$. Let $\kappa_j$ be the cumulants of the time to first reach $k$ net cycles.

$$
S=\sqrt{kA}\,\frac{\kappa_3}{\kappa_2^{3/2}},\qquad
K=kA\,\frac{\kappa_4}{\kappa_2^2}.
$$

These quantities are independent of the positive integer $k$. The fourth cumulant gives **excess** kurtosis. The two critical affinities for uniform rates are

| Objective | Uniform rates maximize it exactly when | Critical affinity |
| --- | --- | ---: |
| Scaled skewness $S$ | $A\le 4\operatorname{artanh}(1/\sqrt{3})$ | 2.63391579384… |
| Scaled excess kurtosis $K$ | $A\le 4\operatorname{artanh}\sqrt{\sqrt{2}-1}$ | 3.05714183896… |

Above the first transition, no single rate quadruple maximizes both. Each individual maximum is attainable at finite positive rates.

![Left, the two maximizing reciprocal variances separate at the skewness switch. Right, at affinity 3.45 the efficient arc runs between the maxima and excludes uniform rates.](docs/joint.svg)

### One parameter gives the entire joint image

Put $c=\coth(A/2)$ and $b=2\tanh(A/4)$. For fixed affinity the reciprocal one-cycle squared coefficient of variation $y$ traverses $1/c < y \le b$. The [joint theorem](Passage/Joint.lean#L33) characterizes every attainable pair and proves that its parameter is unique.

$$
\frac{S^2}{A}=y(3c-y)^2,\qquad
\frac{K}{A}=3c+6(2c^2-1)y-3cy^2.
$$

- The maxima occur at $y_S=\min(b,c)$ and $y_K=\min(b,2c-1/c)$. Uniform rates are exactly the endpoint $b$.
- The [Pareto frontier](Passage/Tradeoff.lean#L48) consists of the parameters between the two maximizers. Improving either statistic there requires sacrificing the other.
- The [infima](Passage/Tradeoff.lean#L101) are the smaller endpoint values. The [attainment criteria](Passage/Endpoints.lean#L50) distinguish finite rates from limiting sequences.
- The [recovery theorem](Passage/Recovery.lean#L62) identifies every nonnegative Laplace value in units of the one-cycle mean. Different microscopic rates can produce the same rescaled law.

### Two strict comparisons

The two-state row of [Wampler and Barato, arXiv:2110.14540v1, Table 1](https://arxiv.org/pdf/2110.14540v1#page=9) reports numerical transition values of 2.84 and 3.27. Both comparisons below keep the two directional products fixed. The gains are exact at every positive integer target.

| Affinity | Uniform rates | Competing rates | Increase | Lean proof |
| --- | --- | --- | --- | --- |
| $\log 16<2.78$ | $(4,4,1,1)$ | $(6,8/3,1,1)$ | $517277448486/37242973104875$ in $S^2/A$ | [skew_witness](Passage/Examples.lean#L43) |
| $\log 25<3.22$ | $(5,5,1,1)$ | $(8,25/8,1,1)$ | $1220740/46641747$ in $K/A$ | [kurt_witness](Passage/Examples.lean#L68) |

The numerical comparison is specific to the linked preprint and the logarithmic affinity convention. See [the literature record](docs/literature.md) for the version check, related problems and the limits of the search.

## Reproduce

With Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or newer installed, run

```sh
git clone https://github.com/godot-attendant/two-state-first-passage.git
cd two-state-first-passage
lake exe cache get
python scripts/verify.py
```

The wrapper builds the project, audits the axiom dependencies of all 83 public theorems and reruns the exact tests. Pass `--replay` to additionally replay the project modules with Lean's kernel. The standard library suffices for the Python tests. To run the basic checks separately, use

```sh
lake build
lake env lean Audit.lean
python scripts/check_examples.py
```

The [audit](Audit.lean) and its [transcript](docs/axioms.txt) report only `propext`, `Classical.choice` and `Quot.sound`. [Exact checks](scripts/check_examples.py) expand the physical-time quadratic through fourth order, test 288 integer quadruples at three thresholds and recover their variances. They also test site interchange, a change of time units and a direct sum over single jumps. See [verification details](docs/verification.md) and [paper build instructions](paper/README.md).

## Scope and provenance

The formal proof starts with integrated marked exponential jump weights. It covers the path-sum limit on both sides of zero, derivatives, attainable region, sharp bounds, reconstruction of the transform and the two witnesses. The probability-space interpretation, Laplace uniqueness and the large-threshold extension for other entropy increments are paper arguments. The [proof map](docs/proof-map.md) specifies the boundary.

[godot-attendant](https://github.com/godot-attendant) publishes this note with AI assistance from OpenAI Codex in derivation, proof development, testing and writing. No claim of historical priority or independent human validation is made. See [formalization.yaml](formalization.yaml) for the structured record and [CITATION.cff](CITATION.cff) for citation metadata.
