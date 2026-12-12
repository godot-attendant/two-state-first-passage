# Map from the paper to Lean

[Paper](../paper/main.pdf) · [Library entry point](../Passage.lean) · [Audit](../Audit.lean) · [Build instructions](verification.md)

The namespace is `Passage`. Start with [`physical_envelopes`](../Passage/Physical.lean#L127) for the bounds, [`physical_joint`](../Passage/Joint.lean#L33) for the unique parameter, or [`Rates.transform_identified`](../Passage/Recovery.lean#L62) for recovery. The numbers refer to v1.0.0. In Lean code, `a : Rates` denotes the entire rate quadruple. In the paper, the scalar $a$ denotes its sum.

## What is being optimized?

[`Rates`](../Passage/JumpLaw.lean#L29) has four positive real fields $u,v,w,z$ and a proof that $wz<uv$. The transform is the limit of truncated path sums. The first-passage cumulants are iterated derivatives of its negative logarithm, with the sign $(-1)^{n+1}$. The statistics [`Rates.skewness` and `Rates.excess`](../Passage/Physical.lean#L27) use the signed third cumulant and the fourth cumulant.

| Paper notation | Lean name | Meaning |
| --- | --- | --- |
| $p,q$ | `Rates.p`, `Rates.q` | Geometric means of the forward and backward rates |
| $a,D,\tau$ | `Rates.total`, `Rates.gap`, `Rates.scale` | Total rate, product difference and one-cycle mean |
| $A$ | `Rates.affinity` or `aff p q` | Natural log of the product ratio |
| $x,c,b$ | `coord`, `bias`, `cap` | Coordinates determined by affinity |
| $t,y$ | `Rates.varianceParameter`, `1 / a.varianceParameter` | Relative one-cycle variance and its reciprocal |
| $F_c,G_c$ | `skew`, `kurt` | Normalized quantities $S^2/A$ and $K/A$ |
| $y_\circ,y_S,y_K$ | `vertex`, `sArg`, `kArg` | Quadratic vertex and constrained maximizers |
| $A_S,A_K$ | `critS`, `critK` | Exact transitions written with real logarithms |

## Proof dependencies

| Paper | Formal statements | Role |
| --- | --- | --- |
| §2, Theorem 1 | [`physical_iff`](../Passage/Physical.lean#L100), [`physical_envelopes`](../Passage/Physical.lean#L127) | Bounds on actual transform-derived statistics for any positive level. Each bound is attained separately. |
| §2, (5)–(6) | [`Rates.normalized`](../Passage/Joint.lean#L20), [`physical_joint`](../Passage/Joint.lean#L33) | Existence of rates is equivalent to existence of a unique feasible parameter producing the two values. |
| §3, (9)–(10) | [`channel_eval`](../Passage/JumpLaw.lean#L45), [`channel_normalized`](../Passage/JumpLaw.lean#L55), [`Rates.paths_eq_trunc`](../Passage/JumpLaw.lean#L110) | Integrate the marked exponential kernel. Group four ordered pairs into three possible net increments. |
| §3, Lemma 2 | [`trunc_error`](../Passage/PassageLimit.lean#L33), [`passage_limit`](../Passage/PassageLimit.lean#L74) | Inductive geometric error bound for every pair budget and remaining distance, then convergence. |
| §3, (12) | [`renewal_iff`](../Passage/Renewal.lean#L44), [`renewal_unique`](../Passage/Renewal.lean#L60), [`renewal_branch`](../Passage/Renewal.lean#L127) | Identify the admissible solution of the renewal quadratic on the nonnegative half-line. |
| §4, (13) | [`Rates.paths_tendsto`](../Passage/JumpLaw.lean#L139), [`Rates.total_mass`](../Passage/JumpLaw.lean#L154), [`Rates.paths_near_zero`](../Passage/Transform.lean#L77) | Convergence for nonnegative Laplace arguments and on an open neighborhood of zero, with unit total mass at zero. |
| §4, (14)–(16) | [`regular`](../Passage/Branch.lean#L34), [`jet_solution`](../Passage/Jets.lean#L45), [`Rates.logPassage_germ`](../Passage/Transform.lean#L113), [`Rates.cumulant_scale`](../Passage/Transform.lean#L135) | Local fourth-order differentiability, implicit derivatives and the time scaling of the actual limit. |
| §4, signed ratios | [`Rates.first_four`](../Passage/Physical.lean#L43), [`positive_third`](../Passage/Theorem.lean#L34), [`Rates.metrics`](../Passage/Physical.lean#L57), [`Rates.threshold_independent`](../Passage/Physical.lean#L91) | Derive all four cumulants, establish the sign and cancel the target dependence. |
| §5, (17)–(18) | [`param_eq_lower_iff`](../Passage/Rates.lean#L62), [`pair_at_sum`](../Passage/Rates.lean#L81), [`feasible`](../Passage/Rates.lean#L95), [`joint_iff`](../Passage/Envelope.lean#L71) | Construct finite rates at every feasible parameter and characterize equality at uniformity. |
| §5, (19)–(20) | [`optimal`](../Passage/Bounds.lean#L91), [`sharp`](../Passage/Envelope.lean#L99), [`same_image`](../Passage/Theorem.lean#L46) | Strict polynomial comparisons, simultaneous optimality and passage from fixed products to fixed affinity. |
| §5, Corollary 3 | [`switches`](../Passage/Bounds.lean#L104), [`affinity_thresholds`](../Passage/Threshold.lean#L31), [`transitions`](../Passage/Theorem.lean#L27) | Convert the two optimizer tests to log-affinity thresholds. |
| §6, Proposition 4 | [`frontier`](../Passage/Tradeoff.lean#L48) | Characterize efficient parameters using coordinatewise dominance. |
| §6, Theorem 5 | [`reflected_order`](../Passage/Identification.lean#L19), [`joint_injective`](../Passage/Identification.lean#L52), [`Rates.variance_identified`](../Passage/Recovery.lean#L39), [`Rates.transform_identified`](../Passage/Recovery.lean#L62) | Prove injectivity and equality of rescaled transforms for all nonnegative arguments and all targets. |
| §7, Proposition 6 | [`lower_envelopes`](../Passage/Tradeoff.lean#L101), [`endpoint_differences`](../Passage/Endpoints.lean#L22), [`lower_attainment`](../Passage/Endpoints.lean#L50), [`cross_unique`](../Passage/Endpoints.lean#L86) | Greatest lower bounds, exact finite-rate equality tests and uniqueness of the quartic crossing. |
| §8, Table 1 | [`skew_witness`](../Passage/Examples.lean#L43), [`kurt_witness`](../Passage/Examples.lean#L68) | Prove the exact gains and strict improvements on the signed physical statistics for all positive integer levels. |

## Where the paper uses probability

The definition `Rates.paths` sums integrated weights of paths reaching the target within a budget of jump pairs. The probability argument identifying those weights with the law of the continuous-time Markov chain is given in §§2–4. The project does not construct a measure on infinite trajectories, prove a stochastic process nonexplosive or formalize the general equivalence between moments and log-transform derivatives.

In §6 the formal conclusion is equality of Laplace values. Uniqueness of the associated probability distribution is used in the paper. The biased-walk interpretation of the endpoints, asymptotic limits, sensitivity expansions in §8, the large-threshold extension in §9 and the literature search are outside the formal development.

The Lean power `(-1 : ℝ) ^ (n + 1)` accounts for the negative log convention. Theorems about a positive integer target carry an explicit hypothesis `0 < k`. In particular, the zero target is never used as a data point in the optimization.
