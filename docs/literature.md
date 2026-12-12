# Literature and scope of the comparison

**Search date** 12 December 2026. The search concerned a specific result on two-state rings. No matching public derivation of both upper envelopes or either of the two strict numerical comparisons was located in the material screened. This does not establish historical priority. Ongoing, unpublished, differently indexed and independently discovered work can be missed.

## Source and conventions

Taylor Wampler and Andre C. Barato, [*Skewness and kurtosis in stochastic thermodynamics*](https://arxiv.org/abs/2110.14540v1), [journal record](https://doi.org/10.1088/1751-8121/ac3b0c). The [v1 PDF](https://arxiv.org/pdf/2110.14540v1) is the precise source used here.

| Location in v1 | What was compared |
| --- | --- |
| [Page 3, Eqs. (6)–(7)](https://arxiv.org/pdf/2110.14540v1#page=3) | Scaling of the third and fourth cumulants with the entropy threshold |
| [Page 6, §4.1](https://arxiv.org/pdf/2110.14540v1#page=6) | The two distinguishable links in the tilted two-state generator and its counted edge |
| [Pages 7–8, §4.2](https://arxiv.org/pdf/2110.14540v1#page=7) | Uniform rates and the numerical upper branch for skewness |
| [Page 9, Table 1](https://arxiv.org/pdf/2110.14540v1#page=9) | Two-state entries 2.84 and 3.27 |
| [Pages 9–10, §4.3](https://arxiv.org/pdf/2110.14540v1#page=10) | The analogous excess-kurtosis problem and the large-affinity limit |

We set $A=\log(uv/(wz))$. This is consistent with zero affinity at equilibrium, uniform forward-to-backward ratio $\exp(A/\Omega)$ and Eqs. (18), (19) and (22). The displayed Eq. (16) in v1 gives the bare product ratio. The lower bounds in our §7 use the direction indicated by the discussion of minima in the source, with each statistic greater than or equal to the proposed lower envelope.

The journal table was inaccessible during the search and has not been independently checked. Searching the title together with *erratum*, *correction* and *corrigendum* did not identify a separate correction. The [Crossref record](https://api.crossref.org/works/10.1088/1751-8121/ac3b0c) alone cannot exclude revisions. The comparison here is restricted to v1.

## Search criterion

A matching upper-bound result would optimize the first-passage skewness or excess kurtosis over **all four positive finite rates** at fixed positive cycle affinity, or contain an equivalent two-state specialization. Threshold scaling, the use of a counted edge, reversibility, and the distinction between a stopped clock and a fixed-time measurement matter. The broader subject already has extensive prior work.

Representative searches included

- `"two-state" "first passage" skewness entropy "upper bound" kurtosis biased random walk`
- `"first passage" "skewness" "kurtosis" "Wampler" two state unicyclic exact upper bound`
- `"2.633915" "3.057141" affinity skewness first passage two state Barato`
- `unicyclic ring first passage time inverse problem skewness kurtosis two state cycle completion time identifiability`
- `"entropy" "first-passage skewness" "upper envelope" Markov ring`
- `site:github.com "Wampler" "entropy" skewness kurtosis stochastic thermodynamics first passage sharp bound`

The web searches also included arXiv, Hexagon, Zenodo and related research sites. Search-engine coverage of a domain is incomplete.

## Citation screening

The [29-record snapshot](citations.tsv) gives titles, IDs, search depth and selected links. Years are taken from OpenAlex metadata. The snapshot is intended to make the scope of the check inspectable. It is not an assertion that every full text was read.

| Index at the time of the search | Raw records | Matched items |
| --- | ---: | ---: |
| [OpenAlex](https://api.openalex.org/works?filter=cites:W3211139041&per_page=100) | 29 | 29 |
| [Semantic Scholar](https://api.semanticscholar.org/graph/v1/paper/DOI:10.1088/1751-8121/ac3b0c?fields=title,year,citationCount,citations.title,citations.year,citations.externalIds) | 19 | 19 |
| [OpenCitations](https://api.opencitations.net/index/v2/citations/doi:10.1088/1751-8121/ac3b0c) | 17 | 13 |

Identifiers were matched across the three sources. The union contained 29 entries, including four referee reports. Seven were screened by title, 18 by title and abstract snippets, and four by PDF keyword searches plus inspection of relevant passages. The indices are live and their results change over time.

## Close results with different objectives

- [Barato and Seifert (2015)](https://doi.org/10.1103/PhysRevLett.115.188103) study completion-time statistics in enzyme kinetics. [Wierenga, ten Wolde and Becker (2018)](https://doi.org/10.1103/PhysRevE.97.042404) discuss stochastic periods and fluctuations in reversible clocks.
- [Gingrich and Horowitz (2017)](https://arxiv.org/abs/1706.09027) relate large-threshold current first passages to fixed-time fluctuations. [Neri (v3)](https://arxiv.org/abs/2504.03441v3) develops a martingale method. The [two-boundary current problem](https://arxiv.org/abs/2507.03752) also concerns first-passage statistics.
- [Ptaszyński (2022)](https://arxiv.org/abs/2204.08421) and [random walks on modular chains](https://arxiv.org/abs/2305.09759) study steady currents or displacement measured over an observation interval.
- [Petkov, Hexagon 2611.00566v1](https://hexagonmath.org/2611.00566v1) addresses a **three-state lower bound** for entropy first-passage skewness. It also treats the initial phase. The [Papex problem record](https://papex.org/problems/wampler-barato-skewness-conjecture) concerns the lower-bound question.

The [paper](../paper/main.pdf) distinguishes the exact whole-cycle theorem from its large-threshold extension. It does not settle the higher-state upper envelopes.
