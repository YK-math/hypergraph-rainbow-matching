# Rainbow matchings in uniform hypergraphs: a linear deficit

A Lean 4 proof that `n` matchings with `n` edges each in an `r`-uniform hypergraph, `r ≥ 3`, need not have a rainbow
matching with `n - o(n)` edges. This refutes a conjecture of Bowtell, Freschi, Kronenberg and Yan for every `r ≥ 3`.

## Result

A *rainbow matching* of the matchings `M_1, …, M_n` is a set of pairwise disjoint edges `e` with different colours
`φ(e)` such that `e ∈ M_φ(e)`. The matchings may share edges and may be equal.

| Function | Meaning |
|---|---|
| `g(r, n)` | the largest size of a rainbow matching guaranteed for `n` matchings with `n` edges, `r`-partite `r`-uniform |
| `g'(r, n)` | the same for all `r`-uniform hypergraphs |
| `h(r, n)` | the smallest `m` such that `n` matchings with `m` edges always have a rainbow matching with `n` edges, `r`-partite `r`-uniform |
| `h'(r, n)` | the same for all `r`-uniform hypergraphs |

The conjecture says that for every fixed `r ≥ 2` each of the four functions, divided by `n`, tends to `1`. The theorems
below are in the namespace `RainbowMatching`, and hold for every `r ≥ 3`.

- `g_upper_bound`. For `n ≥ 1`, `g'(r, n) ≤ g(r, n) ≤ 46⌈n/50⌉ - 1`.
- `h_lower_bound`. For `n ≥ 1`, `h'(r, n) ≥ h(r, n) ≥ 50⌊n/46⌋ + 1`.
- `limsup_g_le`, `le_liminf_h`. The upper limits of `g'(r, n)/n` and `g(r, n)/n` are at most `23/25`; the lower limits of
  `h(r, n)/n` and `h'(r, n)/n` are at least `25/23`.
- `conjecture_false`. None of the four quotients tends to `1`.
- `exists_family`. For every `k ≥ 1` there are `50k` perfect matchings in a `3`-partite `3`-uniform hypergraph with `50k`
  vertices in each part that have no rainbow matching with `46k` edges. For `k = 1`: `50` perfect matchings, and every
  rainbow matching has at most `45` edges.
- `g_isGreatest`, `g'_isGreatest`, `h_isLeast`, `h'_isLeast`. The four functions are well defined: the supremum and the
  infimum in their definitions are attained.

## Relation to earlier work

- The definitions and the conjecture are in C. Bowtell, A. Freschi, G. Kronenberg, J. Yan,
  [A note on improved bounds for hypergraph rainbow matching problems](https://arxiv.org/abs/2501.03216)
  (Conjecture 3.1 of the arXiv version). They prove `g(r, n) ≤ n - Θ_r(n^(1 - 1/r))` for `r ≥ 3`, a deficit of lower order.
- For `r = 2` the statement is about graphs and is not treated here. See D. Munhá Correia, A. Pokrovskiy, B. Sudakov,
  [Short proofs of rainbow matching results](https://arxiv.org/abs/2108.07734).
- The ingredients are not new. Hypergraphs whose edges are the vertex stars of a cubic graph are used by A. Clow,
  P. Haxell, B. Mohar ([arXiv:2505.05339](https://arxiv.org/abs/2505.05339)). Counting independent sets of a random regular
  bipartite graph by their sizes on the two sides is used by E. Mossel, D. Weitz, N. Wormald
  ([arXiv:math/0701471](https://arxiv.org/abs/math/0701471)).
- A weaker constant already follows from a known bound: M. Axenovich, J.-S. Sereni, R. Snyder, L. Weber
  ([arXiv:2002.10930](https://arxiv.org/abs/2002.10930), Corollary 3.2) show that some bipartite graphs of maximum degree
  three have no balanced independent set with `0.4591n` vertices on each side. With the reduction below this gives a deficit
  of about `0.04n`. That argument is not formalized here.

A limited search in December 2026 found no earlier refutation of the conjecture and no earlier Lean formalization.
MathSciNet and zbMATH were not searched, and the journal version of the source was not compared with the preprint. This
does not establish priority.

## Statements in Lean

| Lean | Meaning |
|---|---|
| `IsMatching r M` | every edge in `M` has `r` vertices, and different edges are disjoint |
| `IsPartite part M` | every edge in `M` has exactly one vertex in each of the `r` parts |
| `HasRainbowMatching M s` | the family `M` of matchings has a rainbow matching with `s` edges |
| `Guaranteed r n m s`, `GuaranteedPartite r n m s` | `n` matchings with `m` edges always have a rainbow matching with `s` edges |

## Method

- **From a bipartite graph to a hypergraph.** Let `G` be the union of three perfect matchings `P_1, P_2, P_3` between two
  sets of `N` points. The `j`-th part of the hypergraph is `P_j`, and every point of `G` gives the edge formed by its three
  incident edges. The points on the left give one perfect matching, those on the right another. Edges of a left and a
  right point meet exactly if the points are adjacent in `G`. Give half of the colours to each side. A rainbow matching is
  then an independent set of `G` with at most `N/2` points on each side. (`Star.lean`)
- **A random graph.** Let `N = 50k` and choose three permutations at random. The expected number of independent sets with
  `46k` points, at most `25k` on each side, is less than `1`. This is a count of triples of permutations.
  (`Count.lean`, `Block.lean`)
- **Estimate.** The largest term is at the sizes `25k` and `21k`. It is bounded with Stirling's formula and
  `29^58 · 25^25 ≤ 50^50 · 21^21 · 4^12`. (`Estimate.lean`)
- **All `n` and all `r ≥ 3`.** Colours and edges are removed or colours repeated. For `r > 3` every edge gets a vertex of
  its own in each further part. A greedy argument shows that `h` and `h'` are finite. (`Basic.lean`, `Main.lean`)

## What is not formalized

- The case `r = 2`, and the last sections of the informal note on topological Hall conditions and on related problems.
  **These are not verified here.**
- Nothing is claimed about the existence of the limits or about the best constants.

## Files

- `Challenge.lean`: the definitions and the statements, for reading.
- `Solution.lean`: the same statements, proved from the development.
- `RainbowMatching/`: the development, using only Mathlib. `Main.lean` contains the theorems.
- `comparator.json`, `formalization.yaml`: verification settings and metadata.

The proofs use only the axioms `propext`, `Quot.sound`, and `Classical.choice`; `native_decide` is
not used.

## How this was produced

Author and maintainer: Yoshitsugu Kojima
([ORCID 0009-0001-7629-4055](https://orcid.org/0009-0001-7629-4055)).

The theorems and an informal proof were generated with the AI system Astra 6.3. Claude Opus 5.6
(Anthropic) simplified and completed the argument, wrote the Lean statements and proofs, and prepared this
repository. No human expert has reviewed the work, and it has not been peer reviewed.

## Licence

Apache-2.0. See `LICENSE`.
