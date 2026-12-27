module

public import Mathlib

@[expose] public section

/-!
# Rainbow matchings in uniform hypergraphs: a linear deficit

Bowtell, Freschi, Kronenberg and Yan conjectured that, for every fixed `r ≥ 2`, the four extremal functions `g(r, n)`,
`g'(r, n)`, `h(r, n)` and `h'(r, n)` defined below are asymptotic to `n`. The theorems show that this is false for every
`r ≥ 3` and each of the four functions.
-/

namespace RainbowMatching

open Finset

/-- `M` is a matching of `r`-vertex edges: every edge has `r` vertices, and different edges are disjoint. -/
def IsMatching {V : Type} (r : ℕ) (M : Finset (Finset V)) : Prop :=
  (∀ e ∈ M, #e = r) ∧ (M : Set (Finset V)).PairwiseDisjoint id

/-- Every edge of `M` has exactly one vertex in each of the `r` parts given by `part`. -/
def IsPartite {V : Type} {r : ℕ} (part : V → Fin r) (M : Finset (Finset V)) : Prop :=
  ∀ e ∈ M, ∀ i, ∃! v, v ∈ e ∧ part v = i

/-- The matchings `M 0, …, M (n - 1)` have a rainbow matching with `s` edges: there are `s` pairwise disjoint edges and
an injective assignment `φ` of colours such that every edge `e` belongs to `M (φ e)`. The matchings `M i` may share
edges, and may be equal. -/
def HasRainbowMatching {V : Type} {n : ℕ} (M : Fin n → Finset (Finset V)) (s : ℕ) : Prop :=
  ∃ R : Finset (Finset V), #R = s ∧ (R : Set (Finset V)).PairwiseDisjoint id ∧
    ∃ φ : R → Fin n, Function.Injective φ ∧ ∀ e : R, (e : Finset V) ∈ M (φ e)

/-- Every family of `n` matchings with `m` edges each, in an `r`-uniform hypergraph, has a rainbow matching with `s`
edges. -/
def Guaranteed (r n m s : ℕ) : Prop :=
  ∀ (V : Type) (M : Fin n → Finset (Finset V)), (∀ i, IsMatching r (M i) ∧ #(M i) = m) → HasRainbowMatching M s

/-- Every family of `n` matchings with `m` edges each, in an `r`-partite `r`-uniform hypergraph, has a rainbow matching
with `s` edges. -/
def GuaranteedPartite (r n m s : ℕ) : Prop :=
  ∀ (V : Type) (part : V → Fin r) (M : Fin n → Finset (Finset V)),
    (∀ i, IsMatching r (M i) ∧ IsPartite part (M i) ∧ #(M i) = m) → HasRainbowMatching M s

/-- `g(r, n)`: the largest size of a rainbow matching that is guaranteed for `n` matchings with `n` edges each in an
`r`-partite `r`-uniform hypergraph. -/
noncomputable def g (r n : ℕ) : ℕ := sSup {s | GuaranteedPartite r n n s}

/-- `g'(r, n)`: the same for all `r`-uniform hypergraphs. -/
noncomputable def g' (r n : ℕ) : ℕ := sSup {s | Guaranteed r n n s}

/-- `h(r, n)`: the smallest `m` such that `n` matchings with `m` edges each in an `r`-partite `r`-uniform hypergraph
always have a rainbow matching with `n` edges. -/
noncomputable def h (r n : ℕ) : ℕ := sInf {m | GuaranteedPartite r n m n}

/-- `h'(r, n)`: the same for all `r`-uniform hypergraphs. -/
noncomputable def h' (r n : ℕ) : ℕ := sInf {m | Guaranteed r n m n}

/-! ### The theorems -/

open Filter Topology

/-- **The construction.** For every `k ≥ 1` there are `50k` perfect matchings in a `3`-partite `3`-uniform hypergraph
with `50k` vertices in each part that have no rainbow matching with `46k` edges. -/
theorem exists_family {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : Fin (50 * k) → Finset (Finset (Fin 3 × Fin (50 * k))),
      (∀ i, IsMatching 3 (M i) ∧ IsPartite Prod.fst (M i) ∧ #(M i) = 50 * k) ∧ ¬ HasRainbowMatching M (46 * k) := by
  sorry

/-- `g(r, n)` is the largest guaranteed size. -/
theorem g_isGreatest {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : IsGreatest {s | GuaranteedPartite r n n s} (g r n) := by
  sorry

/-- `g'(r, n)` is the largest guaranteed size. -/
theorem g'_isGreatest {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : IsGreatest {s | Guaranteed r n n s} (g' r n) := by
  sorry

/-- `h(r, n)` is the smallest sufficient number of edges. -/
theorem h_isLeast {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : IsLeast {m | GuaranteedPartite r n m n} (h r n) := by
  sorry

/-- `h'(r, n)` is the smallest sufficient number of edges. -/
theorem h'_isLeast {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : IsLeast {m | Guaranteed r n m n} (h' r n) := by
  sorry

/-- **Upper bounds.** For `r ≥ 3` and `n ≥ 1`, `g'(r, n) ≤ g(r, n) ≤ 46⌈n/50⌉ - 1`. -/
theorem g_upper_bound {r n : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n) :
    g' r n ≤ g r n ∧ g r n ≤ 46 * ⌈(n : ℚ) / 50⌉₊ - 1 := by
  sorry

/-- **Lower bounds.** For `r ≥ 3` and `n ≥ 1`, `h'(r, n) ≥ h(r, n) ≥ 50⌊n/46⌋ + 1`. -/
theorem h_lower_bound {r n : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n) :
    50 * (n / 46) + 1 ≤ h r n ∧ h r n ≤ h' r n := by
  sorry

/-- `limsup g'(r, n)/n ≤ limsup g(r, n)/n ≤ 23/25` for `r ≥ 3`. -/
theorem limsup_g_le {r : ℕ} (hr : 3 ≤ r) :
    limsup (fun n : ℕ => (g' r n : ℝ) / n) atTop ≤ limsup (fun n : ℕ => (g r n : ℝ) / n) atTop ∧
      limsup (fun n : ℕ => (g r n : ℝ) / n) atTop ≤ 23 / 25 := by
  sorry

/-- `liminf h'(r, n)/n ≥ liminf h(r, n)/n ≥ 25/23` for `r ≥ 3`. -/
theorem le_liminf_h {r : ℕ} (hr : 3 ≤ r) :
    25 / 23 ≤ liminf (fun n : ℕ => (h r n : ℝ) / n) atTop ∧
      liminf (fun n : ℕ => (h r n : ℝ) / n) atTop ≤ liminf (fun n : ℕ => (h' r n : ℝ) / n) atTop := by
  sorry

/-- **The conjecture fails for every `r ≥ 3`, for each of the four functions.** -/
theorem conjecture_false {r : ℕ} (hr : 3 ≤ r) :
    ¬ Tendsto (fun n : ℕ => (g r n : ℝ) / n) atTop (𝓝 1) ∧
    ¬ Tendsto (fun n : ℕ => (g' r n : ℝ) / n) atTop (𝓝 1) ∧
    ¬ Tendsto (fun n : ℕ => (h r n : ℝ) / n) atTop (𝓝 1) ∧
    ¬ Tendsto (fun n : ℕ => (h' r n : ℝ) / n) atTop (𝓝 1) := by
  sorry

end RainbowMatching
