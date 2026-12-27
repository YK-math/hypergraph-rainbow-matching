module

public import Mathlib

@[expose] public section

/-! Definitions: families of matchings in uniform hypergraphs, rainbow matchings, and the four extremal functions. -/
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

end RainbowMatching
