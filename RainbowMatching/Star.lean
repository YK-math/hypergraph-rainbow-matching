module

public import Mathlib
public import RainbowMatching.Defs

@[expose] public section

/-! Edges read off from the vertices of a bipartite graph: two perfect matchings and their rainbow matchings. -/
namespace RainbowMatching

open Finset

section star
variable {r N : ℕ} {W : Type} [DecidableEq W]

/-- The edge of the vertex `v`: its vertex in the `j`-th part is `c j v`. -/
def star (c : Fin r → Fin N ⊕ Fin N → W) (v : Fin N ⊕ Fin N) : Finset (Fin r × W) :=
  univ.image fun j => (j, c j v)

lemma mem_star {c : Fin r → Fin N ⊕ Fin N → W} {v : Fin N ⊕ Fin N} {p : Fin r × W} :
    p ∈ star c v ↔ p.2 = c p.1 v := by
  obtain ⟨j, w⟩ := p
  simp only [star, mem_image, mem_univ, true_and, Prod.mk.injEq]
  constructor
  · rintro ⟨i, rfl, h⟩; exact h.symm
  · intro h; exact ⟨j, rfl, h.symm⟩

lemma disjoint_star {c : Fin r → Fin N ⊕ Fin N → W} {u v : Fin N ⊕ Fin N} :
    Disjoint (star c u) (star c v) ↔ ∀ j, c j u ≠ c j v := by
  rw [disjoint_left]
  constructor
  · intro h j hj
    exact h (a := (j, c j u)) (mem_star.2 rfl) (mem_star.2 hj)
  · intro h p hp hq
    exact h p.1 ((mem_star.1 hp).symm.trans (mem_star.1 hq))

lemma card_star (c : Fin r → Fin N ⊕ Fin N → W) (v : Fin N ⊕ Fin N) : #(star c v) = r := by
  rw [star, card_image_of_injective _ (fun a b h => (Prod.ext_iff.1 h).1), card_univ, Fintype.card_fin]

/-- The edges of all vertices on one side; `f` is `Sum.inl` or `Sum.inr`. -/
def side (c : Fin r → Fin N ⊕ Fin N → W) (f : Fin N → Fin N ⊕ Fin N) : Finset (Finset (Fin r × W)) :=
  univ.image fun i => star c (f i)

variable {c : Fin r → Fin N ⊕ Fin N → W} {f : Fin N → Fin N ⊕ Fin N}

lemma star_injective (hr : 0 < r) (hf : ∀ j, Function.Injective fun i => c j (f i)) :
    Function.Injective fun i => star c (f i) := by
  intro a b hab
  have h1 : ((⟨0, hr⟩ : Fin r), c ⟨0, hr⟩ (f a)) ∈ star c (f a) := mem_star.2 rfl
  have h2 : star c (f a) = star c (f b) := hab
  rw [h2, mem_star] at h1
  exact hf _ h1

lemma side_isMatching (hf : ∀ j, Function.Injective fun i => c j (f i)) : IsMatching r (side c f) := by
  constructor
  · intro e he
    obtain ⟨i, -, rfl⟩ := mem_image.1 he
    exact card_star _ _
  · intro e he e' he' hne
    obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 he)
    obtain ⟨i', -, rfl⟩ := mem_image.1 (mem_coe.1 he')
    refine disjoint_star.2 fun j hj => hne ?_
    rw [hf j hj]

lemma side_isPartite (c : Fin r → Fin N ⊕ Fin N → W) (f : Fin N → Fin N ⊕ Fin N) :
    IsPartite Prod.fst (side c f) := by
  intro e he j
  obtain ⟨i, -, rfl⟩ := mem_image.1 he
  refine ⟨(j, c j (f i)), ⟨mem_star.2 rfl, rfl⟩, ?_⟩
  rintro ⟨j', w⟩ ⟨h1, h2⟩
  dsimp only at h2
  subst h2
  exact Prod.ext rfl (mem_star.1 h1)

lemma card_side (hr : 0 < r) (hf : ∀ j, Function.Injective fun i => c j (f i)) : #(side c f) = N := by
  rw [side, card_image_of_injective _ (star_injective hr hf), card_univ, Fintype.card_fin]

/-- The family in which the first `p` colours are the left side and the other colours are the right side. -/
def twoSided (c : Fin r → Fin N ⊕ Fin N → W) (p m : ℕ) : Fin m → Finset (Finset (Fin r × W)) :=
  fun i => if i.val < p then side c Sum.inl else side c Sum.inr

/-- If every set of `s` vertices with at most `p` on the left and at most `q` on the right contains two vertices whose
edges meet, the two-sided family has no rainbow matching with `s` edges. -/
theorem no_rainbow (hr : 0 < r) (hl : ∀ j, Function.Injective fun i => c j (Sum.inl i))
    (hr' : ∀ j, Function.Injective fun i => c j (Sum.inr i)) {p q m s : ℕ} (hm : m ≤ p + q)
    (hind : ∀ A B : Finset (Fin N), #A ≤ p → #B ≤ q → #A + #B = s →
      ∃ i ∈ A, ∃ v ∈ B, ∃ j, c j (Sum.inl i) = c j (Sum.inr v)) :
    ¬ HasRainbowMatching (twoSided c p m) s := by
  classical
  rintro ⟨R, hRs, hRd, φ, hφ, hmem⟩
  have hex : ∀ e : R, ∃ i : Fin N, ((φ e).val < p → star c (Sum.inl i) = e.1) ∧
      (¬ (φ e).val < p → star c (Sum.inr i) = e.1) := by
    intro e
    have := hmem e
    unfold twoSided at this
    by_cases h : (φ e).val < p
    · rw [if_pos h] at this
      obtain ⟨i, -, hi⟩ := mem_image.1 this
      exact ⟨i, fun _ => hi, fun h' => absurd h h'⟩
    · rw [if_neg h] at this
      obtain ⟨i, -, hi⟩ := mem_image.1 this
      exact ⟨i, fun h' => absurd h' h, fun _ => hi⟩
  choose a ha hb using hex
  set R1 : Finset R := univ.filter fun e => (φ e).val < p with hR1
  set R2 : Finset R := univ.filter fun e => ¬ (φ e).val < p with hR2
  have i1 : Set.InjOn a R1 := by
    intro x hx y hy hxy
    have hx' := ha x (by simpa [hR1] using hx)
    have hy' := ha y (by simpa [hR1] using hy)
    exact Subtype.ext (hx'.symm.trans ((by rw [hxy]) : _ = star c (Sum.inl (a y))) |>.trans hy')
  have i2 : Set.InjOn a R2 := by
    intro x hx y hy hxy
    have hx' := hb x (by simpa [hR2] using hx)
    have hy' := hb y (by simpa [hR2] using hy)
    exact Subtype.ext (hx'.symm.trans ((by rw [hxy]) : _ = star c (Sum.inr (a y))) |>.trans hy')
  have c1 : #R1 ≤ p := by
    have : #R1 ≤ #(range p) := by
      refine card_le_card_of_injOn (fun e => (φ e).val) ?_ ?_
      · intro e he
        simpa [hR1] using he
      · intro x _ y _ hxy
        exact hφ (Fin.ext hxy)
    simpa using this
  have c2 : #R2 ≤ q := by
    have : #R2 ≤ #(Ico p (p + q)) := by
      refine card_le_card_of_injOn (fun e => (φ e).val) ?_ ?_
      · intro e he
        have he' : ¬ (φ e).val < p := by simpa [hR2] using he
        have := (φ e).isLt
        simp only [coe_Ico, Set.mem_Ico]
        omega
      · intro x _ y _ hxy
        exact hφ (Fin.ext hxy)
    simpa using this
  have c3 : #R1 + #R2 = s := by
    rw [hR1, hR2, card_filter_add_card_filter_not, card_univ, Fintype.card_coe, hRs]
  obtain ⟨i, hi, v, hv, j, hj⟩ := hind (R1.image a) (R2.image a) (card_image_le.trans c1) (card_image_le.trans c2)
    (by rw [card_image_of_injOn i1, card_image_of_injOn i2, c3])
  obtain ⟨x, hx, rfl⟩ := mem_image.1 hi
  obtain ⟨y, hy, rfl⟩ := mem_image.1 hv
  have hx1 : (φ x).val < p := by simpa [hR1] using hx
  have hy1 : ¬ (φ y).val < p := by simpa [hR2] using hy
  have hne : x.1 ≠ y.1 := by
    intro h
    rw [Subtype.ext h] at hx1
    exact hy1 hx1
  have hd : Disjoint x.1 y.1 := hRd x.2 y.2 hne
  rw [← ha x hx1, ← hb y hy1, disjoint_star] at hd
  exact hd j hj

end star

end RainbowMatching
