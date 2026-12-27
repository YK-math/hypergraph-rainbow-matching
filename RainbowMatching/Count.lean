module

public import Mathlib

@[expose] public section

/-! Counting permutations that send one set away from another, and a union bound for three permutations. -/
namespace RainbowMatching

open Finset

section count
variable {α : Type} [Fintype α] [DecidableEq α]

lemma exists_perm_image {C D : Finset α} (h : #C = #D) : ∃ π : Equiv.Perm α, C.image π = D := by
  let e : {x // x ∈ C} ≃ {x // x ∈ D} := Finset.equivOfCardEq h
  refine ⟨e.extendSubtype, ?_⟩
  apply eq_of_subset_of_card_le
  · intro y hy
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hy
    exact e.extendSubtype_mem x hx
  · rw [card_image_of_injective _ (Equiv.injective _), h]

lemma card_image_le (A : Finset α) {C D : Finset α} (h : #C = #D) :
    #{τ : Equiv.Perm α | A.image τ = C} ≤ #{τ : Equiv.Perm α | A.image τ = D} := by
  obtain ⟨π, hπ⟩ := exists_perm_image h
  refine card_le_card_of_injOn (fun τ => π * τ) ?_ (fun a _ b _ hab => mul_left_cancel hab)
  intro τ hτ
  simp only [coe_filter, mem_univ, true_and, Set.mem_setOf_eq] at hτ ⊢
  rw [← hπ, ← hτ, image_image]
  rfl

/-- The permutations that send `A` away from `B`. -/
def avoid (A B : Finset α) : Finset (Equiv.Perm α) := {τ | Disjoint (A.image τ) B}

lemma card_avoid_aux (A B : Finset α) :
    #(avoid A B) = (Fintype.card α - #B).choose #A * #{τ : Equiv.Perm α | A.image τ = A} := by
  have hm : ∀ τ ∈ avoid A B, A.image τ ∈ powersetCard #A Bᶜ := by
    intro τ hτ
    rw [mem_powersetCard]
    refine ⟨?_, card_image_of_injective _ τ.injective⟩
    exact subset_compl_iff_disjoint_right.2 (by simpa [avoid] using hτ)
  rw [card_eq_sum_card_fiberwise hm, sum_congr rfl (g := fun _ => #{τ : Equiv.Perm α | A.image τ = A})]
  · rw [sum_const, card_powersetCard, card_compl, smul_eq_mul]
  · intro C hC
    rw [mem_powersetCard] at hC
    have : (avoid A B).filter (fun τ : Equiv.Perm α => A.image τ = C) =
        (univ.filter fun τ : Equiv.Perm α => A.image τ = C) := by
      ext τ
      simp only [avoid, mem_filter, mem_univ, true_and, and_iff_right_iff_imp]
      rintro rfl
      exact subset_compl_iff_disjoint_right.1 hC.1
    rw [this]
    exact le_antisymm (card_image_le A hC.2) (card_image_le A hC.2.symm)

lemma card_avoid (A B : Finset α) :
    #(avoid A B) * (Fintype.card α).choose #A = (Fintype.card α - #B).choose #A * (Fintype.card α).factorial := by
  have h1 := card_avoid_aux A B
  have h2 := card_avoid_aux A (∅ : Finset α)
  have h3 : avoid A (∅ : Finset α) = univ := by simp [avoid]
  rw [h3, card_univ, Fintype.card_perm, card_empty, Nat.sub_zero] at h2
  rw [h1, h2]
  ring

/-- If the expected number of bad pairs is less than `1`, three permutations without a bad pair exist. -/
lemma exists_three {ι : Type} (P : Finset ι) (A B : ι → Finset α)
    (hP : ∑ p ∈ P, #(avoid (A p) (B p)) ^ 3 < (Fintype.card α).factorial ^ 3) :
    ∃ σ : Fin 3 → Equiv.Perm α, ∀ p ∈ P, ∃ j, ∃ i ∈ A p, σ j i ∈ B p := by
  by_contra! hc
  have hsub : (univ : Finset (Fin 3 → Equiv.Perm α)) ⊆
      P.biUnion fun p => Fintype.piFinset fun _ => avoid (A p) (B p) := by
    intro σ _
    obtain ⟨p, hp, hq⟩ := hc σ
    rw [mem_biUnion]
    refine ⟨p, hp, ?_⟩
    rw [Fintype.mem_piFinset]
    intro j
    simp only [avoid, mem_filter, mem_univ, true_and]
    rw [disjoint_left]
    intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hx
    exact hq j i hi
  have h1 := (card_le_card hsub).trans card_biUnion_le
  simp only [Fintype.card_piFinset, prod_const, card_univ, Fintype.card_fin, Fintype.card_pi, Fintype.card_perm] at h1
  omega

end count

end RainbowMatching
