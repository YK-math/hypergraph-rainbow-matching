module

public import Mathlib
public import RainbowMatching.Count
public import RainbowMatching.Estimate
public import RainbowMatching.Star

@[expose] public section

/-! Families of `50k` matchings with `50k` edges and no rainbow matching with `46k` edges. -/
namespace RainbowMatching

open Finset

/-- Three permutations of `50k` points without two sets of total size `46k`, each of size at most `25k`, that are not
joined by any of the permutations. -/
theorem exists_perms {k : ℕ} (hk : 0 < k) :
    ∃ σ : Fin 3 → Equiv.Perm (Fin (50 * k)), ∀ A B : Finset (Fin (50 * k)), #A ≤ 25 * k → #B ≤ 25 * k →
      #A + #B = 46 * k → ∃ j, ∃ i ∈ A, σ j i ∈ B := by
  classical
  let P : Finset (Σ _ : ℕ, Finset (Fin (50 * k)) × Finset (Fin (50 * k))) :=
    (Icc (21 * k) (25 * k)).sigma fun a => powersetCard a univ ×ˢ powersetCard (46 * k - a) univ
  have hsum : ∑ p ∈ P, #(avoid p.2.1 p.2.2) ^ 3 < (Fintype.card (Fin (50 * k))).factorial ^ 3 := by
    have hF : (0 : ℝ) < ((50 * k).factorial : ℝ) ^ 3 := by positivity
    have key : ((∑ p ∈ P, #(avoid p.2.1 p.2.2) ^ 3 : ℕ) : ℝ) < ((50 * k).factorial : ℝ) ^ 3 := by
      push_cast
      rw [sum_sigma]
      have hin : ∀ a ∈ Icc (21 * k) (25 * k),
          ∑ x ∈ powersetCard a (univ : Finset (Fin (50 * k))) ×ˢ
            powersetCard (46 * k - a) (univ : Finset (Fin (50 * k))), (#(avoid x.1 x.2) : ℝ) ^ 3 =
          (((50 * k).choose a : ℝ) * (50 * k).choose (46 * k - a) *
            ((50 * k - (46 * k - a)).choose a / (50 * k).choose a : ℝ) ^ 3) * ((50 * k).factorial : ℝ) ^ 3 := by
        intro a ha
        rw [mem_Icc] at ha
        have hC : (0 : ℝ) < (50 * k).choose a := by exact_mod_cast Nat.choose_pos (by omega)
        rw [sum_congr rfl (g := fun _ =>
          ((50 * k - (46 * k - a)).choose a / (50 * k).choose a : ℝ) ^ 3 * ((50 * k).factorial : ℝ) ^ 3)]
        · rw [sum_const, card_product, card_powersetCard, card_powersetCard, card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast
          ring
        · intro x hx
          rw [mem_product, mem_powersetCard, mem_powersetCard] at hx
          have h := card_avoid x.1 x.2
          rw [Fintype.card_fin, hx.1.2, hx.2.2] at h
          have h' : (#(avoid x.1 x.2) : ℝ) * (50 * k).choose a =
            (50 * k - (46 * k - a)).choose a * (50 * k).factorial := by exact_mod_cast h
          rw [← mul_pow]
          congr 1
          rw [div_mul_eq_mul_div, eq_div_iff hC.ne', h']
      rw [sum_congr rfl hin, ← sum_mul]
      have := mul_lt_mul_of_pos_right (sum_lt_one hk) hF
      rwa [one_mul] at this
    rw [Fintype.card_fin]
    exact_mod_cast key
  obtain ⟨σ, hσ⟩ := exists_three P (fun p => p.2.1) (fun p => p.2.2) hsum
  refine ⟨σ, fun A B hA hB hAB => hσ ⟨#A, A, B⟩ ?_⟩
  simp only [P, mem_sigma, mem_Icc, mem_product, mem_powersetCard, subset_univ, true_and]
  omega

/-- Three parts of `50k` vertices: the vertex of a left star is its left endpoint, that of a right star is its left
neighbour in the matching. -/
theorem block_three {k : ℕ} (hk : 0 < k) :
    ∃ M : Fin (50 * k) → Finset (Finset (Fin 3 × Fin (50 * k))),
      (∀ i, IsMatching 3 (M i) ∧ IsPartite Prod.fst (M i) ∧ #(M i) = 50 * k) ∧ ¬ HasRainbowMatching M (46 * k) := by
  obtain ⟨σ, hσ⟩ := exists_perms hk
  let c : Fin 3 → Fin (50 * k) ⊕ Fin (50 * k) → Fin (50 * k) := fun j => Sum.elim id (σ j).symm
  have hl : ∀ j, Function.Injective fun i => c j (Sum.inl i) := fun j => Function.injective_id
  have hr : ∀ j, Function.Injective fun i => c j (Sum.inr i) := fun j => (σ j).symm.injective
  refine ⟨twoSided c (25 * k) (50 * k), fun i => ?_, no_rainbow (by norm_num) hl hr (q := 25 * k) (by omega) ?_⟩
  · unfold twoSided
    split_ifs
    · exact ⟨side_isMatching hl, side_isPartite _ _, card_side (by norm_num) hl⟩
    · exact ⟨side_isMatching hr, side_isPartite _ _, card_side (by norm_num) hr⟩
  · intro A B hA hB hAB
    obtain ⟨j, i, hi, hv⟩ := hσ A B hA hB hAB
    exact ⟨i, hi, σ j i, hv, j, ((σ j).symm_apply_apply i).symm⟩

/-- The same for every uniformity `r ≥ 3`: in the other parts every star has its own vertex. -/
theorem block {r k : ℕ} (hr3 : 3 ≤ r) (hk : 0 < k) :
    ∃ (V : Type) (part : V → Fin r) (M : Fin (50 * k) → Finset (Finset V)),
      (∀ i, IsMatching r (M i) ∧ IsPartite part (M i) ∧ #(M i) = 50 * k) ∧ ¬ HasRainbowMatching M (46 * k) := by
  obtain ⟨σ, hσ⟩ := exists_perms hk
  let c : Fin r → Fin (50 * k) ⊕ Fin (50 * k) → Fin (50 * k) ⊕ Fin (50 * k) := fun j =>
    if h : j.val < 3 then Sum.elim Sum.inl fun v => Sum.inl ((σ ⟨j.val, h⟩).symm v) else id
  have hl : ∀ j, Function.Injective fun i => c j (Sum.inl i) := by
    intro j a b hab
    by_cases h : j.val < 3 <;> simpa [c, h] using hab
  have hr : ∀ j, Function.Injective fun i => c j (Sum.inr i) := by
    intro j a b hab
    by_cases h : j.val < 3 <;> simpa [c, h] using hab
  refine ⟨Fin r × (Fin (50 * k) ⊕ Fin (50 * k)), Prod.fst, twoSided c (25 * k) (50 * k), fun i => ?_,
    no_rainbow (by omega) hl hr (q := 25 * k) (by omega) ?_⟩
  · unfold twoSided
    split_ifs
    · exact ⟨side_isMatching hl, side_isPartite _ _, card_side (by omega) hl⟩
    · exact ⟨side_isMatching hr, side_isPartite _ _, card_side (by omega) hr⟩
  · intro A B hA hB hAB
    obtain ⟨j, i, hi, hv⟩ := hσ A B hA hB hAB
    refine ⟨i, hi, σ j i, hv, ⟨j.val, by omega⟩, ?_⟩
    simp [c]

end RainbowMatching
