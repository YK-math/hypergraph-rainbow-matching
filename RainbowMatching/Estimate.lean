module

public import Mathlib

@[expose] public section

/-! The numerical estimate for the expected number of bad pairs. -/
namespace RainbowMatching

open Finset

open Real Nat

lemma fac_upper {c k : ℕ} (hc : 0 < c) (hk : 0 < k) :
    ((c * k)! : ℝ) ≤ exp 1 * √c * √k * ((c : ℝ) ^ c) ^ k * (((k : ℝ) / exp 1) ^ k) ^ c := by
  have hck : 0 < c * k := Nat.mul_pos hc hk
  obtain ⟨m, hm⟩ : ∃ m, c * k = m + 1 := ⟨c * k - 1, by omega⟩
  have h1 : Stirling.stirlingSeq (c * k) ≤ exp 1 / √2 := by
    rw [hm, ← Stirling.stirlingSeq_one]
    exact Stirling.stirlingSeq'_antitone (Nat.zero_le m)
  have hpos : (0 : ℝ) < (c * k : ℕ) := by exact_mod_cast hck
  unfold Stirling.stirlingSeq at h1
  rw [div_le_iff₀ (by positivity)] at h1
  refine h1.trans (le_of_eq ?_)
  have e1 : √(2 * ((c * k : ℕ) : ℝ)) = √2 * (√c * √k) := by
    rw [Real.sqrt_mul (by norm_num)]
    push_cast
    rw [Real.sqrt_mul (by positivity)]
  have e2 : (((c * k : ℕ) : ℝ) / exp 1) ^ (c * k) = ((c : ℝ) ^ c) ^ k * (((k : ℝ) / exp 1) ^ k) ^ c := by
    push_cast
    rw [mul_div_assoc, mul_pow, pow_mul, ← pow_mul (_ / _), Nat.mul_comm k c]
  rw [e1, e2]
  have : √2 ≠ 0 := by positivity
  field_simp

lemma fac_lower (c k : ℕ) :
    √(2 * π) * √c * √k * ((c : ℝ) ^ c) ^ k * (((k : ℝ) / exp 1) ^ k) ^ c ≤ ((c * k)! : ℝ) := by
  refine le_trans (le_of_eq ?_) (Stirling.le_factorial_stirling (c * k))
  have e1 : √(2 * π * ((c * k : ℕ) : ℝ)) = √(2 * π) * (√c * √k) := by
    rw [Real.sqrt_mul (show (0 : ℝ) ≤ 2 * π by positivity), Nat.cast_mul, Real.sqrt_mul (Nat.cast_nonneg c)]
  have e2 : (((c * k : ℕ) : ℝ) / exp 1) ^ (c * k) = ((c : ℝ) ^ c) ^ k * (((k : ℝ) / exp 1) ^ k) ^ c := by
    push_cast
    rw [mul_div_assoc, mul_pow, pow_mul, ← pow_mul (_ / _), Nat.mul_comm k c]
  rw [e1, e2]
  ring

lemma final_estimate {k : ℕ} (hk : 0 < k) :
    (4 * k + 1 : ℝ) * (((29 * k)! : ℝ) ^ 2 * (25 * k)!) < (50 * k)! * (21 * k)! * ((4 * k)! : ℝ) ^ 3 := by
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have a29 := fac_upper (c := 29) (by norm_num) hk
  have a25 := fac_upper (c := 25) (by norm_num) hk
  have b50 := fac_lower 50 k
  have b21 := fac_lower 21 k
  have b4 := fac_lower 4 k
  push_cast at a29 a25 b50 b21 b4
  set w := √(k : ℝ) with hw
  set q := ((k : ℝ) / exp 1) ^ k with hq
  set s := √(2 * π) with hs
  have hw0 : 0 < w := by positivity
  have hw2 : w ^ 2 = k := Real.sq_sqrt (by positivity)
  have hq0 : 0 < q := by positivity
  have s25 : √(25 : ℝ) = 5 := by rw [show (25 : ℝ) = 5 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have s4 : √(4 : ℝ) = 2 := by rw [show (4 : ℝ) = 2 ^ 2 by norm_num]; exact Real.sqrt_sq (by norm_num)
  have s29 : √(29 : ℝ) ^ 2 = 29 := Real.sq_sqrt (by norm_num)
  have s50 : 7 ≤ √(50 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have s21 : 4.5 ≤ √(21 : ℝ) := Real.le_sqrt_of_sq_le (by norm_num)
  have hs5 : 5 / 2 ≤ s := Real.le_sqrt_of_sq_le (by nlinarith [Real.pi_gt_d2])
  have he : exp 1 < 2.72 := lt_trans Real.exp_one_lt_d9 (by norm_num)
  have he0 : 0 < exp 1 := Real.exp_pos 1
  rw [s25] at a25
  rw [s4] at b4
  set R1 : ℝ := (((29 : ℝ) ^ 29) ^ k) ^ 2 * ((25 : ℝ) ^ 25) ^ k with hR1
  set R2 : ℝ := ((50 : ℝ) ^ 50) ^ k * ((21 : ℝ) ^ 21) ^ k * (((4 : ℝ) ^ 4) ^ k) ^ 3 with hR2
  have hR10 : 0 < R1 := by positivity
  have hR : R1 ≤ R2 := by
    have e1 : R1 = (((29 : ℝ) ^ 29) ^ 2 * (25 : ℝ) ^ 25) ^ k := by
      rw [hR1, mul_pow, ← pow_mul ((29 : ℝ) ^ 29), ← pow_mul ((29 : ℝ) ^ 29), Nat.mul_comm k 2]
    have e2 : R2 = ((50 : ℝ) ^ 50 * (21 : ℝ) ^ 21 * ((4 : ℝ) ^ 4) ^ 3) ^ k := by
      rw [hR2, mul_pow, mul_pow, ← pow_mul ((4 : ℝ) ^ 4), ← pow_mul ((4 : ℝ) ^ 4), Nat.mul_comm k 3]
    rw [e1, e2]
    exact pow_le_pow_left₀ (by positivity) (by norm_num) k
  have U : ((29 * k)! : ℝ) ^ 2 * (25 * k)! ≤ 145 * exp 1 ^ 3 * w ^ 3 * R1 * q ^ 83 := by
    calc _ ≤ (exp 1 * √29 * w * ((29 : ℝ) ^ 29) ^ k * q ^ 29) ^ 2 * (exp 1 * 5 * w * ((25 : ℝ) ^ 25) ^ k * q ^ 25) := by
            gcongr
      _ = 5 * √29 ^ 2 * exp 1 ^ 3 * w ^ 3 * R1 * q ^ 83 := by rw [hR1]; ring
      _ = _ := by rw [s29]; ring
  have L : s ^ 5 * √50 * √21 * 8 * w ^ 5 * R2 * q ^ 83 ≤ (50 * k)! * (21 * k)! * ((4 * k)! : ℝ) ^ 3 := by
    calc _ = (s * √50 * w * ((50 : ℝ) ^ 50) ^ k * q ^ 50) * (s * √21 * w * ((21 : ℝ) ^ 21) ^ k * q ^ 21) *
            (s * 2 * w * ((4 : ℝ) ^ 4) ^ k * q ^ 4) ^ 3 := by rw [hR2]; ring
      _ ≤ _ := by gcongr
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left U (by positivity)) (lt_of_lt_of_le ?_ L)
  have c1 : 145 * exp 1 ^ 3 * 5 < 14600 := by
    have : exp 1 ^ 3 < 2.72 ^ 3 := by gcongr
    norm_num at this ⊢
    linarith
  have c2 : (14600 : ℝ) < s ^ 5 * √50 * √21 * 8 := by
    calc (14600 : ℝ) < (5 / 2) ^ 5 * 7 * 4.5 * 8 := by norm_num
      _ ≤ _ := by gcongr
  calc (4 * k + 1 : ℝ) * (145 * exp 1 ^ 3 * w ^ 3 * R1 * q ^ 83)
      ≤ (5 * w ^ 2) * (145 * exp 1 ^ 3 * w ^ 3 * R1 * q ^ 83) := by
        gcongr
        rw [hw2]; linarith
    _ = (145 * exp 1 ^ 3 * 5) * (w ^ 5 * R1 * q ^ 83) := by ring
    _ < (s ^ 5 * √50 * √21 * 8) * (w ^ 5 * R1 * q ^ 83) := by
        apply mul_lt_mul_of_pos_right (c1.trans c2)
        positivity
    _ ≤ (s ^ 5 * √50 * √21 * 8) * (w ^ 5 * R2 * q ^ 83) := by gcongr
    _ = _ := by ring

/-- The part of the expected value that depends on the distribution of the sizes. -/
noncomputable def q (k t : ℕ) : ℝ :=
  (((27 * k - t)! : ℝ) * (27 * k + t)!) ^ 2 / ((23 * k + t)! * (23 * k - t)!)

lemma q_step {k t : ℕ} (ht : t < 2 * k) : q k t ≤ q k (t + 1) := by
  obtain ⟨u, hu⟩ : ∃ u, 27 * k - t = u + 1 := ⟨27 * k - t - 1, by omega⟩
  obtain ⟨v, hv⟩ : ∃ v, 23 * k - t = v + 1 := ⟨23 * k - t - 1, by omega⟩
  have hu' : 27 * k - (t + 1) = u := by omega
  have hv' : 23 * k - (t + 1) = v := by omega
  have ru : (u : ℝ) = 27 * k - t - 1 := by
    have : u + 1 + t = 27 * k := by omega
    have : (u : ℝ) + 1 + t = 27 * k := by exact_mod_cast this
    linarith
  have rv : (v : ℝ) = 23 * k - t - 1 := by
    have : v + 1 + t = 23 * k := by omega
    have : (v : ℝ) + 1 + t = 23 * k := by exact_mod_cast this
    linarith
  have ht' : (t : ℝ) + 1 ≤ 2 * k := by exact_mod_cast ht
  have t0 : (0 : ℝ) ≤ t := by positivity
  unfold q
  rw [hu, hv, hu', hv', ← Nat.add_assoc, ← Nat.add_assoc, Nat.factorial_succ u, Nat.factorial_succ v,
    Nat.factorial_succ (27 * k + t), Nat.factorial_succ (23 * k + t)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have key : ((u : ℝ) + 1) ^ 2 * (23 * k + t + 1) ≤ (27 * k + t + 1) ^ 2 * (v + 1) := by
    rw [ru, rv]
    have : 0 ≤ (2 * (t : ℝ) + 1) * ((27 * k + 1 / 2) * (19 * k + 1 / 2) - (t + 1 / 2) ^ 2) := by
      apply mul_nonneg (by positivity)
      nlinarith
    nlinarith
  push_cast
  calc _ = (((u : ℝ) + 1) ^ 2 * (23 * k + t + 1)) *
          ((u ! : ℝ) ^ 2 * ((27 * k + t)! : ℝ) ^ 2 * (23 * k + t)! * v !) := by ring
    _ ≤ ((27 * k + t + 1) ^ 2 * ((v : ℝ) + 1)) *
          ((u ! : ℝ) ^ 2 * ((27 * k + t)! : ℝ) ^ 2 * (23 * k + t)! * v !) := by gcongr
    _ = _ := by ring

lemma q_le {k t : ℕ} (ht : t ≤ 2 * k) : q k t ≤ q k (2 * k) := by
  induction ht using Nat.decreasingInduction with
  | self => exact le_rfl
  | of_succ m hm ih => exact (q_step hm).trans ih

lemma q_end (k : ℕ) : q k (2 * k) = ((29 * k)! : ℝ) ^ 2 * (25 * k)! / (21 * k)! := by
  unfold q
  rw [show 27 * k - 2 * k = 25 * k by omega, show 27 * k + 2 * k = 29 * k by omega,
    show 23 * k + 2 * k = 25 * k by omega, show 23 * k - 2 * k = 21 * k by omega]
  field_simp

lemma term_eq {k a b : ℕ} (hab : a + b = 46 * k) (ha : a ≤ 25 * k) (hb : b ≤ 25 * k) :
    ((50 * k).choose a : ℝ) * (50 * k).choose b * ((50 * k - b).choose a / (50 * k).choose a : ℝ) ^ 3 =
      (((50 * k - a)! : ℝ) * (50 * k - b)!) ^ 2 / (a ! * b !) / ((50 * k)! * ((4 * k)! : ℝ) ^ 3) := by
  rw [Nat.cast_choose ℝ (show a ≤ 50 * k by omega), Nat.cast_choose ℝ (show b ≤ 50 * k by omega),
    Nat.cast_choose ℝ (show a ≤ 50 * k - b by omega), show 50 * k - b - a = 4 * k by omega]
  field_simp

lemma term_le {k a b : ℕ} (hab : a + b = 46 * k) (ha : a ≤ 25 * k) (hb : b ≤ 25 * k) :
    ((50 * k).choose a : ℝ) * (50 * k).choose b * ((50 * k - b).choose a / (50 * k).choose a : ℝ) ^ 3 ≤
      ((29 * k)! : ℝ) ^ 2 * (25 * k)! / (21 * k)! / ((50 * k)! * ((4 * k)! : ℝ) ^ 3) := by
  rw [term_eq hab ha hb, ← q_end]
  gcongr
  rcases le_total b a with h | h
  · obtain ⟨t, rfl⟩ : ∃ t, a = 23 * k + t := ⟨a - 23 * k, by omega⟩
    have hb' : b = 23 * k - t := by omega
    refine le_trans (le_of_eq ?_) (q_le (k := k) (t := t) (by omega))
    unfold q
    rw [hb', show 50 * k - (23 * k + t) = 27 * k - t by omega, show 50 * k - (23 * k - t) = 27 * k + t by omega]
  · obtain ⟨t, rfl⟩ : ∃ t, b = 23 * k + t := ⟨b - 23 * k, by omega⟩
    have ha' : a = 23 * k - t := by omega
    refine le_trans (le_of_eq ?_) (q_le (k := k) (t := t) (by omega))
    unfold q
    rw [ha', show 50 * k - (23 * k + t) = 27 * k - t by omega, show 50 * k - (23 * k - t) = 27 * k + t by omega]
    ring

lemma sum_lt_one {k : ℕ} (hk : 0 < k) :
    ∑ a ∈ Icc (21 * k) (25 * k), ((50 * k).choose a : ℝ) * (50 * k).choose (46 * k - a) *
      ((50 * k - (46 * k - a)).choose a / (50 * k).choose a : ℝ) ^ 3 < 1 := by
  have h1 := sum_le_card_nsmul (Icc (21 * k) (25 * k)) (fun a => ((50 * k).choose a : ℝ) *
      (50 * k).choose (46 * k - a) * ((50 * k - (46 * k - a)).choose a / (50 * k).choose a : ℝ) ^ 3)
      (((29 * k)! : ℝ) ^ 2 * (25 * k)! / (21 * k)! / ((50 * k)! * ((4 * k)! : ℝ) ^ 3)) (by
        intro a ha
        rw [mem_Icc] at ha
        exact term_le (by omega) ha.2 (by omega))
  refine lt_of_le_of_lt h1 ?_
  rw [Nat.card_Icc, show 25 * k + 1 - 21 * k = 4 * k + 1 by omega, nsmul_eq_mul, div_div, ← mul_div_assoc,
    div_lt_one (by positivity)]
  have := final_estimate hk
  push_cast
  linarith

end RainbowMatching
