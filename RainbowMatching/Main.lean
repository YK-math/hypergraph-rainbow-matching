module

public import Mathlib
public import RainbowMatching.Basic
public import RainbowMatching.Block

@[expose] public section

/-! The main theorems. -/
namespace RainbowMatching

open Finset

open Filter Topology

lemma subset_matching {V : Type} {r m : ℕ} {part : V → Fin r} {M : Finset (Finset V)}
    (hM : IsMatching r M ∧ IsPartite part M) (hm : m ≤ #M) :
    ∃ M' ⊆ M, IsMatching r M' ∧ IsPartite part M' ∧ #M' = m := by
  obtain ⟨M', hs, hc⟩ := exists_subset_card_eq hm
  exact ⟨M', hs, ⟨fun e he => hM.1.1 e (hs he), hM.1.2.subset (by exact_mod_cast hs)⟩, fun e he => hM.2 e (hs he), hc⟩

/-- No rainbow matching with `46k` edges is guaranteed for `n ≤ 50k` matchings with `n` edges. -/
lemma lt_of_guaranteedPartite {r n k s : ℕ} (hr : 3 ≤ r) (hk : 0 < k) (hn : n ≤ 50 * k)
    (h : GuaranteedPartite r n n s) : s < 46 * k := by
  by_contra! hs
  obtain ⟨V, part, M, hM, hno⟩ := block hr hk
  choose M' hsub hM' using fun i : Fin n =>
    subset_matching ⟨(hM (Fin.castLE hn i)).1, (hM (Fin.castLE hn i)).2.1⟩ (hn.trans (hM (Fin.castLE hn i)).2.2.ge)
  exact hno (((h V part M' hM').mono hs).transfer _ (Fin.castLE_injective hn) hsub)

/-- A full rainbow matching of `n ≥ 46k` matchings is only guaranteed if they have more than `50k` edges. -/
lemma lt_of_guaranteedPartite_full {r n k m : ℕ} (hr : 3 ≤ r) (hk : 0 < k) (hn : 46 * k ≤ n)
    (h : GuaranteedPartite r n m n) : 50 * k < m := by
  by_contra! hm
  obtain ⟨V, part, M, hM, hno⟩ := block hr hk
  let f : Fin n → Fin (50 * k) := fun i => if hi : i.val < 46 * k then ⟨i.val, by omega⟩ else ⟨0, by omega⟩
  choose M' hsub hM' using fun i : Fin n =>
    subset_matching ⟨(hM (f i)).1, (hM (f i)).2.1⟩ (hm.trans (hM (f i)).2.2.ge)
  refine hno (((h V part M' hM').restrict hn).transfer (fun i => f (Fin.castLE hn i)) ?_ fun i => hsub _)
  intro a b hab
  have ha := a.isLt
  have hb := b.isLt
  simp only [f, Fin.val_castLE, ha, hb, dite_true, Fin.mk.injEq] at hab
  exact Fin.ext hab

lemma bddAbove_partite {r n : ℕ} (hr : 3 ≤ r) : BddAbove {s | GuaranteedPartite r n n s} :=
  ⟨46 * (n + 1), fun _ hs => (lt_of_guaranteedPartite hr (Nat.succ_pos n) (by omega) hs).le⟩

/-- `g(r, n)` is the largest guaranteed size. -/
theorem g_isGreatest {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : IsGreatest {s | GuaranteedPartite r n n s} (g r n) :=
  ⟨Nat.sSup_mem ⟨0, (guaranteed_zero r n n).partite⟩ (bddAbove_partite hr), fun _ hs => le_csSup (bddAbove_partite hr) hs⟩

/-- `g'(r, n)` is the largest guaranteed size. -/
theorem g'_isGreatest {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : IsGreatest {s | Guaranteed r n n s} (g' r n) := by
  have hb : BddAbove {s | Guaranteed r n n s} := (bddAbove_partite hr).mono fun _ hs => Guaranteed.partite hs
  exact ⟨Nat.sSup_mem ⟨0, guaranteed_zero r n n⟩ hb, fun _ hs => le_csSup hb hs⟩

/-- `h(r, n)` is the smallest sufficient number of edges. -/
theorem h_isLeast {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : IsLeast {m | GuaranteedPartite r n m n} (h r n) :=
  ⟨Nat.sInf_mem ⟨r * n, (guaranteed_mul (by omega) n).partite⟩, fun _ hm => Nat.sInf_le hm⟩

/-- `h'(r, n)` is the smallest sufficient number of edges. -/
theorem h'_isLeast {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : IsLeast {m | Guaranteed r n m n} (h' r n) :=
  ⟨Nat.sInf_mem ⟨r * n, guaranteed_mul (by omega) n⟩, fun _ hm => Nat.sInf_le hm⟩

lemma h'_le {r : ℕ} (hr : 3 ≤ r) (n : ℕ) : h' r n ≤ r * n := (h'_isLeast hr n).2 (guaranteed_mul (by omega) n)

/-- **Upper bounds.** For `r ≥ 3` and `n ≥ 1`, `g'(r, n) ≤ g(r, n) ≤ 46⌈n/50⌉ - 1`. -/
theorem g_upper_bound {r n : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n) :
    g' r n ≤ g r n ∧ g r n ≤ 46 * ⌈(n : ℚ) / 50⌉₊ - 1 := by
  refine ⟨(g_isGreatest hr n).2 (g'_isGreatest hr n).1.partite, ?_⟩
  have hk : 0 < ⌈(n : ℚ) / 50⌉₊ := Nat.ceil_pos.2 (by positivity)
  have hle : n ≤ 50 * ⌈(n : ℚ) / 50⌉₊ := by
    have := Nat.le_ceil ((n : ℚ) / 50)
    rw [div_le_iff₀ (by norm_num)] at this
    have h2 : (n : ℚ) ≤ ((50 * ⌈(n : ℚ) / 50⌉₊ : ℕ) : ℚ) := by push_cast; linarith
    exact_mod_cast h2
  have := lt_of_guaranteedPartite hr hk hle (g_isGreatest hr n).1
  omega

/-- **Lower bounds.** For `r ≥ 3` and `n ≥ 1`, `h'(r, n) ≥ h(r, n) ≥ 50⌊n/46⌋ + 1`. -/
theorem h_lower_bound {r n : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n) :
    50 * (n / 46) + 1 ≤ h r n ∧ h r n ≤ h' r n := by
  refine ⟨?_, (h_isLeast hr n).2 (h'_isLeast hr n).1.partite⟩
  rcases Nat.eq_zero_or_pos (n / 46) with h0 | hk
  · rw [h0]
    by_contra! hc
    have h1 : h r n = 0 := by omega
    have h2 := (h_isLeast hr n).1
    rw [h1] at h2
    obtain ⟨R, hR, -, φ, -, hm⟩ := h2 (Fin r) id (fun _ => ∅) fun i =>
      ⟨⟨by simp, by simp⟩, by intro e he; simp at he, by simp⟩
    obtain ⟨e, he⟩ := card_pos.1 (by omega : 0 < #R)
    simpa using hm ⟨e, he⟩
  · exact lt_of_guaranteedPartite_full hr hk (by omega) (h_isLeast hr n).1

lemma g_real {r n : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n) : (g r n : ℝ) / n ≤ 23 / 25 + 46 / n := by
  have hle := lt_of_guaranteedPartite hr (k := (n + 49) / 50) (by omega) (by omega) (g_isGreatest hr n).1
  have h1 : 50 * g r n ≤ 46 * n + 46 * 50 := by omega
  have h2 : (50 : ℝ) * g r n ≤ 46 * n + 46 * 50 := by exact_mod_cast h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_add_div _ _ (by norm_num) hn'.ne', div_le_div_iff₀ hn' (by positivity)]
  nlinarith

lemma h_real {r n : ℕ} (hr : 3 ≤ r) (hn : 1 ≤ n) : 25 / 23 - 50 / n ≤ (h r n : ℝ) / n := by
  have hle := (h_lower_bound hr hn).1
  have h1 : 50 * n ≤ 46 * h r n + 46 * 50 := by omega
  have h2 : (50 : ℝ) * n ≤ 46 * h r n + 46 * 50 := by exact_mod_cast h1
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  rw [div_sub_div _ _ (by norm_num) hn'.ne', div_le_div_iff₀ (by positivity) hn']
  nlinarith

lemma tendsto_const_div (a b : ℝ) : Tendsto (fun n : ℕ => a + b / n) atTop (𝓝 a) := by
  simpa using tendsto_const_nhds.add (tendsto_const_div_atTop_nhds_zero_nat b)

/-- `limsup g'(r, n)/n ≤ limsup g(r, n)/n ≤ 23/25` for `r ≥ 3`. -/
theorem limsup_g_le {r : ℕ} (hr : 3 ≤ r) :
    limsup (fun n : ℕ => (g' r n : ℝ) / n) atTop ≤ limsup (fun n : ℕ => (g r n : ℝ) / n) atTop ∧
      limsup (fun n : ℕ => (g r n : ℝ) / n) atTop ≤ 23 / 25 := by
  have ht := tendsto_const_div (23 / 25) 46
  have hev : ∀ᶠ n : ℕ in atTop, (g r n : ℝ) / n ≤ 23 / 25 + 46 / n :=
    (eventually_ge_atTop 1).mono fun n hn => g_real hr hn
  have hev' : ∀ᶠ n : ℕ in atTop, (g' r n : ℝ) / n ≤ (g r n : ℝ) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have : (g' r n : ℝ) ≤ g r n := by exact_mod_cast (g_upper_bound hr hn).1
    gcongr
  have cob : ∀ f : ℕ → ℕ, IsCoboundedUnder (· ≤ ·) atTop fun n : ℕ => (f n : ℝ) / n := fun f =>
    (isBoundedUnder_of ⟨0, fun n => by positivity⟩ : IsBoundedUnder (· ≥ ·) atTop _).isCoboundedUnder_le
  constructor
  · exact limsup_le_limsup hev' (cob _) (ht.isBoundedUnder_le.mono_le hev)
  · rw [← ht.limsup_eq]
    exact limsup_le_limsup hev (cob _) ht.isBoundedUnder_le

/-- `liminf h'(r, n)/n ≥ liminf h(r, n)/n ≥ 25/23` for `r ≥ 3`. -/
theorem le_liminf_h {r : ℕ} (hr : 3 ≤ r) :
    25 / 23 ≤ liminf (fun n : ℕ => (h r n : ℝ) / n) atTop ∧
      liminf (fun n : ℕ => (h r n : ℝ) / n) atTop ≤ liminf (fun n : ℕ => (h' r n : ℝ) / n) atTop := by
  have ht := tendsto_const_div (25 / 23) (-50)
  have hev : ∀ᶠ n : ℕ in atTop, 25 / 23 + (-50 : ℝ) / n ≤ (h r n : ℝ) / n := by
    filter_upwards [eventually_ge_atTop 1] with n hn
    have := h_real hr hn
    rwa [neg_div, ← sub_eq_add_neg]
  have hle : ∀ n : ℕ, 1 ≤ n → (h r n : ℝ) / n ≤ (h' r n : ℝ) / n := by
    intro n hn
    have : (h r n : ℝ) ≤ h' r n := by exact_mod_cast (h_lower_bound hr hn).2
    gcongr
  have hup : ∀ n : ℕ, (h' r n : ℝ) / n ≤ r := by
    intro n
    apply div_le_of_le_mul₀ (by positivity) (by positivity)
    exact_mod_cast h'_le hr n
  have cob' : IsCoboundedUnder (· ≥ ·) atTop fun n : ℕ => (h' r n : ℝ) / n :=
    (isBoundedUnder_of ⟨(r : ℝ), hup⟩ : IsBoundedUnder (· ≤ ·) atTop _).isCoboundedUnder_ge
  have cob : IsCoboundedUnder (· ≥ ·) atTop fun n : ℕ => (h r n : ℝ) / n :=
    (isBoundedUnder_of_eventually_le (a := (r : ℝ))
      ((eventually_ge_atTop 1).mono fun n hn => (hle n hn).trans (hup n))).isCoboundedUnder_ge
  constructor
  · rw [← ht.liminf_eq]
    exact liminf_le_liminf hev ht.isBoundedUnder_ge cob
  · exact liminf_le_liminf ((eventually_ge_atTop 1).mono hle) (isBoundedUnder_of ⟨0, fun n => by positivity⟩) cob'

/-- **The conjecture fails for every `r ≥ 3`, for each of the four functions.** -/
theorem conjecture_false {r : ℕ} (hr : 3 ≤ r) :
    ¬ Tendsto (fun n : ℕ => (g r n : ℝ) / n) atTop (𝓝 1) ∧
    ¬ Tendsto (fun n : ℕ => (g' r n : ℝ) / n) atTop (𝓝 1) ∧
    ¬ Tendsto (fun n : ℕ => (h r n : ℝ) / n) atTop (𝓝 1) ∧
    ¬ Tendsto (fun n : ℕ => (h' r n : ℝ) / n) atTop (𝓝 1) := by
  obtain ⟨g1, g2⟩ := limsup_g_le hr
  obtain ⟨h1, h2⟩ := le_liminf_h hr
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_, fun t => ?_⟩
  · rw [t.limsup_eq] at g2; norm_num at g2
  · rw [t.limsup_eq] at g1; linarith
  · rw [t.liminf_eq] at h1; norm_num at h1
  · rw [t.liminf_eq] at h2; linarith

/-- **The construction.** For every `k ≥ 1` there are `50k` perfect matchings in a `3`-partite `3`-uniform hypergraph
with `50k` vertices in each part that have no rainbow matching with `46k` edges. -/
theorem exists_family {k : ℕ} (hk : 1 ≤ k) :
    ∃ M : Fin (50 * k) → Finset (Finset (Fin 3 × Fin (50 * k))),
      (∀ i, IsMatching 3 (M i) ∧ IsPartite Prod.fst (M i) ∧ #(M i) = 50 * k) ∧ ¬ HasRainbowMatching M (46 * k) :=
  block_three hk

end RainbowMatching
