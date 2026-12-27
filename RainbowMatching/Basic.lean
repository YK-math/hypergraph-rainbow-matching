module

public import Mathlib
public import RainbowMatching.Defs

@[expose] public section

/-! Elementary facts on rainbow matchings, and the greedy bound for full rainbow matchings. -/
namespace RainbowMatching

open Finset

variable {V : Type}

/-- A rainbow matching given by a list of edges and a list of colours. -/
lemma hasRainbowMatching_iff {n s : ℕ} {M : Fin n → Finset (Finset V)} :
    HasRainbowMatching M s ↔ ∃ (e : Fin s → Finset V) (φ : Fin s → Fin n), Function.Injective e ∧
      Function.Injective φ ∧ (∀ i j, i ≠ j → Disjoint (e i) (e j)) ∧ ∀ i, e i ∈ M (φ i) := by
  classical
  constructor
  · rintro ⟨R, hR, hd, φ, hφ, hm⟩
    let E : Fin s ≃ R := (Fintype.equivFinOfCardEq (by rw [Fintype.card_coe, hR])).symm
    refine ⟨fun i => (E i).1, fun i => φ (E i), fun a b hab => E.injective (Subtype.ext hab),
      hφ.comp E.injective, fun i j hij => ?_, fun i => hm _⟩
    exact hd (E i).2 (E j).2 fun h => hij (E.injective (Subtype.ext h))
  · rintro ⟨e, φ, he, hφ, hd, hm⟩
    have hex : ∀ x : {x // x ∈ univ.image e}, ∃ i, e i = x.1 := by
      intro x
      obtain ⟨i, -, hi⟩ := mem_image.1 x.2
      exact ⟨i, hi⟩
    choose u hu using hex
    refine ⟨univ.image e, by rw [card_image_of_injective _ he, card_univ, Fintype.card_fin], ?_, fun x => φ (u x),
      ?_, ?_⟩
    · intro x hx y hy hxy
      obtain ⟨i, -, rfl⟩ := mem_image.1 (mem_coe.1 hx)
      obtain ⟨j, -, rfl⟩ := mem_image.1 (mem_coe.1 hy)
      exact hd i j fun h => hxy (by rw [h])
    · intro x y hxy
      have := hφ hxy
      exact Subtype.ext (by rw [← hu x, ← hu y, this])
    · intro x
      have := hm (u x)
      rwa [hu x] at this

lemma HasRainbowMatching.mono {n s t : ℕ} {M : Fin n → Finset (Finset V)} (h : HasRainbowMatching M s) (hts : t ≤ s) :
    HasRainbowMatching M t := by
  rw [hasRainbowMatching_iff] at h ⊢
  obtain ⟨e, φ, he, hφ, hd, hm⟩ := h
  exact ⟨e ∘ Fin.castLE hts, φ ∘ Fin.castLE hts, he.comp (Fin.castLE_injective hts), hφ.comp (Fin.castLE_injective hts),
    fun i j hij => hd _ _ fun h => hij (Fin.castLE_injective hts h), fun i => hm _⟩

/-- A rainbow matching of smaller matchings, with some of the colours, is one of the original family. -/
lemma HasRainbowMatching.transfer {n m s : ℕ} {M : Fin n → Finset (Finset V)} {M' : Fin m → Finset (Finset V)}
    (h : HasRainbowMatching M' s) (f : Fin m → Fin n) (hf : Function.Injective f) (hM : ∀ i, M' i ⊆ M (f i)) :
    HasRainbowMatching M s := by
  obtain ⟨R, hR, hd, φ, hφ, hm⟩ := h
  exact ⟨R, hR, hd, f ∘ φ, hf.comp hφ, fun e => hM _ (hm e)⟩

/-- A full rainbow matching contains a full rainbow matching of the first `t` colours. -/
lemma HasRainbowMatching.restrict {n t : ℕ} {M : Fin n → Finset (Finset V)} (h : HasRainbowMatching M n) (ht : t ≤ n) :
    HasRainbowMatching (fun i : Fin t => M (Fin.castLE ht i)) t := by
  rw [hasRainbowMatching_iff] at h ⊢
  obtain ⟨e, φ, he, hφ, hd, hm⟩ := h
  let E := Equiv.ofBijective φ (Finite.injective_iff_bijective.1 hφ)
  have hE : ∀ x, φ (E.symm x) = x := fun x => E.apply_symm_apply x
  refine ⟨fun i => e (E.symm (Fin.castLE ht i)), id,
    he.comp (E.symm.injective.comp (Fin.castLE_injective ht)), Function.injective_id, fun i j hij => hd _ _ ?_, fun i => ?_⟩
  · intro h
    exact hij (Fin.castLE_injective ht (E.symm.injective h))
  · have := hm (E.symm (Fin.castLE ht i))
    rwa [hE] at this

/-- In a matching with more edges than `X` has vertices, some edge avoids `X`. -/
lemma exists_disjoint {M : Finset (Finset V)} (hM : (M : Set (Finset V)).PairwiseDisjoint id) (X : Finset V)
    (hX : #X < #M) : ∃ e ∈ M, Disjoint e X := by
  classical
  by_contra! hc
  have hex : ∀ e : Finset V, ∃ v, e ∈ M → v ∈ e ∧ v ∈ X := by
    intro e
    by_cases he : e ∈ M
    · obtain ⟨v, h1, h2⟩ := not_disjoint_iff.1 (hc e he)
      exact ⟨v, fun _ => ⟨h1, h2⟩⟩
    · by_cases hV : Nonempty V
      · exact ⟨hV.some, fun h => absurd h he⟩
      · exfalso
        have : X = ∅ := by
          ext v
          exact (hV ⟨v⟩).elim
        obtain ⟨e', he'⟩ := card_pos.1 (lt_of_le_of_lt (Nat.zero_le _) hX)
        exact hc e' he' (by rw [this]; exact disjoint_empty_right _)
  choose v hv using hex
  have : #M ≤ #X := by
    refine card_le_card_of_injOn v (fun e he => (hv e he).2) ?_
    intro e he e' he' h
    by_contra hne
    exact disjoint_left.1 (hM he he' hne) (hv e he).1 (h ▸ (hv e' he').1)
  omega

/-- The greedy bound: `n` matchings with at least `r * n` edges have a full rainbow matching. -/
lemma greedy {r : ℕ} (hr : 0 < r) : ∀ (n : ℕ) (M : Fin n → Finset (Finset V)),
    (∀ i, IsMatching r (M i) ∧ r * n ≤ #(M i)) →
      ∃ e : Fin n → Finset V, (∀ i, e i ∈ M i) ∧ ∀ i j, i ≠ j → Disjoint (e i) (e j) := by
  classical
  intro n
  induction n with
  | zero => intro M _; exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩
  | succ n ih =>
    intro M hM
    obtain ⟨e, he, hd⟩ := ih (fun i => M i.succ) fun i =>
      ⟨(hM _).1, (Nat.mul_le_mul_left r (Nat.le_succ n)).trans (hM _).2⟩
    have hc : #(univ.biUnion e) ≤ r * n := by
      refine card_biUnion_le.trans ?_
      rw [sum_congr rfl fun i _ => (hM i.succ).1.1 _ (he i)]
      simp [Nat.mul_comm]
    obtain ⟨x, hx, hxd⟩ := exists_disjoint (hM 0).1.2 (univ.biUnion e) (by
      have := (hM 0).2
      rw [Nat.mul_succ] at this
      omega)
    have hxe : ∀ i, Disjoint x (e i) := fun i => hxd.mono_right (subset_biUnion_of_mem e (mem_univ i))
    refine ⟨Fin.cons x e, fun i => ?_, fun i j => ?_⟩
    · refine Fin.cases ?_ (fun i => ?_) i
      · simpa using hx
      · simpa using he i
    · refine Fin.cases ?_ (fun i => ?_) i <;> refine Fin.cases ?_ (fun j => ?_) j
      · intro h; exact absurd rfl h
      · intro _; simpa using hxe j
      · intro _; simpa using (hxe i).symm
      · intro h
        simpa using hd i j fun h' => h (by rw [h'])

lemma guaranteed_mul {r : ℕ} (hr : 0 < r) (n : ℕ) : Guaranteed r n (r * n) n := by
  intro V M hM
  obtain ⟨e, he, hd⟩ := greedy hr n M fun i => ⟨(hM i).1, (hM i).2.ge⟩
  rw [hasRainbowMatching_iff]
  refine ⟨e, id, fun i j hij => ?_, Function.injective_id, hd, he⟩
  by_contra hne
  have h1 := hd i j hne
  rw [← hij, disjoint_self] at h1
  have h2 := (hM i).1.1 _ (he i)
  rw [h1] at h2
  simp at h2
  omega

lemma Guaranteed.partite {r n m s : ℕ} (h : Guaranteed r n m s) : GuaranteedPartite r n m s :=
  fun V _ M hM => h V M fun i => ⟨(hM i).1, (hM i).2.2⟩

lemma guaranteed_zero (r n m : ℕ) : Guaranteed r n m 0 := by
  intro V M _
  rw [hasRainbowMatching_iff]
  exact ⟨fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0, fun i => i.elim0⟩

end RainbowMatching
