import OMAReductions.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1

-- Step the-sharp-dimension-threshold-for-finite-k-ary-averaging-p-0027.R1.H1.R1.H1
-- Credit: @Cameron-Lyons
-- Proof of binary perfect mixability for non-power-of-2 n >= 5 (following Coviello Gonzalez
-- and Chrobak, arXiv:1806.08875, Section 5, adapted directly to primitive integer vectors).

namespace OMA.BinaryMixability

open BigOperators
open OMA.S_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027
open OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1

/-! ### Part 1: Affine invariance and integer mixing operations -/

private lemma move_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) {x y : Fin n → ℚ}
    (h : Move k x y) :
    Move k (fun i => a * x i + b) (fun i => a * y i + b) := by
  obtain ⟨S, hS, rfl⟩ := h
  refine ⟨S, hS, ?_⟩
  funext i
  by_cases hi : i ∈ S
  · simp only [hi, ↓reduceIte]
    have hk' : (k : ℚ) ≠ 0 := by exact_mod_cast hk
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, hS, nsmul_eq_mul]
    field_simp
  · simp only [hi, ↓reduceIte]

private lemma reach_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) {x y : Fin n → ℚ}
    (h : Relation.ReflTransGen (Move k) x y) :
    Relation.ReflTransGen (Move k) (fun i => a * x i + b) (fun i => a * y i + b) := by
  induction h with
  | refl => exact Relation.ReflTransGen.refl
  | tail _ hm ih => exact Relation.ReflTransGen.tail ih (move_affine hk a b hm)

private lemma mixable_of_affine {n k : ℕ} (hk : k ≠ 0) (a b : ℚ) (x : Fin n → ℚ)
    (h : Mixable k (fun i => a * x i + b)) (ha : a ≠ 0) : Mixable k x := by
  obtain ⟨y, hxy, hy⟩ := h
  have hback := reach_affine hk a⁻¹ (-(a⁻¹ * b)) hxy
  have hx : (fun i => a⁻¹ * (a * x i + b) + -(a⁻¹ * b)) = x := by
    funext i; field_simp; ring
  rw [hx] at hback
  exact ⟨fun i => a⁻¹ * y i + -(a⁻¹ * b), hback, fun i j => by dsimp only; rw [hy i j]⟩

private def intMix {n : ℕ} (E : Fin n → ℤ) (a b : Fin n) : Fin n → ℤ :=
  fun i => if i = a ∨ i = b then (E a + E b) / 2 else E i

private def psi {n : ℕ} (E : Fin n → ℤ) : ℕ :=
  ∑ i : Fin n, (E i * E i).natAbs

private def mult {n : ℕ} (E : Fin n → ℤ) (v : ℤ) : ℕ :=
  (Finset.univ.filter fun i => E i = v).card

private def vals {n : ℕ} (E : Fin n → ℤ) : Finset ℤ :=
  Finset.univ.image E

private def PIncong (n : ℕ) (E : Fin n → ℤ) : Prop :=
  ∀ p : ℕ, p.Prime → p ≠ 2 → p ∣ n → ∃ i j : Fin n, ¬ (p : ℤ) ∣ E i - E j

private def HasTwoNonSingletons {n : ℕ} (E : Fin n → ℤ) : Prop :=
  ∃ v₁ v₂ : ℤ, v₁ ≠ v₂ ∧ 2 ≤ mult E v₁ ∧ 2 ≤ mult E v₂

private def NonBlocking (n : ℕ) (E : Fin n → ℤ) : Prop :=
  ∀ a : ℤ, mult E a = n - 2 → ∃ i : Fin n, E i ≠ a ∧ Even (E i - a)

private lemma even_sub_iff (x y : ℤ) : Even (x - y) ↔ (Even x ↔ Even y) := by
  simp only [Int.even_iff]
  omega

private lemma even_add_of_even_sub {x y : ℤ} (h : Even (x - y)) : 2 ∣ (x + y) := by
  rw [Int.even_iff] at h
  omega

private lemma two_mul_mid {x y : ℤ} (h : Even (x - y)) : 2 * ((x + y) / 2) = x + y := by
  have hd := even_add_of_even_sub h
  omega

private lemma mid_ne_left {x y : ℤ} (hne : x ≠ y) (h : Even (x - y)) : (x + y) / 2 ≠ x := by
  have hm := two_mul_mid h; omega

private lemma mid_ne_right {x y : ℤ} (hne : x ≠ y) (h : Even (x - y)) : (x + y) / 2 ≠ y := by
  have hm := two_mul_mid h; omega

private lemma intMix_move {n : ℕ} (E : Fin n → ℤ) {a b : Fin n} (hab : a ≠ b)
    (hev : Even (E a - E b)) :
    Move 2 (fun i => (E i : ℚ)) (fun i => (intMix E a b i : ℚ)) := by
  refine ⟨{a, b}, Finset.card_pair hab, ?_⟩
  funext i
  simp only [intMix, Finset.mem_insert, Finset.mem_singleton]
  split_ifs with h
  · rw [Finset.sum_pair hab]
    have hm : (2 : ℤ) * ((E a + E b) / 2) = E a + E b := two_mul_mid hev
    have hq : (2 : ℚ) * (((E a + E b) / 2 : ℤ) : ℚ) = (E a : ℚ) + (E b : ℚ) := by
      exact_mod_cast hm
    linarith
  · rfl

private lemma intMix_sum {n : ℕ} (E : Fin n → ℤ) {a b : Fin n} (hab : a ≠ b)
    (hev : Even (E a - E b)) :
    ∑ i, intMix E a b i = ∑ i, E i := by
  have hm : 2 * ((E a + E b) / 2) = E a + E b := two_mul_mid hev
  let S : Finset (Fin n) := {a, b}
  rw [← Finset.sum_add_sum_compl S (f := intMix E a b), ← Finset.sum_add_sum_compl S (f := E)]
  have h1 : ∑ i ∈ S, intMix E a b i = ∑ i ∈ S, E i := by
    simp only [S, Finset.sum_pair hab, intMix, true_or, or_true, ↓reduceIte]
    omega
  have h2 : ∑ i ∈ Sᶜ, intMix E a b i = ∑ i ∈ Sᶜ, E i := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [intMix, hi.1, hi.2, or_self, ↓reduceIte]
  rw [h1, h2]

private lemma intMix_psi_lt {n : ℕ} (E : Fin n → ℤ) {a b : Fin n} (hab : a ≠ b)
    (hne : E a ≠ E b) (hev : Even (E a - E b)) :
    psi (intMix E a b) < psi E := by
  have hm : 2 * ((E a + E b) / 2) = E a + E b := two_mul_mid hev
  let S : Finset (Fin n) := {a, b}
  unfold psi
  rw [← Finset.sum_add_sum_compl S, ← Finset.sum_add_sum_compl S (f := fun i => (E i * E i).natAbs)]
  have h2 : ∑ i ∈ Sᶜ, (intMix E a b i * intMix E a b i).natAbs =
      ∑ i ∈ Sᶜ, (E i * E i).natAbs := by
    refine Finset.sum_congr rfl fun i hi => ?_
    simp only [S, Finset.mem_compl, Finset.mem_insert, Finset.mem_singleton, not_or] at hi
    simp only [intMix, hi.1, hi.2, or_self, ↓reduceIte]
  rw [h2]
  suffices h1 : ∑ i ∈ S, (intMix E a b i * intMix E a b i).natAbs <
      ∑ i ∈ S, (E i * E i).natAbs by omega
  simp only [S, Finset.sum_pair hab, intMix, true_or, or_true, ↓reduceIte]
  set m : ℤ := (E a + E b) / 2
  suffices hlt : (m * m + m * m : ℤ) < E a * E a + E b * E b by
    have hcast : (((m * m).natAbs + (m * m).natAbs : ℕ) : ℤ) <
        (((E a * E a).natAbs + (E b * E b).natAbs : ℕ) : ℤ) := by
      push_cast
      rw [abs_of_nonneg (mul_self_nonneg m), abs_of_nonneg (mul_self_nonneg (E a)),
        abs_of_nonneg (mul_self_nonneg (E b))]
      exact hlt
    exact_mod_cast hcast
  have hdiff : E a - E b ≠ 0 := sub_ne_zero.mpr hne
  have hpos : (0 : ℤ) < (E a - E b) * (E a - E b) := mul_self_pos.mpr hdiff
  have h4m : 4 * (m * m) = (E a + E b) * (E a + E b) := by
    rw [show 4 * (m * m) = (2 * m) * (2 * m) by ring, hm]
  linarith

private lemma mixable_of_intMix {n : ℕ} {E : Fin n → ℤ} {a b : Fin n} (hab : a ≠ b)
    (hev : Even (E a - E b)) (h : Mixable 2 (fun i => (intMix E a b i : ℚ))) :
    Mixable 2 (fun i => (E i : ℚ)) := by
  obtain ⟨y, hy, hconst⟩ := h
  exact ⟨y, Relation.ReflTransGen.head (intMix_move E hab hev) hy, hconst⟩

/-! ### Part 2: Multiplicity and sorted value-profile helpers -/

private lemma mult_pos_iff {n : ℕ} (E : Fin n → ℤ) (v : ℤ) :
    0 < mult E v ↔ v ∈ vals E := by
  simp only [mult, vals, Finset.card_pos, Finset.filter_nonempty_iff, Finset.mem_image,
    Finset.mem_univ, true_and]

private lemma exists_eq_of_mult_pos {n : ℕ} {E : Fin n → ℤ} {v : ℤ} (h : 0 < mult E v) :
    ∃ i : Fin n, E i = v := by
  have := (mult_pos_iff E v).mp h
  simpa [vals] using this

private lemma exists_ne_of_two_le_mult {n : ℕ} {E : Fin n → ℤ} {v : ℤ}
    (h : 2 ≤ mult E v) (a : Fin n) : ∃ b : Fin n, b ≠ a ∧ E b = v := by
  let S := Finset.univ.filter (fun i : Fin n => E i = v)
  have hcard : 1 ≤ (S.erase a).card := by
    have := Finset.card_erase_le (s := S) (a := a)
    by_cases ha : a ∈ S
    · rw [Finset.card_erase_of_mem ha]; exact Nat.le_sub_of_add_le (by simpa [S, mult] using h)
    · rw [Finset.erase_eq_of_notMem ha]; exact le_trans (by omega) h
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by omega : 0 < (S.erase a).card)
  rw [Finset.mem_erase, Finset.mem_filter] at hb
  exact ⟨b, hb.1, hb.2.2⟩

private lemma exists_two_indices_of_two_le_mult {n : ℕ} {E : Fin n → ℤ} {v : ℤ}
    (h : 2 ≤ mult E v) : ∃ a b : Fin n, a ≠ b ∧ E a = v ∧ E b = v := by
  obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E v)
  obtain ⟨b, hba, hb⟩ := exists_ne_of_two_le_mult h a
  exact ⟨a, b, hba.symm, ha, hb⟩

private lemma mult_intMix_left {n : ℕ} (E : Fin n → ℤ) {a b : Fin n}
    (hab : a ≠ b) (hne : E a ≠ E b) (hev : Even (E a - E b)) :
    mult (intMix E a b) (E a) = mult E (E a) - 1 := by
  have hmid := mid_ne_left hne hev
  have heq : (Finset.univ.filter fun i => intMix E a b i = E a) =
      (Finset.univ.filter fun i => E i = E a).erase a := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [intMix]
    by_cases hia : i = a
    · subst hia; simp [hmid]
    · by_cases hib : i = b
      · subst hib; simp [hmid, hne.symm]
      · simp [hia, hib]
  unfold mult
  rw [heq, Finset.card_erase_of_mem (by simp)]

private lemma mult_intMix_right {n : ℕ} (E : Fin n → ℤ) {a b : Fin n}
    (hab : a ≠ b) (hne : E a ≠ E b) (hev : Even (E a - E b)) :
    mult (intMix E a b) (E b) = mult E (E b) - 1 := by
  have hmid := mid_ne_right hne hev
  have heq : (Finset.univ.filter fun i => intMix E a b i = E b) =
      (Finset.univ.filter fun i => E i = E b).erase b := by
    ext i
    simp only [Finset.mem_erase, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [intMix]
    by_cases hia : i = a
    · subst hia; simp [hmid, hne]
    · by_cases hib : i = b
      · subst hib; simp [hmid]
      · simp [hia, hib]
  unfold mult
  rw [heq, Finset.card_erase_of_mem (by simp)]

private lemma mult_intMix_mid {n : ℕ} (E : Fin n → ℤ) {a b : Fin n}
    (hab : a ≠ b) (hne : E a ≠ E b) (hev : Even (E a - E b)) :
    mult (intMix E a b) ((E a + E b) / 2) = mult E ((E a + E b) / 2) + 2 := by
  have hml := mid_ne_left hne hev
  have hmr := mid_ne_right hne hev
  set e := (E a + E b) / 2
  have heq : (Finset.univ.filter fun i => intMix E a b i = e) =
      insert a (insert b (Finset.univ.filter fun i => E i = e)) := by
    ext i
    simp only [Finset.mem_insert, Finset.mem_filter, Finset.mem_univ, true_and]
    dsimp only [intMix]
    by_cases hia : i = a
    · subst hia; simp [e]
    · by_cases hib : i = b
      · subst hib; simp [e]
      · simp [hia, hib]
  have ha_not : a ∉ insert b (Finset.univ.filter fun i => E i = e) := by
    simp [hab, Ne.symm hml]
  have hb_not : b ∉ (Finset.univ.filter fun i => E i = e) := by
    simp [Ne.symm hmr]
  unfold mult
  rw [heq, Finset.card_insert_of_notMem ha_not, Finset.card_insert_of_notMem hb_not]

private lemma mult_intMix_other {n : ℕ} (E : Fin n → ℤ) {a b : Fin n}
    {w : ℤ} (hwa : w ≠ E a) (hwb : w ≠ E b) (hwm : w ≠ (E a + E b) / 2) :
    mult (intMix E a b) w = mult E w := by
  unfold mult
  congr 1
  ext i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  dsimp only [intMix]
  by_cases hia : i = a
  · subst hia; simp [Ne.symm hwm, Ne.symm hwa]
  · by_cases hib : i = b
    · subst hib; simp [Ne.symm hwm, Ne.symm hwb]
    · simp [hia, hib]

private lemma sum_mult_eq_card {n : ℕ} (E : Fin n → ℤ) :
    ∑ v ∈ vals E, mult E v = n := by
  have h := Finset.card_eq_sum_card_fiberwise (s := (Finset.univ : Finset (Fin n)))
    (t := vals E) (f := E) (fun i _ => Finset.mem_image_of_mem E (Finset.mem_univ i))
  simpa [mult] using h.symm

private lemma sum_eq_sum_mult {n : ℕ} (E : Fin n → ℤ) :
    ∑ i : Fin n, E i = ∑ v ∈ vals E, (mult E v : ℤ) * v := by
  rw [← Finset.sum_fiberwise_of_maps_to (g := E) (t := vals E)
    (fun i _ => Finset.mem_image_of_mem E (Finset.mem_univ i))]
  refine Finset.sum_congr rfl fun v _ => ?_
  rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp hi).2), Finset.sum_const,
    nsmul_eq_mul]
  rfl

private lemma vals_intMix_subset {n : ℕ} (E : Fin n → ℤ) (a b : Fin n) :
    vals (intMix E a b) ⊆ insert ((E a + E b) / 2) (vals E) := by
  intro w hw
  obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hw
  simp only [intMix, Finset.mem_insert]
  split_ifs
  · exact Or.inl rfl
  · exact Or.inr (Finset.mem_image_of_mem E (Finset.mem_univ i))

private lemma card_vals_intMix_le_two_of {n : ℕ} (E : Fin n → ℤ) {a b : Fin n}
    {x y : ℤ} (hsub : ∀ w, 0 < mult (intMix E a b) w → w = x ∨ w = y) :
    (vals (intMix E a b)).card ≤ 2 := by
  have h : vals (intMix E a b) ⊆ {x, y} := by
    intro w hw
    rcases hsub w ((mult_pos_iff _ w).mpr hw) with rfl | rfl <;> simp
  exact (Finset.card_le_card h).trans Finset.card_le_two

private lemma mult_le_of_sum_sub {n : ℕ} (E : Fin n → ℤ) (v : ℤ) :
    mult E v ≤ n := by
  have h := Finset.card_filter_le (Finset.univ : Finset (Fin n)) (fun i => E i = v)
  simpa [mult] using h

private lemma sorted_vals {n : ℕ} (E : Fin n → ℤ) :
    ∃ L : List ℤ, L.Nodup ∧ L.length = (vals E).card ∧
      (∀ v, v ∈ L ↔ v ∈ vals E) ∧
      L.Pairwise (fun u v => mult E v ≤ mult E u) ∧
      (L.map (mult E)).sum = n := by
  let L := (vals E).toList.mergeSort (fun u v => decide (mult E v ≤ mult E u))
  have hperm : L.Perm (vals E).toList := List.mergeSort_perm _ _
  have hnodup : L.Nodup := hperm.nodup_iff.mpr (Finset.nodup_toList _)
  have hlen : L.length = (vals E).card := by
    rw [hperm.length_eq, Finset.length_toList]
  have hmem : ∀ v, v ∈ L ↔ v ∈ vals E := fun v => by
    rw [hperm.mem_iff, Finset.mem_toList]
  have hpair : L.Pairwise (fun u v => mult E v ≤ mult E u) := by
    have hs := List.pairwise_mergeSort (le := fun u v => decide (mult E v ≤ mult E u))
      (by intro a b c hab hbc; simp only [decide_eq_true_eq] at hab hbc ⊢; omega)
      (by intro a b; simp only [Bool.or_eq_true, decide_eq_true_eq]; omega)
      (vals E).toList
    exact hs.imp fun h => of_decide_eq_true h
  have hsum : (L.map (mult E)).sum = n := by
    rw [(hperm.map (mult E)).sum_eq, ← Multiset.sum_coe, ← Multiset.map_coe, Finset.coe_toList]
    exact sum_mult_eq_card E
  exact ⟨L, hnodup, hlen, hmem, hpair, hsum⟩

/-! ### Part 3: Base mixability lemmas (paired zero and at most 2 distinct values) -/

private lemma mixable_of_paired_zero {n : ℕ} (E : Fin n → ℤ) (a : ℤ)
    (S₁ S₂ : Finset (Fin n)) (hdis : Disjoint S₁ S₂) (hcard : S₁.card = S₂.card)
    (h1 : ∀ i ∈ S₁, E i = a) (h2 : ∀ i ∈ S₂, E i = -a)
    (hout : ∀ i, i ∉ S₁ → i ∉ S₂ → E i = 0) :
    Mixable 2 (fun i => (E i : ℚ)) := by
  let A : Fin 2 → Finset (Fin n) := fun r => if r = 0 then S₁ else S₂
  let c : Fin 2 → ℚ := fun r => if r = 0 then (a : ℚ) else -(a : ℚ)
  have hAc : ∀ r, (A r).card = S₁.card := fun r => by fin_cases r <;> simp [A, hcard]
  have hAd : ∀ r s, r ≠ s → Disjoint (A r) (A s) := fun r s hrs => by
    fin_cases r <;> fin_cases s
    · exact absurd rfl hrs
    · simpa [A] using hdis
    · simpa [A] using hdis.symm
    · exact absurd rfl hrs
  have hAy : ∀ r, ∀ i ∈ A r, (E i : ℚ) = c r := fun r i hi => by
    fin_cases r
    · simp only [A, c] at hi ⊢; exact_mod_cast h1 i hi
    · simp only [A, c] at hi ⊢
      have := h2 i hi; push_cast [this]; rfl
  obtain ⟨z, hz, hzin, hzout⟩ := tuple_mix S₁.card A (fun i => (E i : ℚ)) c hAc hAd hAy
  have hsumc : (∑ r : Fin 2, c r) / (2 : ℕ) = 0 := by
    rw [Fin.sum_univ_two]; simp [c]
  refine ⟨z, hz, fun i j => ?_⟩
  have hzero : ∀ l : Fin n, z l = 0 := fun l => by
    by_cases hl : l ∈ Finset.univ.biUnion A
    · rw [hzin l hl, hsumc]
    · rw [hzout l hl]
      have hl1 : l ∉ S₁ := fun h => hl (Finset.mem_biUnion.mpr ⟨0, Finset.mem_univ _, by simpa [A] using h⟩)
      have hl2 : l ∉ S₂ := fun h => hl (Finset.mem_biUnion.mpr ⟨1, Finset.mem_univ _, by simpa [A] using h⟩)
      exact_mod_cast hout l hl1 hl2
  rw [hzero i, hzero j]

private lemma mix_blocks_zero_aux {n τ : ℕ} (a₁ a₂ : ℕ) (c₁ c₂ : ℚ)
    (hcard : a₁ + a₂ = 2 ^ τ) (hsum : (a₁ : ℚ) * c₁ + (a₂ : ℚ) * c₂ = 0) :
    ∀ (r : ℕ) (T : Finset (Fin n)) (x : Fin n → ℚ),
      (T.filter fun i => x i = c₁).card = r * a₁ →
      (T.filter fun i => x i = c₂).card = r * a₂ →
      (∀ i ∈ T, x i = c₁ ∨ x i = c₂) →
      c₁ ≠ c₂ →
      ∃ y, Relation.ReflTransGen (Move 2) x y ∧ (∀ i ∈ T, y i = 0) ∧ (∀ i, i ∉ T → y i = x i) := by
  intro r
  induction r with
  | zero =>
    intro T x h1 h2 hT hc
    have hTempty : T = ∅ := by
      rw [Finset.eq_empty_iff_forall_notMem]
      intro i hi
      rcases hT i hi with h | h
      · have hpos : 0 < (T.filter fun j => x j = c₁).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
        omega
      · have hpos : 0 < (T.filter fun j => x j = c₂).card :=
          Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr ⟨hi, h⟩⟩
        omega
    subst hTempty
    exact ⟨x, Relation.ReflTransGen.refl, fun _ h => absurd h (Finset.notMem_empty _), fun _ _ => rfl⟩
  | succ r ih =>
    intro T x h1 h2 hT hc
    let T₁ := T.filter fun i => x i = c₁
    let T₂ := T.filter fun i => x i = c₂
    have hdis12 : Disjoint T₁ T₂ := by
      rw [Finset.disjoint_left]
      intro i hi1 hi2
      exact hc ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2)
    obtain ⟨A₁, hA₁sub, hA₁card⟩ := Finset.exists_subset_card_eq (s := T₁) (n := a₁)
      (by rw [show T₁.card = (r + 1) * a₁ from h1, Nat.succ_mul]; omega)
    obtain ⟨A₂, hA₂sub, hA₂card⟩ := Finset.exists_subset_card_eq (s := T₂) (n := a₂)
      (by rw [show T₂.card = (r + 1) * a₂ from h2, Nat.succ_mul]; omega)
    have hdisA : Disjoint A₁ A₂ :=
      Finset.disjoint_of_subset_left hA₁sub (Finset.disjoint_of_subset_right hA₂sub hdis12)
    let B := A₁ ∪ A₂
    have hBsub : B ⊆ T := Finset.union_subset
      (hA₁sub.trans (Finset.filter_subset _ _)) (hA₂sub.trans (Finset.filter_subset _ _))
    have hBcard : B.card = 2 ^ τ := by
      rw [Finset.card_union_of_disjoint hdisA, hA₁card, hA₂card, hcard]
    have hBsum : ∑ i ∈ B, x i = 0 := by
      rw [Finset.sum_union hdisA]
      have hs1 : ∑ i ∈ A₁, x i = (a₁ : ℚ) * c₁ := by
        rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hA₁sub hi)).2),
          Finset.sum_const, hA₁card, nsmul_eq_mul]
      have hs2 : ∑ i ∈ A₂, x i = (a₂ : ℚ) * c₂ := by
        rw [Finset.sum_congr rfl (fun i hi => (Finset.mem_filter.mp (hA₂sub hi)).2),
          Finset.sum_const, hA₂card, nsmul_eq_mul]
      rw [hs1, hs2, hsum]
    obtain ⟨x₁, hx₁, hx₁in, hx₁out⟩ := block_mix (by omega : 0 < 2) τ B x hBcard
    have hx₁zero : ∀ i ∈ B, x₁ i = 0 := fun i hi => by rw [hx₁in i hi, hBsum, zero_div]
    have hf1 : ((T \ B).filter fun i => x₁ i = c₁) = T₁ \ A₁ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, T₁, B, Finset.mem_union, not_or]
      constructor
      · rintro ⟨⟨hiT, hiA1, hiA2⟩, hxi⟩
        rw [hx₁out i (by simp [B, hiA1, hiA2])] at hxi
        exact ⟨⟨hiT, hxi⟩, hiA1⟩
      · rintro ⟨⟨hiT, hxi⟩, hiA1⟩
        have hiA2 : i ∉ A₂ := fun h => Finset.disjoint_left.mp hdis12
          (Finset.mem_filter.mpr ⟨hiT, hxi⟩) (hA₂sub h)
        refine ⟨⟨hiT, hiA1, hiA2⟩, ?_⟩
        rw [hx₁out i (by simp [B, hiA1, hiA2]), hxi]
    have hf2 : ((T \ B).filter fun i => x₁ i = c₂) = T₂ \ A₂ := by
      ext i
      simp only [Finset.mem_filter, Finset.mem_sdiff, T₂, B, Finset.mem_union, not_or]
      constructor
      · rintro ⟨⟨hiT, hiA1, hiA2⟩, hxi⟩
        rw [hx₁out i (by simp [B, hiA1, hiA2])] at hxi
        exact ⟨⟨hiT, hxi⟩, hiA2⟩
      · rintro ⟨⟨hiT, hxi⟩, hiA2⟩
        have hiA1 : i ∉ A₁ := fun h => Finset.disjoint_left.mp hdis12
          (hA₁sub h) (Finset.mem_filter.mpr ⟨hiT, hxi⟩)
        refine ⟨⟨hiT, hiA1, hiA2⟩, ?_⟩
        rw [hx₁out i (by simp [B, hiA1, hiA2]), hxi]
    have hc1 : ((T \ B).filter fun i => x₁ i = c₁).card = r * a₁ := by
      rw [hf1, Finset.card_sdiff_of_subset hA₁sub, hA₁card]
      have : T₁.card = (r + 1) * a₁ := h1
      rw [this, Nat.succ_mul]; omega
    have hc2 : ((T \ B).filter fun i => x₁ i = c₂).card = r * a₂ := by
      rw [hf2, Finset.card_sdiff_of_subset hA₂sub, hA₂card]
      have : T₂.card = (r + 1) * a₂ := h2
      rw [this, Nat.succ_mul]; omega
    have hTB : ∀ i ∈ T \ B, x₁ i = c₁ ∨ x₁ i = c₂ := fun i hi => by
      rw [hx₁out i (Finset.mem_sdiff.mp hi).2]
      exact hT i (Finset.mem_sdiff.mp hi).1
    obtain ⟨y, hy, hyin, hyout⟩ := ih (T \ B) x₁ hc1 hc2 hTB hc
    refine ⟨y, hx₁.trans hy, ?_, ?_⟩
    · intro i hi
      by_cases hiB : i ∈ B
      · rw [hyout i (fun h => (Finset.mem_sdiff.mp h).2 hiB), hx₁zero i hiB]
      · exact hyin i (Finset.mem_sdiff.mpr ⟨hi, hiB⟩)
    · intro i hi
      rw [hyout i (fun h => hi (Finset.sdiff_subset h)), hx₁out i (fun h => hi (hBsub h))]

/-- Lemma 10 + Lemma 9: if `E` has sum `0`, is `p̄`-incongruent, and takes at most `2` distinct
values, then `E` is `2`-mixable. -/
private lemma mixable_of_card_vals_le_two {n : ℕ} (hn : 0 < n) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (hcard : (vals E).card ≤ 2) :
    Mixable 2 (fun i => (E i : ℚ)) := by
  by_cases h1 : (vals E).card ≤ 1
  · refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have hi : E i ∈ vals E := Finset.mem_image_of_mem E (Finset.mem_univ i)
    have hj : E j ∈ vals E := Finset.mem_image_of_mem E (Finset.mem_univ j)
    have heq := Finset.card_le_one.mp h1 (E i) hi (E j) hj
    dsimp only
    exact_mod_cast heq
  · have h2 : (vals E).card = 2 := by omega
    obtain ⟨c₁, c₂, hcne, hvals⟩ := Finset.card_eq_two.mp h2
    have hmem : ∀ i : Fin n, E i = c₁ ∨ E i = c₂ := fun i => by
      have : E i ∈ vals E := Finset.mem_image_of_mem E (Finset.mem_univ i)
      rw [hvals, Finset.mem_insert, Finset.mem_singleton] at this
      exact this
    let f₁ := mult E c₁
    let f₂ := mult E c₂
    have hfsum : f₁ + f₂ = n := by
      have h := sum_mult_eq_card E
      rw [hvals, Finset.sum_pair hcne] at h
      exact h
    have hEsum : (f₁ : ℤ) * c₁ + (f₂ : ℤ) * c₂ = 0 := by
      have h := sum_eq_sum_mult E
      rw [hsum, hvals, Finset.sum_pair hcne] at h
      exact h.symm
    let τ := n.factorization 2
    let σ := n / 2 ^ τ
    have hpow_dvd : 2 ^ τ ∣ n := Nat.ordProj_dvd n 2
    have hn_eq : σ * 2 ^ τ = n := Nat.div_mul_cancel hpow_dvd
    have hσ_pos : 0 < σ := Nat.div_pos (Nat.le_of_dvd hn hpow_dvd) (by positivity)
    have hσ_dvd_n : σ ∣ n := ⟨2 ^ τ, hn_eq.symm⟩
    have hσ_odd : ¬ 2 ∣ σ := by
      intro h2σ
      obtain ⟨k, hk⟩ := h2σ
      have hdiv : 2 ^ (τ + 1) ∣ n := ⟨k, by rw [← hn_eq, hk, pow_succ]; ring⟩
      have hle := (Nat.Prime.pow_dvd_iff_le_factorization Nat.prime_two hn.ne').mp hdiv
      omega
    have hcop : Nat.Coprime σ (c₁ - c₂).natAbs := by
      rw [Nat.coprime_iff_gcd_eq_one]
      by_contra hg
      obtain ⟨p, hp, hpdvd⟩ := Nat.exists_prime_and_dvd hg
      have hpσ : p ∣ σ := hpdvd.trans (Nat.gcd_dvd_left _ _)
      have hpc : p ∣ (c₁ - c₂).natAbs := hpdvd.trans (Nat.gcd_dvd_right _ _)
      have hp2 : p ≠ 2 := fun h => hσ_odd (h ▸ hpσ)
      have hpn : p ∣ n := hpσ.trans hσ_dvd_n
      obtain ⟨i, j, hij⟩ := hpinc p hp hp2 hpn
      have hpz : (p : ℤ) ∣ c₁ - c₂ := Int.natCast_dvd.mpr hpc
      apply hij
      rcases hmem i with hi | hi <;> rcases hmem j with hj | hj <;> rw [hi, hj]
      · simp
      · exact hpz
      · simpa [neg_sub] using hpz.neg_right
      · simp
    have hσ_dvd_prod : σ ∣ f₁ * (c₁ - c₂).natAbs := by
      have hzeq : (f₁ : ℤ) * (c₁ - c₂) = -(n : ℤ) * c₂ := by
        have hfn : (f₁ : ℤ) + (f₂ : ℤ) = (n : ℤ) := by exact_mod_cast hfsum
        linear_combination hEsum - c₂ * hfn
      have hzdvd : (σ : ℤ) ∣ (f₁ : ℤ) * (c₁ - c₂) := by
        rw [hzeq]
        obtain ⟨k, hk⟩ := hσ_dvd_n
        refine ⟨-(k : ℤ) * c₂, ?_⟩
        push_cast [hk]; ring
      have hnat : σ ∣ ((f₁ : ℤ) * (c₁ - c₂)).natAbs := Int.natCast_dvd.mp hzdvd
      simpa [Int.natAbs_mul] using hnat
    have hσ_dvd_f₁ : σ ∣ f₁ := hcop.dvd_of_dvd_mul_right hσ_dvd_prod
    have hσ_dvd_f₂ : σ ∣ f₂ := by
      have : f₂ = n - f₁ := by omega
      rw [this]
      exact Nat.dvd_sub hσ_dvd_n hσ_dvd_f₁
    obtain ⟨a₁, ha₁⟩ := hσ_dvd_f₁
    obtain ⟨a₂, ha₂⟩ := hσ_dvd_f₂
    have ha_sum : a₁ + a₂ = 2 ^ τ := by
      have : σ * (a₁ + a₂) = σ * 2 ^ τ := by rw [mul_add, ← ha₁, ← ha₂, hfsum, hn_eq]
      exact Nat.eq_of_mul_eq_mul_left hσ_pos this
    have ha_zsum : (a₁ : ℚ) * (c₁ : ℚ) + (a₂ : ℚ) * (c₂ : ℚ) = 0 := by
      have hσq : (σ : ℚ) ≠ 0 := by exact_mod_cast hσ_pos.ne'
      have hq : (σ : ℚ) * ((a₁ : ℚ) * (c₁ : ℚ) + (a₂ : ℚ) * (c₂ : ℚ)) = 0 := by
        have : ((f₁ : ℤ) * c₁ + (f₂ : ℤ) * c₂ : ℚ) = 0 := by exact_mod_cast hEsum
        rw [ha₁, ha₂] at this
        push_cast at this
        linarith
      exact (mul_eq_zero.mp hq).resolve_left hσq
    have hfilt1 : (Finset.univ.filter fun i : Fin n => (E i : ℚ) = (c₁ : ℚ)).card = σ * a₁ := by
      have : (Finset.univ.filter fun i : Fin n => (E i : ℚ) = (c₁ : ℚ)) =
          (Finset.univ.filter fun i : Fin n => E i = c₁) := by
        ext i; simp [Int.cast_inj]
      rw [this]; exact ha₁
    have hfilt2 : (Finset.univ.filter fun i : Fin n => (E i : ℚ) = (c₂ : ℚ)).card = σ * a₂ := by
      have : (Finset.univ.filter fun i : Fin n => (E i : ℚ) = (c₂ : ℚ)) =
          (Finset.univ.filter fun i : Fin n => E i = c₂) := by
        ext i; simp [Int.cast_inj]
      rw [this]; exact ha₂
    obtain ⟨y, hy, hy0, _⟩ := mix_blocks_zero_aux a₁ a₂ (c₁ : ℚ) (c₂ : ℚ) ha_sum ha_zsum
      σ Finset.univ (fun i => (E i : ℚ)) hfilt1 hfilt2
      (fun i _ => by rcases hmem i with h | h <;> simp [h]) (by exact_mod_cast hcne)
    exact ⟨y, hy, fun i j => by rw [hy0 i (Finset.mem_univ _), hy0 j (Finset.mem_univ _)]⟩

/-! ### Part 4: Lemma 12 (p-safety, uniqueness of unsafe pairs, non-singletons, counting) -/

private lemma unsafe_endpoints_not_cong {n p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    {E : Fin n → ℤ} (hpinc : PIncong n E) {a b : Fin n} (hev : Even (E a - E b))
    (hcong : ∀ i j : Fin n, (p : ℤ) ∣ intMix E a b i - intMix E a b j) :
    ¬ (p : ℤ) ∣ E a - (E a + E b) / 2 ∧ ¬ (p : ℤ) ∣ E b - (E a + E b) / 2 := by
  set β := (E a + E b) / 2
  have h2β : 2 * β = E a + E b := two_mul_mid hev
  have hsym : E a - β = -(E b - β) := by omega
  have hiff : (p : ℤ) ∣ E a - β ↔ (p : ℤ) ∣ E b - β := by
    rw [hsym, dvd_neg]
  suffices hna : ¬ (p : ℤ) ∣ E a - β from ⟨hna, fun hb => hna (hiff.mpr hb)⟩
  intro ha
  have hb : (p : ℤ) ∣ E b - β := hiff.mp ha
  obtain ⟨i, j, hij⟩ := hpinc p hp hp2 hpn
  have hall : ∀ k : Fin n, (p : ℤ) ∣ E k - β := fun k => by
    by_cases hka : k = a
    · exact hka ▸ ha
    · by_cases hkb : k = b
      · exact hkb ▸ hb
      · have hk := hcong k a
        simp only [intMix, hka, hkb, or_self, true_or, ↓reduceIte] at hk
        exact hk
  apply hij
  have := dvd_sub (hall i) (hall j)
  rwa [sub_sub_sub_cancel_right] at this

/-- Lemma 12(a): for `n ≥ 5` and each odd prime `p ∣ n`, at most one unordered index pair
`{a, b}` is `p`-unsafe. -/
private lemma unsafe_pair_unique {n p : ℕ} (hn : 5 ≤ n) (hp : p.Prime) (hp2 : p ≠ 2)
    (hpn : p ∣ n) {E : Fin n → ℤ} (hpinc : PIncong n E)
    {a₁ b₁ a₂ b₂ : Fin n} (hab₁ : a₁ ≠ b₁) (hab₂ : a₂ ≠ b₂)
    (hpair : ({a₁, b₁} : Finset (Fin n)) ≠ {a₂, b₂})
    (hev₁ : Even (E a₁ - E b₁))
    (hcong₁ : ∀ i j : Fin n, (p : ℤ) ∣ intMix E a₁ b₁ i - intMix E a₁ b₁ j) :
    ∃ i j : Fin n, ¬ (p : ℤ) ∣ intMix E a₂ b₂ i - intMix E a₂ b₂ j := by
  set β := (E a₁ + E b₁) / 2
  have ⟨hna₁, hnb₁⟩ := unsafe_endpoints_not_cong hp hp2 hpn hpinc hev₁ hcong₁
  -- There exists x in {a₁, b₁} \ {a₂, b₂}
  have hx_ex : ∃ x ∈ ({a₁, b₁} : Finset (Fin n)), x ∉ ({a₂, b₂} : Finset (Fin n)) := by
    by_contra hall
    push Not at hall
    have hsub : ({a₁, b₁} : Finset (Fin n)) ⊆ {a₂, b₂} := fun x hx => hall x hx
    exact hpair (Finset.eq_of_subset_of_card_le hsub
      (by rw [Finset.card_pair hab₁, Finset.card_pair hab₂]))
  obtain ⟨x, hx1, hx2⟩ := hx_ex
  -- There exists k outside {a₁, b₁} ∪ {a₂, b₂} since its card is ≤ 4 < 5 ≤ n
  have hucard : (({a₁, b₁} : Finset (Fin n)) ∪ {a₂, b₂}).card < (Finset.univ : Finset (Fin n)).card := by
    have h1 := Finset.card_union_le ({a₁, b₁} : Finset (Fin n)) {a₂, b₂}
    rw [Finset.card_pair hab₁, Finset.card_pair hab₂] at h1
    simp only [Finset.card_univ, Fintype.card_fin]
    omega
  obtain ⟨k, _, hk⟩ := Finset.exists_mem_notMem_of_card_lt_card hucard
  rw [Finset.mem_union, not_or] at hk
  have hx_not_ab2 : ¬ (x = a₂ ∨ x = b₂) := by simpa using hx2
  have hk_not_ab2 : ¬ (k = a₂ ∨ k = b₂) := by simpa using hk.2
  have hk_not_ab1 : ¬ (k = a₁ ∨ k = b₁) := by simpa using hk.1
  have hk_cong : (p : ℤ) ∣ E k - β := by
    have h := hcong₁ k a₁
    simp only [intMix, hk_not_ab1, true_or, ↓reduceIte] at h
    exact h
  have hx_not_cong : ¬ (p : ℤ) ∣ E x - β := by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx1
    rcases hx1 with rfl | rfl
    · exact hna₁
    · exact hnb₁
  refine ⟨x, k, ?_⟩
  simp only [intMix, hx_not_ab2, hk_not_ab2, ↓reduceIte]
  intro hdiv
  apply hx_not_cong
  have := dvd_add hdiv hk_cong
  rwa [sub_add_sub_cancel] at this

/-- Lemma 12(c): mixing a non-singleton with any different same-parity element preserves `PIncong`. -/
private lemma pIncong_of_nonSingleton {n : ℕ} {E : Fin n → ℤ} (hpinc : PIncong n E)
    {a b : Fin n} (hne : E a ≠ E b) (hev : Even (E a - E b)) (hmult : 2 ≤ mult E (E a)) :
    PIncong n (intMix E a b) := by
  intro p hp hp2 hpn
  by_contra hall
  push Not at hall
  have ⟨hna, _⟩ := unsafe_endpoints_not_cong hp hp2 hpn hpinc hev hall
  obtain ⟨a', ha'a, ha'eq⟩ := exists_ne_of_two_le_mult hmult a
  have ha'b : a' ≠ b := fun h => hne (ha'eq.symm.trans (h ▸ rfl))
  have h := hall a' a
  simp only [intMix, ha'a, ha'b, or_self, true_or, ↓reduceIte, ha'eq] at h
  exact hna h

private lemma two_mul_add_five_le_three_pow (s : ℕ) (hs : 2 ≤ s) : 2 * s + 5 ≤ 3 ^ s := by
  induction s with
  | zero => omega
  | succ k ih =>
    by_cases hk : k = 1
    · subst hk; norm_num
    · have hk2 : 2 ≤ k := by omega
      have h1 := ih hk2
      rw [pow_succ]
      omega

/-- Lemma 12(b): for `n ≥ 7`, at least `5` indices are safe with every same-parity partner. -/
private lemma exists_five_safe_indices {n : ℕ} (hn : 7 ≤ n) {E : Fin n → ℤ} (hpinc : PIncong n E) :
    ∃ S : Finset (Fin n), 5 ≤ S.card ∧
      ∀ a ∈ S, ∀ b : Fin n, a ≠ b → E a ≠ E b → Even (E a - E b) → PIncong n (intMix E a b) := by
  classical
  let P : Finset ℕ := n.primeFactors.filter (· ≠ 2)
  let unsafePair : ℕ → Finset (Fin n) := fun p =>
    if h : ∃ a b : Fin n, a ≠ b ∧ Even (E a - E b) ∧
        ∀ i j : Fin n, (p : ℤ) ∣ intMix E a b i - intMix E a b j
    then {h.choose, h.choose_spec.choose} else ∅
  let U : Finset (Fin n) := P.biUnion unsafePair
  have hU_le : U.card ≤ 2 * P.card := by
    have h1 := Finset.card_biUnion_le (s := P) (t := unsafePair)
    have h2 : ∀ p ∈ P, (unsafePair p).card ≤ 2 := fun p _ => by
      dsimp only [unsafePair]
      split_ifs
      · exact Finset.card_le_two
      · simp
    calc U.card ≤ ∑ p ∈ P, (unsafePair p).card := h1
      _ ≤ ∑ _p ∈ P, 2 := Finset.sum_le_sum h2
      _ = 2 * P.card := by rw [Finset.sum_const, smul_eq_mul, mul_comm]
  have h2s5 : 2 * P.card + 5 ≤ n := by
    by_cases hs : P.card ≤ 1
    · omega
    · have hs2 : 2 ≤ P.card := by omega
      have hprod_dvd : (∏ p ∈ P, p) ∣ n :=
        (Finset.prod_dvd_prod_of_subset P n.primeFactors (fun p => p)
          (Finset.filter_subset _ _)).trans (Nat.prod_primeFactors_dvd n)
      have hprod_le : ∏ p ∈ P, p ≤ n := Nat.le_of_dvd (by omega) hprod_dvd
      have h3pow : 3 ^ P.card ≤ ∏ p ∈ P, p := by
        have hge3 : ∀ p ∈ P, 3 ≤ p := fun p hp => by
          rw [Finset.mem_filter, Nat.mem_primeFactors] at hp
          have := hp.1.1.two_le
          omega
        calc 3 ^ P.card = ∏ _p ∈ P, 3 := by rw [Finset.prod_const]
          _ ≤ ∏ p ∈ P, p := Finset.prod_le_prod' hge3
      exact (two_mul_add_five_le_three_pow P.card hs2).trans (h3pow.trans hprod_le)
  refine ⟨Finset.univ \ U, ?_, ?_⟩
  · rw [Finset.card_sdiff_of_subset (Finset.subset_univ U), Finset.card_univ, Fintype.card_fin]
    omega
  · intro a ha b hab _ hev p hp hp2 hpn
    by_contra hcong
    push Not at hcong
    have hpP : p ∈ P := Finset.mem_filter.mpr ⟨Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩, hp2⟩
    have hex : ∃ a' b' : Fin n, a' ≠ b' ∧ Even (E a' - E b') ∧
        ∀ i j : Fin n, (p : ℤ) ∣ intMix E a' b' i - intMix E a' b' j :=
      ⟨a, b, hab, hev, hcong⟩
    let a₀ := hex.choose
    let b₀ := hex.choose_spec.choose
    have hspec := hex.choose_spec.choose_spec
    have hpair_eq : ({a₀, b₀} : Finset (Fin n)) = {a, b} := by
      by_contra hne_pair
      obtain ⟨i, j, hij⟩ := unsafe_pair_unique (by omega) hp hp2 hpn hpinc hspec.1 hab hne_pair
        hspec.2.1 hspec.2.2
      exact hij (hcong i j)
    have ha_in_up : a ∈ unsafePair p := by
      dsimp only [unsafePair]
      rw [dif_pos hex]
      change a ∈ ({a₀, b₀} : Finset (Fin n))
      rw [hpair_eq]
      simp
    have ha_in_U : a ∈ U := Finset.mem_biUnion.mpr ⟨p, hpP, ha_in_up⟩
    exact (Finset.mem_sdiff.mp ha).2 ha_in_U

/-! ### Part 5: Proof for `n ≥ 7` (Lemmas 13–18 and initial conversion) -/

/-- Lemma 13: same-parity distinct values with `mult E e₁ ≥ 3` preserve Invariant (I). -/
private lemma step_lemma13 {n : ℕ} {E : Fin n → ℤ} (_hsum : ∑ i, E i = 0) (hpinc : PIncong n E)
    {e₁ e₂ : ℤ} (hne : e₁ ≠ e₂) (hev : Even (e₁ - e₂)) (hf1 : 3 ≤ mult E e₁) (hf2 : 1 ≤ mult E e₂) :
    ∃ a b : Fin n, a ≠ b ∧ E a ≠ E b ∧ Even (E a - E b) ∧
      PIncong n (intMix E a b) ∧ HasTwoNonSingletons (intMix E a b) := by
  obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
  obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
  have hab : a ≠ b := fun h => hne (ha.symm.trans (h ▸ hb))
  have hneab : E a ≠ E b := by rw [ha, hb]; exact hne
  have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev
  refine ⟨a, b, hab, hneab, hevab, pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega), ?_⟩
  refine ⟨e₁, (E a + E b) / 2, ?_, ?_, ?_⟩
  · have := mid_ne_left hneab hevab; rw [← ha]; exact this.symm
  · rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
  · rw [mult_intMix_mid E hab hneab hevab]; omega

/-- Lemma 14: three distinct same-parity values with `mult E e₁ ≥ 2` and `mult E e₂ ≥ 2`
preserve Invariant (I). -/
private lemma step_lemma14 {n : ℕ} {E : Fin n → ℤ} (hpinc : PIncong n E)
    {e₁ e₂ e₃ : ℤ} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (hev13 : Even (e₁ - e₃)) (hev23 : Even (e₂ - e₃))
    (hf1 : 2 ≤ mult E e₁) (hf2 : 2 ≤ mult E e₂) (hf3 : 1 ≤ mult E e₃) :
    ∃ a b : Fin n, a ≠ b ∧ E a ≠ E b ∧ Even (E a - E b) ∧
      PIncong n (intMix E a b) ∧ HasTwoNonSingletons (intMix E a b) := by
  have helper : ∀ u v : ℤ, u ≠ v → u ≠ e₃ → v ≠ e₃ → Even (u - e₃) →
      2 ≤ mult E u → 2 ≤ mult E v → (u - e₃).natAbs ≤ (v - e₃).natAbs →
      ∃ a b : Fin n, a ≠ b ∧ E a ≠ E b ∧ Even (E a - E b) ∧
        PIncong n (intMix E a b) ∧ HasTwoNonSingletons (intMix E a b) := by
    intro u v huv hu3 hv3 hevu hfu hfv hle
    obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E u)
    obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₃)
    have hab : a ≠ b := fun h => hu3 (ha.symm.trans (h ▸ hb))
    have hneab : E a ≠ E b := by rw [ha, hb]; exact hu3
    have hevab : Even (E a - E b) := by rw [ha, hb]; exact hevu
    have hmid_ne_v : (E a + E b) / 2 ≠ v := by
      have hm := two_mul_mid hevab
      rw [ha, hb] at hm ⊢
      intro heq
      have h1 : u - e₃ = 2 * (v - e₃) := by omega
      have h2 : (u - e₃).natAbs = 2 * (v - e₃).natAbs := by
        rw [h1, Int.natAbs_mul]; simp
      have h3 : 0 < (v - e₃).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr hv3)
      omega
    refine ⟨a, b, hab, hneab, hevab, pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega), ?_⟩
    refine ⟨v, (E a + E b) / 2, hmid_ne_v.symm, ?_, ?_⟩
    · rw [mult_intMix_other E (by rw [ha]; exact huv.symm) (by rw [hb]; exact hv3) hmid_ne_v.symm]
      exact hfv
    · rw [mult_intMix_mid E hab hneab hevab]; omega
  by_cases hle : (e₁ - e₃).natAbs ≤ (e₂ - e₃).natAbs
  · exact helper e₁ e₂ h12 h13 h23 hev13 hf1 hf2 hle
  · exact helper e₂ e₁ h12.symm h23 h13 hev23 hf2 hf1 (by omega)

/-- Lemma 15: three distinct same-parity values `e₁, e₂, e₃` with `mult E e₁ ≥ 2`, plus a fourth
distinct value `e₄` with `mult E e₄ ≥ 2`, preserve Invariant (I). -/
private lemma step_lemma15 {n : ℕ} {E : Fin n → ℤ} (hpinc : PIncong n E)
    {e₁ e₂ e₃ e₄ : ℤ} (h12 : e₁ ≠ e₂) (h13 : e₁ ≠ e₃) (h23 : e₂ ≠ e₃)
    (h41 : e₄ ≠ e₁) (h42 : e₄ ≠ e₂) (h43 : e₄ ≠ e₃)
    (hev12 : Even (e₁ - e₂)) (hev13 : Even (e₁ - e₃))
    (hf1 : 2 ≤ mult E e₁) (hf2 : 1 ≤ mult E e₂) (hf3 : 1 ≤ mult E e₃) (hf4 : 2 ≤ mult E e₄) :
    ∃ a b : Fin n, a ≠ b ∧ E a ≠ E b ∧ Even (E a - E b) ∧
      PIncong n (intMix E a b) ∧ HasTwoNonSingletons (intMix E a b) := by
  have helper : ∀ w : ℤ, e₁ ≠ w → e₄ ≠ w → Even (e₁ - w) → 1 ≤ mult E w → (e₁ + w) / 2 ≠ e₄ →
      ∃ a b : Fin n, a ≠ b ∧ E a ≠ E b ∧ Even (E a - E b) ∧
        PIncong n (intMix E a b) ∧ HasTwoNonSingletons (intMix E a b) := by
    intro w h1w h4w hevw hfw hmid
    obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
    obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E w)
    have hab : a ≠ b := fun h => h1w (ha.symm.trans (h ▸ hb))
    have hneab : E a ≠ E b := by rw [ha, hb]; exact h1w
    have hevab : Even (E a - E b) := by rw [ha, hb]; exact hevw
    have hmid' : (E a + E b) / 2 ≠ e₄ := by rw [ha, hb]; exact hmid
    refine ⟨a, b, hab, hneab, hevab, pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega), ?_⟩
    refine ⟨e₄, (E a + E b) / 2, hmid'.symm, ?_, ?_⟩
    · rw [mult_intMix_other E (by rw [ha]; exact h41) (by rw [hb]; exact h4w) hmid'.symm]
      exact hf4
    · rw [mult_intMix_mid E hab hneab hevab]; omega
  by_cases hm2 : (e₁ + e₂) / 2 ≠ e₄
  · exact helper e₂ h12 h42 hev12 hf2 hm2
  · push Not at hm2
    have hm3 : (e₁ + e₃) / 2 ≠ e₄ := by
      have h2a := two_mul_mid hev12
      have h2b := two_mul_mid hev13
      omega
    exact helper e₃ h13 h43 hev13 hf3 hm3

/-- Parity helper: among 3 integers, if none of the last two matches the first, they match each other. -/
private lemma even_sub_of_not_even_sub {x y z : ℤ}
    (h1 : ¬ Even (x - y)) (h2 : ¬ Even (x - z)) : Even (y - z) := by
  rw [even_sub_iff] at h1 h2 ⊢; tauto

private lemma even_sub_symm {x y : ℤ} (h : Even (x - y)) : Even (y - x) := by
  rw [even_sub_iff] at h ⊢; exact h.symm

private lemma even_sub_trans {x y z : ℤ} (h1 : Even (x - y)) (h2 : Even (y - z)) :
    Even (x - z) := by
  rw [even_sub_iff] at h1 h2 ⊢; exact h1.trans h2

private lemma step_ge7_card3 {n : ℕ} (hn : 7 ≤ n) {E : Fin n → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (htwo : HasTwoNonSingletons E)
    (hstep : ∀ {a b : Fin n}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong n (intMix E a b) → HasTwoNonSingletons (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = n)
    (h3 : L.length = 3) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h3, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2
    have h12 : e₁ ≠ e₂ := hnd.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2 e₂ rfl
    have hf2_pos : 1 ≤ mult E e₂ := by
      have := (mult_pos_iff E e₂).mpr ((hm e₂).mp (by simp)); omega
    have hf0_ge3 : 3 ≤ mult E e₀ := by omega
    have hf1_ge2 : 2 ≤ mult E e₁ := by
      obtain ⟨v₁, v₂, hvne, hv1, hv2⟩ := htwo
      have hv1m : v₁ ∈ [e₀, e₁, e₂] := (hm v₁).mpr ((mult_pos_iff E v₁).mp (by omega))
      have hv2m : v₂ ∈ [e₀, e₁, e₂] := (hm v₂).mpr ((mult_pos_iff E v₂).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1m hv2m
      rcases hv1m with rfl | rfl | rfl <;> rcases hv2m with rfl | rfl | rfl <;> omega
    by_cases hev01 : Even (e₀ - e₁)
    · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
        step_lemma13 hsum hpinc h01 hev01 hf0_ge3 (by omega)
      exact hstep hab hne hev hp' ht'
    · by_cases hev02 : Even (e₀ - e₂)
      · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
          step_lemma13 hsum hpinc h02 hev02 hf0_ge3 hf2_pos
        exact hstep hab hne hev hp' ht'
      · have hev12 : Even (e₁ - e₂) := even_sub_of_not_even_sub hev01 hev02
        by_cases hmid0 : (e₁ + e₂) / 2 = e₀ ∧ mult E e₁ = mult E e₂
        · -- Paired zero: e₀ = 0 and e₂ = -e₁!
          have h2m := two_mul_mid hev12
          have hEsum : (mult E e₀ : ℤ) * e₀ + (mult E e₁ : ℤ) * e₁ + (mult E e₂ : ℤ) * e₂ = 0 := by
            have h := sum_eq_sum_mult E
            have hvs : vals E = {e₀, e₁, e₂} := by
              ext x; rw [← hm x]; simp
            rw [hsum, hvs, Finset.sum_insert (by simp [h01, h02]),
              Finset.sum_insert (by simp [h12]), Finset.sum_singleton] at h
            linarith
          have he0_zero : e₀ = 0 := by
            have hfeq : (mult E e₁ : ℤ) = (mult E e₂ : ℤ) := by exact_mod_cast hmid0.2
            have hn_pos : (0 : ℤ) < (n : ℤ) := by omega
            have hmul : (n : ℤ) * e₀ = 0 := by
              have hns : (mult E e₀ : ℤ) + ((mult E e₁ : ℤ) + (mult E e₂ : ℤ)) = (n : ℤ) := by
                exact_mod_cast hs
              have hsum12 : e₁ + e₂ = 2 * e₀ := by omega
              rw [← hns, ← hfeq]
              rw [← hfeq] at hEsum
              linear_combination hEsum - (mult E e₁ : ℤ) * hsum12
            exact (mul_eq_zero.mp hmul).resolve_left hn_pos.ne'
          have he2_neg : e₂ = -e₁ := by omega
          refine mixable_of_paired_zero E e₁
            (Finset.univ.filter fun i => E i = e₁) (Finset.univ.filter fun i => E i = e₂)
            (by rw [Finset.disjoint_left]; intro i hi1 hi2
                exact h12 ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2))
            hmid0.2
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun i hi => by rw [(Finset.mem_filter.mp hi).2, he2_neg])
            (fun i hi1 hi2 => by
              have hi := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
              rcases hi with h | h | h
              · rw [h, he0_zero]
              · exact absurd h hi1
              · exact absurd h hi2)
        · -- Mix e₁ and e₂!
          obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
          have hab : a ≠ b := fun h => h12 (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact h12
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev12
          have hp' : PIncong n (intMix E a b) :=
            pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; exact hf1_ge2)
          by_cases hme0 : (E a + E b) / 2 = e₀
          · by_cases hf2_1 : mult E e₂ = 1
            · -- e₂ disappears, so ‖E'‖ ≤ 2!
              have hle2 : (vals (intMix E a b)).card ≤ 2 := by
                refine card_vals_intMix_le_two_of E (x := e₀) (y := e₁) fun w hw => ?_
                by_cases hw0 : w = e₀; · exact Or.inl hw0
                by_cases hw1 : w = e₁; · exact Or.inr hw1
                by_cases hw2 : w = e₂
                · subst hw2
                  rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw
                  omega
                · rw [mult_intMix_other E (by rw [ha]; exact hw1) (by rw [hb]; exact hw2)
                    (by rw [hme0]; exact hw0)] at hw
                  have hwm := (hm w).mpr ((mult_pos_iff E w).mp hw)
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at hwm
                  tauto
              exact mixable_of_intMix hab hevab
                (mixable_of_card_vals_le_two (by omega) (intMix E a b)
                  (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
            · -- mult E e₂ ≥ 2 and mult E e₁ > mult E e₂ ⇒ mult E e₁ ≥ 3!
              have hf1_ge3 : 3 ≤ mult E e₁ := by
                have : mult E e₁ ≠ mult E e₂ := fun heq => hmid0 ⟨by rw [← ha, ← hb]; exact hme0, heq⟩
                omega
              have ht' : HasTwoNonSingletons (intMix E a b) := by
                refine ⟨e₀, e₁, h01, ?_, ?_⟩
                · rw [← hme0, mult_intMix_mid E hab hneab hevab]; omega
                · rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
              exact hstep hab hneab hevab hp' ht'
          · -- (E a + E b) / 2 ≠ e₀: e₀ still has ≥ 3 and mid has ≥ 2!
            have ht' : HasTwoNonSingletons (intMix E a b) := by
              refine ⟨e₀, (E a + E b) / 2, Ne.symm hme0, ?_, ?_⟩
              · rw [mult_intMix_other E (by rw [ha]; exact h01) (by rw [hb]; exact h02)
                  (Ne.symm hme0)]
                omega
              · rw [mult_intMix_mid E hab hneab hevab]; omega
            exact hstep hab hneab hevab hp' ht'

private lemma step_ge7_card4 {n : ℕ} (hn : 7 ≤ n) {E : Fin n → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (htwo : HasTwoNonSingletons E)
    (hstep : ∀ {a b : Fin n}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong n (intMix E a b) → HasTwoNonSingletons (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = n)
    (h4 : L.length = 4) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h4, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂, e₃], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2.1
    have h03 : e₀ ≠ e₃ := hnd.1.2.2
    have h12 : e₁ ≠ e₂ := hnd.2.1.1
    have h13 : e₁ ≠ e₃ := hnd.2.1.2
    have h23 : e₂ ≠ e₃ := hnd.2.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2.1 e₂ (Or.inl rfl)
    have hf23 : mult E e₃ ≤ mult E e₂ := hp.2.2 e₃ rfl
    have hf3_pos : 1 ≤ mult E e₃ := by
      have := (mult_pos_iff E e₃).mpr ((hm e₃).mp (by simp)); omega
    have hf1_ge2 : 2 ≤ mult E e₁ := by
      obtain ⟨v₁, v₂, hvne, hv1, hv2⟩ := htwo
      have hv1m : v₁ ∈ [e₀, e₁, e₂, e₃] := (hm v₁).mpr ((mult_pos_iff E v₁).mp (by omega))
      have hv2m : v₂ ∈ [e₀, e₁, e₂, e₃] := (hm v₂).mpr ((mult_pos_iff E v₂).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv1m hv2m
      rcases hv1m with rfl | rfl | rfl | rfl <;> rcases hv2m with rfl | rfl | rfl | rfl <;> omega
    by_cases hf0_ge3 : 3 ≤ mult E e₀
    · -- Case 1: f₀ ≥ 3
      by_cases hev01 : Even (e₀ - e₁)
      · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h01 hev01 hf0_ge3 (by omega)
        exact hstep hab hne hev hp' ht'
      · by_cases hev02 : Even (e₀ - e₂)
        · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h02 hev02 hf0_ge3 (by omega)
          exact hstep hab hne hev hp' ht'
        · by_cases hev03 : Even (e₀ - e₃)
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h03 hev03 hf0_ge3 hf3_pos
            exact hstep hab hne hev hp' ht'
          · have hev13 := even_sub_of_not_even_sub hev01 hev03
            have hev23 := even_sub_of_not_even_sub hev02 hev03
            have hev12 := even_sub_of_not_even_sub hev01 hev02
            by_cases hf2_ge2 : 2 ≤ mult E e₂
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma14 hpinc h12 h13 h23 hev13 hev23 hf1_ge2 hf2_ge2 hf3_pos
              exact hstep hab hne hev hp' ht'
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma15 hpinc h12 h13 h23 h01 h02 h03 hev12 hev13 hf1_ge2 (by omega) hf3_pos (by omega)
              exact hstep hab hne hev hp' ht'
    · -- Case 2: f₀ = 2 ⇒ f₀ = f₁ = f₂ = 2
      have hf0_eq2 : mult E e₀ = 2 := by omega
      have hf1_eq2 : mult E e₁ = 2 := by omega
      have hf2_eq2 : mult E e₂ = 2 := by omega
      -- Helper for 2-2 parity split: mix e_a (mult 2) with e₃, keeping one of e_b, e_c (both mult 2)
      have split22 : ∀ ea eb ec : ℤ, ea ≠ e₃ → eb ≠ ea → eb ≠ e₃ → ec ≠ ea → ec ≠ e₃ → eb ≠ ec →
          Even (ea - e₃) → 2 ≤ mult E ea → 2 ≤ mult E eb → 2 ≤ mult E ec →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro ea eb ec ha3 hba hb3 hca hc3 hbc heva3 hfa hfb hfc
        obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₃)
        have hab : a ≠ b := fun h => ha3 (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact ha3
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact heva3
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; exact hfa)
        have ht' : HasTwoNonSingletons (intMix E a b) := by
          by_cases hmb : (E a + E b) / 2 ≠ eb
          · refine ⟨eb, (E a + E b) / 2, hmb.symm, ?_, ?_⟩
            · rw [mult_intMix_other E (by rw [ha]; exact hba) (by rw [hb]; exact hb3) hmb.symm]; exact hfb
            · rw [mult_intMix_mid E hab hneab hevab]; omega
          · push Not at hmb
            have hmc : (E a + E b) / 2 ≠ ec := by rw [hmb]; exact hbc
            refine ⟨ec, (E a + E b) / 2, hmc.symm, ?_, ?_⟩
            · rw [mult_intMix_other E (by rw [ha]; exact hca) (by rw [hb]; exact hc3) hmc.symm]; exact hfc
            · rw [mult_intMix_mid E hab hneab hevab]; omega
        exact hstep hab hneab hevab hp' ht'
      by_cases h01e : Even (e₀ - e₁)
      · by_cases h02e : Even (e₀ - e₂)
        · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
            step_lemma14 hpinc h01 h02 h12 h02e (even_sub_trans (even_sub_symm h01e) h02e)
              (by omega) (by omega) (by omega)
          exact hstep hab hne hev hp' ht'
        · by_cases h03e : Even (e₀ - e₃)
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
              step_lemma14 hpinc h01 h03 h13 h03e (even_sub_trans (even_sub_symm h01e) h03e)
                (by omega) (by omega) hf3_pos
            exact hstep hab hne hev hp' ht'
          · exact split22 e₂ e₀ e₁ h23 h02 h03 h12 h13 h01
              (even_sub_of_not_even_sub h02e h03e) (by omega) (by omega) (by omega)
      · by_cases h02e : Even (e₀ - e₂)
        · by_cases h03e : Even (e₀ - e₃)
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
              step_lemma14 hpinc h02 h03 h23 h03e (even_sub_trans (even_sub_symm h02e) h03e)
                (by omega) (by omega) hf3_pos
            exact hstep hab hne hev hp' ht'
          · exact split22 e₁ e₀ e₂ h13 h01 h03 h12.symm h23 h02
              (even_sub_of_not_even_sub h01e h03e) (by omega) (by omega) (by omega)
        · have h12e := even_sub_of_not_even_sub h01e h02e
          by_cases h03e : Even (e₀ - e₃)
          · exact split22 e₀ e₁ e₂ h03 h01.symm h13 h02.symm h23 h12
              h03e (by omega) (by omega) (by omega)
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
              step_lemma14 hpinc h12 h13 h23 (even_sub_of_not_even_sub h01e h03e)
                (even_sub_of_not_even_sub h02e h03e) (by omega) (by omega) hf3_pos
            exact hstep hab hne hev hp' ht'

private lemma step_ge7_card5 {n : ℕ} (hn : 7 ≤ n) {E : Fin n → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (htwo : HasTwoNonSingletons E)
    (hstep : ∀ {a b : Fin n}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong n (intMix E a b) → HasTwoNonSingletons (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = n)
    (h5 : 5 ≤ L.length) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h5, hnodup, hmem, hpair, hlsum with
  | e₀ :: e₁ :: e₂ :: e₃ :: e₄ :: rest, _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, not_or] at hnd
    simp only [List.pairwise_cons, List.mem_cons] at hp
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2.1
    have h03 : e₀ ≠ e₃ := hnd.1.2.2.1
    have h04 : e₀ ≠ e₄ := hnd.1.2.2.2.1
    have h12 : e₁ ≠ e₂ := hnd.2.1.1
    have h13 : e₁ ≠ e₃ := hnd.2.1.2.1
    have h14 : e₁ ≠ e₄ := hnd.2.1.2.2.1
    have h23 : e₂ ≠ e₃ := hnd.2.2.1.1
    have h24 : e₂ ≠ e₄ := hnd.2.2.1.2.1
    have h34 : e₃ ≠ e₄ := hnd.2.2.2.1.1
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2.1 e₂ (Or.inl rfl)
    have hf23 : mult E e₃ ≤ mult E e₂ := hp.2.2.1 e₃ (Or.inl rfl)
    have hf34 : mult E e₄ ≤ mult E e₃ := hp.2.2.2.1 e₄ (Or.inl rfl)
    have hfpos : ∀ v ∈ e₀ :: e₁ :: e₂ :: e₃ :: e₄ :: rest, 1 ≤ mult E v := fun v hv => by
      have := (mult_pos_iff E v).mpr ((hm v).mp hv); omega
    have hf2_pos : 1 ≤ mult E e₂ := hfpos e₂ (by simp)
    have hf3_pos : 1 ≤ mult E e₃ := hfpos e₃ (by simp)
    have hf4_pos : 1 ≤ mult E e₄ := hfpos e₄ (by simp)
    have hf1_ge2 : 2 ≤ mult E e₁ := by
      obtain ⟨v₁, v₂, hvne, hv1, hv2⟩ := htwo
      have hv1m := (hm v₁).mpr ((mult_pos_iff E v₁).mp (by omega))
      have hv2m := (hm v₂).mpr ((mult_pos_iff E v₂).mp (by omega))
      have hle0 : ∀ v ∈ e₀ :: e₁ :: e₂ :: e₃ :: e₄ :: rest, v ≠ e₀ → mult E v ≤ mult E e₁ := by
        intro v hv hv0
        simp only [List.mem_cons] at hv
        rcases hv with rfl | rfl | hr
        · exact absurd rfl hv0
        · exact le_rfl
        · exact hp.2.1 v hr
      by_cases h1 : v₁ = e₀
      · have h2 : v₂ ≠ e₀ := fun h => hvne (h1.trans h.symm)
        exact le_trans hv2 (hle0 v₂ hv2m h2)
      · exact le_trans hv1 (hle0 v₁ hv1m h1)
    by_cases hf0_ge3 : 3 ≤ mult E e₀
    · -- Case 1: f₀ ≥ 3
      by_cases hev01 : Even (e₀ - e₁)
      · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h01 hev01 hf0_ge3 (by omega)
        exact hstep hab hne hev hp' ht'
      · by_cases hev02 : Even (e₀ - e₂)
        · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h02 hev02 hf0_ge3 hf2_pos
          exact hstep hab hne hev hp' ht'
        · by_cases hev03 : Even (e₀ - e₃)
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ := step_lemma13 hsum hpinc h03 hev03 hf0_ge3 hf3_pos
            exact hstep hab hne hev hp' ht'
          · have hev12 := even_sub_of_not_even_sub hev01 hev02
            have hev13 := even_sub_of_not_even_sub hev01 hev03
            have hev23 := even_sub_of_not_even_sub hev02 hev03
            by_cases hf2_ge2 : 2 ≤ mult E e₂
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma14 hpinc h12 h13 h23 hev13 hev23 hf1_ge2 hf2_ge2 hf3_pos
              exact hstep hab hne hev hp' ht'
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma15 hpinc h12 h13 h23 h01 h02 h03 hev12 hev13 hf1_ge2 hf2_pos hf3_pos (by omega)
              exact hstep hab hne hev hp' ht'
    · -- Case 2: f₀ = 2, f₁ = 2
      have hf0_eq2 : mult E e₀ = 2 := by omega
      have hf1_eq2 : mult E e₁ = 2 := by omega
      by_cases hf2_ge2 : 2 ≤ mult E e₂
      · -- Case 2.1: f₀ = f₁ = f₂ = 2; pick 3 of {e₀,e₁,e₂,e₃,e₄} with same parity!
        -- Helper: given u, v, w pairwise distinct same-parity in {e₀..e₄} with u ∈ {e₀,e₁,e₂}:
        -- if v or w has mult ≥ 2 use Lemma 14; else pick another from {e₀,e₁,e₂} \ {u} and use Lemma 15!
        have tri : ∀ u v w : ℤ, u ≠ v → u ≠ w → v ≠ w → Even (u - v) → Even (u - w) →
            (u = e₀ ∨ u = e₁ ∨ u = e₂) →
            (v = e₀ ∨ v = e₁ ∨ v = e₂ ∨ v = e₃ ∨ v = e₄) →
            (w = e₀ ∨ w = e₁ ∨ w = e₂ ∨ w = e₃ ∨ w = e₄) →
            Mixable 2 (fun i => (E i : ℚ)) := by
          intro u v w huv huw hvw hevuv hevuw hu hv hw
          have hfu : 2 ≤ mult E u := by rcases hu with rfl | rfl | rfl <;> omega
          have hfv1 : 1 ≤ mult E v := by rcases hv with rfl | rfl | rfl | rfl | rfl <;> omega
          have hfw1 : 1 ≤ mult E w := by rcases hw with rfl | rfl | rfl | rfl | rfl <;> omega
          by_cases hfv2 : 2 ≤ mult E v
          · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
              step_lemma14 hpinc huv huw hvw hevuw (even_sub_trans (even_sub_symm hevuv) hevuw) hfu hfv2 hfw1
            exact hstep hab hne hev hp' ht'
          · by_cases hfw2 : 2 ≤ mult E w
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma14 hpinc huw huv hvw.symm hevuv (even_sub_trans (even_sub_symm hevuw) hevuv) hfu hfw2 hfv1
              exact hstep hab hne hev hp' ht'
            · -- Both v, w have mult = 1, so v, w ∉ {e₀, e₁, e₂}! Pick z ∈ {e₀, e₁, e₂} \ {u}!
              have hv012 : v ≠ e₀ ∧ v ≠ e₁ ∧ v ≠ e₂ := ⟨by rintro rfl; omega, by rintro rfl; omega, by rintro rfl; omega⟩
              have hw012 : w ≠ e₀ ∧ w ≠ e₁ ∧ w ≠ e₂ := ⟨by rintro rfl; omega, by rintro rfl; omega, by rintro rfl; omega⟩
              obtain ⟨z, hzu, hzv, hzw, hfz⟩ : ∃ z, z ≠ u ∧ z ≠ v ∧ z ≠ w ∧ 2 ≤ mult E z := by
                rcases hu with rfl | rfl | rfl
                · exact ⟨e₁, h01.symm, hv012.2.1.symm, hw012.2.1.symm, by omega⟩
                · exact ⟨e₀, h01, hv012.1.symm, hw012.1.symm, by omega⟩
                · exact ⟨e₀, h02, hv012.1.symm, hw012.1.symm, by omega⟩
              obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma15 hpinc huv huw hvw hzu hzv hzw hevuv hevuw hfu hfv1 hfw1 hfz
              exact hstep hab hne hev hp' ht'
        -- Among e₀, e₁, e₂, e₃, e₄, at least 3 share parity, and at least one of those 3 is in {e₀, e₁, e₂}!
        by_cases h01e : Even (e₀ - e₁)
        · by_cases h02e : Even (e₀ - e₂)
          · exact tri e₀ e₁ e₂ h01 h02 h12 h01e h02e (Or.inl rfl) (by simp) (by simp)
          · by_cases h03e : Even (e₀ - e₃)
            · exact tri e₀ e₁ e₃ h01 h03 h13 h01e h03e (Or.inl rfl) (by simp) (by simp)
            · by_cases h04e : Even (e₀ - e₄)
              · exact tri e₀ e₁ e₄ h01 h04 h14 h01e h04e (Or.inl rfl) (by simp) (by simp)
              · exact tri e₂ e₃ e₄ h23 h24 h34 (even_sub_of_not_even_sub h02e h03e)
                  (even_sub_of_not_even_sub h02e h04e) (Or.inr (Or.inr rfl)) (by simp) (by simp)
        · by_cases h02e : Even (e₀ - e₂)
          · by_cases h03e : Even (e₀ - e₃)
            · exact tri e₀ e₂ e₃ h02 h03 h23 h02e h03e (Or.inl rfl) (by simp) (by simp)
            · by_cases h04e : Even (e₀ - e₄)
              · exact tri e₀ e₂ e₄ h02 h04 h24 h02e h04e (Or.inl rfl) (by simp) (by simp)
              · exact tri e₁ e₃ e₄ h13 h14 h34 (even_sub_of_not_even_sub h01e h03e)
                  (even_sub_of_not_even_sub h01e h04e) (Or.inr (Or.inl rfl)) (by simp) (by simp)
          · have h12e := even_sub_of_not_even_sub h01e h02e
            by_cases h03e : Even (e₀ - e₃)
            · by_cases h04e : Even (e₀ - e₄)
              · exact tri e₀ e₃ e₄ h03 h04 h34 h03e h04e (Or.inl rfl) (by simp) (by simp)
              · exact tri e₁ e₂ e₄ h12 h14 h24 h12e (even_sub_of_not_even_sub h01e h04e)
                  (Or.inr (Or.inl rfl)) (by simp) (by simp)
            · exact tri e₁ e₂ e₃ h12 h13 h23 h12e (even_sub_of_not_even_sub h01e h03e)
                (Or.inr (Or.inl rfl)) (by simp) (by simp)
      · -- Case 2.2 & 2.3: f₀ = f₁ = 2, f₂ = ... = 1 (all values other than e₀, e₁ are singletons!)
        have hsing : ∀ v ∈ vals E, v ≠ e₀ → v ≠ e₁ → mult E v = 1 := by
          intro v hv hv0 hv1
          have hvm := (hm v).mpr hv
          simp only [List.mem_cons] at hvm
          have hle : mult E v ≤ mult E e₂ := by
            rcases hvm with rfl | rfl | rfl | hr
            · exact absurd rfl hv0
            · exact absurd rfl hv1
            · exact le_rfl
            · exact hp.2.2.1 v hr
          have hpos := (mult_pos_iff E v).mpr hv
          omega
        by_cases h01e : Even (e₀ - e₁)
        · -- Case 2.3: e₀, e₁ have SAME parity!
          by_cases hex : ∃ j : Fin n, E j ≠ e₀ ∧ E j ≠ e₁ ∧ Even (e₀ - E j)
          · obtain ⟨j, hj0, hj1, hjev⟩ := hex
            have hj1' : Even (e₁ - E j) := even_sub_trans (even_sub_symm h01e) hjev
            obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
              step_lemma14 hpinc h01 hj0.symm hj1.symm hjev hj1' (by omega) (by omega)
                (by have := (mult_pos_iff E (E j)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ j)); omega)
            exact hstep hab hne hev hp' ht'
          · -- ALL n - 4 other indices have opposite parity to e₀, e₁ (hence same parity as each other!)
            -- and ALL of them are singletons (pairwise distinct values)!
            push Not at hex
            obtain ⟨Ssafe, hSsafe5, hsafe⟩ := exists_five_safe_indices hn hpinc
            let B01 : Finset (Fin n) := Finset.univ.filter (fun i => E i = e₀ ∨ E i = e₁)
            have hB01_card : B01.card = 4 := by
              have hsplit : B01 = (Finset.univ.filter fun i => E i = e₀) ∪
                  (Finset.univ.filter fun i => E i = e₁) := by
                ext i; simp [B01]
              rw [hsplit, Finset.card_union_of_disjoint]
              · exact (by omega : mult E e₀ + mult E e₁ = 4)
              · rw [Finset.disjoint_left]; intro i hi0 hi1
                exact h01 ((Finset.mem_filter.mp hi0).2.symm.trans (Finset.mem_filter.mp hi1).2)
            have hgood_nonempty : (Ssafe \ B01).Nonempty := by
              rw [← Finset.card_pos]
              have h1 := Finset.card_sdiff_add_card_inter Ssafe B01
              have h2 : (Ssafe ∩ B01).card ≤ B01.card := Finset.card_le_card Finset.inter_subset_right
              omega
            obtain ⟨a, ha⟩ := hgood_nonempty
            have haS : a ∈ Ssafe := (Finset.mem_sdiff.mp ha).1
            have haNot : E a ≠ e₀ ∧ E a ≠ e₁ := by
              have h := (Finset.mem_sdiff.mp ha).2
              simp only [B01, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h
              exact h
            have hother_card : 2 ≤ (Finset.univ \ B01).card := by
              rw [Finset.card_sdiff_of_subset (Finset.subset_univ B01), Finset.card_univ,
                Fintype.card_fin, hB01_card]
              omega
            have hb_nonempty : ((Finset.univ \ B01).erase a).Nonempty := by
              rw [← Finset.card_pos, Finset.card_erase_of_mem (by simp [B01, haNot.1, haNot.2])]
              omega
            obtain ⟨b, hb⟩ := hb_nonempty
            have hba : b ≠ a := (Finset.mem_erase.mp hb).1
            have hbNot : E b ≠ e₀ ∧ E b ≠ e₁ := by
              have h := (Finset.mem_sdiff.mp (Finset.mem_erase.mp hb).2).2
              simp only [B01, Finset.mem_filter, Finset.mem_univ, true_and, not_or] at h
              exact h
            have hneab : E a ≠ E b := by
              intro heq
              have hm1 : mult E (E a) = 1 :=
                hsing (E a) (Finset.mem_image_of_mem E (Finset.mem_univ a)) haNot.1 haNot.2
              have hsub : ({a, b} : Finset (Fin n)) ⊆ Finset.univ.filter (fun i => E i = E a) := by
                intro i hi; simp only [Finset.mem_insert, Finset.mem_singleton] at hi
                rcases hi with rfl | rfl <;> simp [heq]
              have h2 := Finset.card_le_card hsub
              rw [Finset.card_pair hba.symm] at h2
              change 2 ≤ mult E (E a) at h2
              omega
            have hevab : Even (E a - E b) :=
              even_sub_of_not_even_sub (hex a haNot.1 haNot.2) (hex b hbNot.1 hbNot.2)
            have hp' := hsafe a haS b hba.symm hneab hevab
            have ht' : HasTwoNonSingletons (intMix E a b) := by
              refine ⟨e₀, e₁, h01, ?_, ?_⟩
              · by_cases hm0 : (E a + E b) / 2 = e₀
                · rw [← hm0, mult_intMix_mid E hba.symm hneab hevab]; omega
                · rw [mult_intMix_other E haNot.1.symm hbNot.1.symm (Ne.symm hm0)]; omega
              · by_cases hm1 : (E a + E b) / 2 = e₁
                · rw [← hm1, mult_intMix_mid E hba.symm hneab hevab]; omega
                · rw [mult_intMix_other E haNot.2.symm hbNot.2.symm (Ne.symm hm1)]; omega
            exact hstep hba.symm hneab hevab hp' ht'
        · -- Case 2.2: e₀, e₁ have OPPOSITE parities; among e₂, e₃, e₄ two share parity with e₀ or e₁!
          by_cases h02e : Even (e₀ - e₂)
          · by_cases h03e : Even (e₀ - e₃)
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma15 hpinc h02 h03 h23 h01.symm h12 h13 h02e h03e (by omega) hf2_pos hf3_pos (by omega)
              exact hstep hab hne hev hp' ht'
            · by_cases h04e : Even (e₀ - e₄)
              · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                  step_lemma15 hpinc h02 h04 h24 h01.symm h12 h14 h02e h04e (by omega) hf2_pos hf4_pos (by omega)
                exact hstep hab hne hev hp' ht'
              · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                  step_lemma15 hpinc h13 h14 h34 h01 h03 h04
                    (even_sub_of_not_even_sub h01e h03e) (even_sub_of_not_even_sub h01e h04e)
                    (by omega) hf3_pos hf4_pos (by omega)
                exact hstep hab hne hev hp' ht'
          · by_cases h03e : Even (e₀ - e₃)
            · by_cases h04e : Even (e₀ - e₄)
              · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                  step_lemma15 hpinc h03 h04 h34 h01.symm h13 h14 h03e h04e (by omega) hf3_pos hf4_pos (by omega)
                exact hstep hab hne hev hp' ht'
              · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                  step_lemma15 hpinc h12 h14 h24 h01 h02 h04
                    (even_sub_of_not_even_sub h01e h02e) (even_sub_of_not_even_sub h01e h04e)
                    (by omega) hf2_pos hf4_pos (by omega)
                exact hstep hab hne hev hp' ht'
            · obtain ⟨a, b, hab, hne, hev, hp', ht'⟩ :=
                step_lemma15 hpinc h12 h13 h23 h01 h02 h03
                  (even_sub_of_not_even_sub h01e h02e) (even_sub_of_not_even_sub h01e h03e)
                  (by omega) hf2_pos hf3_pos (by omega)
              exact hstep hab hne hev hp' ht'


private lemma mixable_of_inv_ge7 {n : ℕ} (hn : 7 ≤ n) :
    ∀ (M : ℕ) (E : Fin n → ℤ), psi E ≤ M → ∑ i, E i = 0 → PIncong n E →
      HasTwoNonSingletons E → Mixable 2 (fun i => (E i : ℚ)) := by
  intro M
  induction M with
  | zero =>
    intro E hpsi _ _ _
    refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have h0 : ∀ k : Fin n, E k = 0 := fun k => by
      have hk : (E k * E k).natAbs = 0 := by
        have hle : (E k * E k).natAbs ≤ ∑ i : Fin n, (E i * E i).natAbs :=
          Finset.single_le_sum (f := fun i : Fin n => (E i * E i).natAbs)
            (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        change psi E ≤ 0 at hpsi
        unfold psi at hpsi
        omega
      exact mul_self_eq_zero.mp (Int.natAbs_eq_zero.mp hk)
    dsimp only; rw [h0 i, h0 j]
  | succ M ih =>
    intro E hpsi hsum hpinc htwo
    by_cases hcard2 : (vals E).card ≤ 2
    · exact mixable_of_card_vals_le_two (by omega) E hsum hpinc hcard2
    have hstep : ∀ {a b : Fin n}, a ≠ b → E a ≠ E b → Even (E a - E b) →
        PIncong n (intMix E a b) → HasTwoNonSingletons (intMix E a b) →
        Mixable 2 (fun i => (E i : ℚ)) := fun {a b} hab hne hev hp' ht' =>
      mixable_of_intMix hab hev (ih (intMix E a b)
        (Nat.le_of_lt_succ ((intMix_psi_lt E hab hne hev).trans_le hpsi))
        (by rw [intMix_sum E hab hev, hsum]) hp' ht')
    obtain ⟨L, hnodup, hlen, hmem, hpair, hlsum⟩ := sorted_vals E
    rcases (show L.length = 3 ∨ L.length = 4 ∨ 5 ≤ L.length by omega) with h3 | h4 | h5
    · exact step_ge7_card3 hn hsum hpinc htwo hstep L hnodup hmem hpair hlsum h3
    · exact step_ge7_card4 hn hsum hpinc htwo hstep L hnodup hmem hpair hlsum h4
    · exact step_ge7_card5 hn hsum hpinc htwo hstep L hnodup hmem hpair hlsum h5

/-- Helper for Case 2 of converting `Č` to Invariant (I) (`n ≥ 7`): one doubleton `val`, all other
`n - 2` entries are pairwise distinct singletons of the SAME parity. -/
private lemma to_inv_ge7_one_doubleton {n : ℕ} (hn : 7 ≤ n) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (val : ℤ) (hval2 : mult E val = 2)
    (hsing : ∀ i j : Fin n, E i ≠ val → E j ≠ val → i ≠ j → E i ≠ E j)
    (hpar : ∀ i j : Fin n, E i ≠ val → E j ≠ val → Even (E i - E j)) :
    Mixable 2 (fun i => (E i : ℚ)) := by
  obtain ⟨Ssafe, hSsafe5, hsafe⟩ := exists_five_safe_indices hn hpinc
  let Bval := Finset.univ.filter fun i : Fin n => E i = val
  have hBcard : Bval.card = 2 := hval2
  have hcard3 : 3 ≤ (Ssafe \ Bval).card := by
    have h1 := Finset.card_sdiff_add_card_inter Ssafe Bval
    have h2 : (Ssafe ∩ Bval).card ≤ Bval.card := Finset.card_le_card Finset.inter_subset_right
    omega
  obtain ⟨T3, hT3sub, hT3card⟩ := Finset.exists_subset_card_eq hcard3
  obtain ⟨i₁, i₂, i₃, h12, h13, h23, hT3eq⟩ := Finset.card_eq_three.mp hT3card
  have hmem1 : i₁ ∈ Ssafe \ Bval := hT3sub (by rw [hT3eq]; simp)
  have hmem2 : i₂ ∈ Ssafe \ Bval := hT3sub (by rw [hT3eq]; simp)
  have hmem3 : i₃ ∈ Ssafe \ Bval := hT3sub (by rw [hT3eq]; simp)
  have hi1S : i₁ ∈ Ssafe := (Finset.mem_sdiff.mp hmem1).1
  have hne1 : E i₁ ≠ val := by simpa [Bval] using (Finset.mem_sdiff.mp hmem1).2
  have hne2 : E i₂ ≠ val := by simpa [Bval] using (Finset.mem_sdiff.mp hmem2).2
  have hne3 : E i₃ ≠ val := by simpa [Bval] using (Finset.mem_sdiff.mp hmem3).2
  have hE12 : E i₁ ≠ E i₂ := hsing i₁ i₂ hne1 hne2 h12
  have hE13 : E i₁ ≠ E i₃ := hsing i₁ i₃ hne1 hne3 h13
  have hE23 : E i₂ ≠ E i₃ := hsing i₂ i₃ hne2 hne3 h23
  have hev12 : Even (E i₁ - E i₂) := hpar i₁ i₂ hne1 hne2
  have hev13 : Even (E i₁ - E i₃) := hpar i₁ i₃ hne1 hne3
  have finish : ∀ j : Fin n, i₁ ≠ j → E j ≠ val → E i₁ ≠ E j → Even (E i₁ - E j) →
      (E i₁ + E j) / 2 ≠ val → Mixable 2 (fun i => (E i : ℚ)) := by
    intro j hij hnej hEij hevij hmid
    have hp' := hsafe i₁ hi1S j hij hEij hevij
    have ht' : HasTwoNonSingletons (intMix E i₁ j) := by
      refine ⟨val, (E i₁ + E j) / 2, hmid.symm, ?_, ?_⟩
      · rw [mult_intMix_other E hne1.symm hnej.symm hmid.symm]; omega
      · rw [mult_intMix_mid E hij hEij hevij]; omega
    exact mixable_of_intMix hij hevij
      (mixable_of_inv_ge7 hn (psi (intMix E i₁ j)) (intMix E i₁ j) le_rfl
        (by rw [intMix_sum E hij hevij, hsum]) hp' ht')
  by_cases hm2 : (E i₁ + E i₂) / 2 ≠ val
  · exact finish i₂ h12 hne2 hE12 hev12 hm2
  · push Not at hm2
    have hm3 : (E i₁ + E i₃) / 2 ≠ val := by
      have ha := two_mul_mid hev12; have hb := two_mul_mid hev13; omega
    exact finish i₃ h13 hne3 hE13 hev13 hm3

/-- Initial conversion for `n ≥ 7`: from an all-even zero-sum `p̄`-incongruent vector `E` to `Mixable 2 E`. -/
private lemma mixable_of_even_ge7 {n : ℕ} (hn : 7 ≤ n) (E : Fin n → ℤ)
    (hsum : ∑ i, E i = 0) (hpinc : PIncong n E) (heven : ∀ i, Even (E i))
    (hnc : ∃ i j : Fin n, E i ≠ E j) :
    Mixable 2 (fun i => (E i : ℚ)) := by
  by_cases htwo : HasTwoNonSingletons E
  · exact mixable_of_inv_ge7 hn (psi E) E le_rfl hsum hpinc htwo
  by_cases hone : ∃ val : ℤ, 2 ≤ mult E val
  · obtain ⟨val, hval⟩ := hone
    by_cases hge3 : 3 ≤ mult E val
    · -- Case 1: one non-singleton of multiplicity ≥ 3!
      obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E val)
      have hb_ex : ∃ b : Fin n, E b ≠ val := by
        obtain ⟨i, j, hij⟩ := hnc
        by_cases hi : E i = val
        · exact ⟨j, fun h => hij (hi.trans h.symm)⟩
        · exact ⟨i, hi⟩
      obtain ⟨b, hb⟩ := hb_ex
      have hab : a ≠ b := fun h => hb (h ▸ ha)
      have hneab : E a ≠ E b := by rw [ha]; exact hb.symm
      have hevab : Even (E a - E b) := (even_sub_iff _ _).mpr ⟨fun _ => heven b, fun _ => heven a⟩
      have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
      have ht' : HasTwoNonSingletons (intMix E a b) := by
        refine ⟨val, (E a + E b) / 2, ?_, ?_, ?_⟩
        · have := mid_ne_left hneab hevab; rw [← ha]; exact this.symm
        · rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
        · rw [mult_intMix_mid E hab hneab hevab]; omega
      exact mixable_of_intMix hab hevab
        (mixable_of_inv_ge7 hn (psi (intMix E a b)) (intMix E a b) le_rfl
          (by rw [intMix_sum E hab hevab, hsum]) hp' ht')
    · -- Case 2: unique non-singleton `val` has multiplicity = 2!
      have hval2 : mult E val = 2 := by omega
      have hsing : ∀ i j : Fin n, E i ≠ val → E j ≠ val → i ≠ j → E i ≠ E j := by
        intro i j hi hj hij heq
        apply htwo
        refine ⟨val, E i, hi.symm, by omega, ?_⟩
        have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k => E k = E i) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [heq]
        have := Finset.card_le_card hsub
        rw [Finset.card_pair hij] at this
        exact this
      exact to_inv_ge7_one_doubleton hn E hsum hpinc val hval2 hsing
        (fun i j _ _ => (even_sub_iff _ _).mpr ⟨fun _ => heven j, fun _ => heven i⟩)
  · -- Case 3: all n entries are pairwise distinct!
    push Not at hone
    have hinj : Function.Injective E := by
      intro i j heq
      by_contra hij
      have hsub : ({i, j} : Finset (Fin n)) ⊆ Finset.univ.filter (fun k => E k = E i) := by
        intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
        rcases hk with rfl | rfl <;> simp [heq]
      have h2 := Finset.card_le_card hsub
      rw [Finset.card_pair hij] at h2
      have hlt := hone (E i)
      change 2 ≤ mult E (E i) at h2
      omega
    obtain ⟨Ssafe, hSsafe5, hsafe⟩ := exists_five_safe_indices hn hpinc
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < Ssafe.card)
    have herase_ne : (Finset.univ.erase a : Finset (Fin n)).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem (Finset.mem_univ a),
        Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨b, hbmem, hbmin⟩ := Finset.exists_min_image (Finset.univ.erase a)
      (fun j => (E j - E a).natAbs) herase_ne
    have hba : b ≠ a := (Finset.mem_erase.mp hbmem).1
    have hneab : E a ≠ E b := fun h => hba.symm (hinj h)
    have hevab : Even (E a - E b) := (even_sub_iff _ _).mpr ⟨fun _ => heven b, fun _ => heven a⟩
    set val := (E a + E b) / 2
    have hval_fresh : ∀ k : Fin n, E k ≠ val := by
      intro k hk
      have hka : k ≠ a := fun h => mid_ne_left hneab hevab (hk.symm.trans (h ▸ rfl))
      have hle := hbmin k (Finset.mem_erase.mpr ⟨hka, Finset.mem_univ k⟩)
      have hm := two_mul_mid hevab
      have h1 : E b - E a = 2 * (E k - E a) := by omega
      have h2 : (E b - E a).natAbs = 2 * (E k - E a).natAbs := by
        rw [h1, Int.natAbs_mul]; simp
      have hpos : 0 < (E k - E a).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun h => hka (hinj h)))
      omega
    have hmult_val : mult (intMix E a b) val = 2 := by
      have hmid := mult_intMix_mid E hba.symm hneab hevab
      have h0 : mult E val = 0 := by
        unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
        intro k _; exact hval_fresh k
      change mult (intMix E a b) val = mult E val + 2 at hmid
      omega
    have hp' := hsafe a haS b hba.symm hneab hevab
    have hsing' : ∀ i j : Fin n, intMix E a b i ≠ val → intMix E a b j ≠ val → i ≠ j →
        intMix E a b i ≠ intMix E a b j := by
      intro i j hi hj hij
      have hia : ¬ (i = a ∨ i = b) := fun h => hi (by simp [intMix, h, val])
      have hjb : ¬ (j = a ∨ j = b) := fun h => hj (by simp [intMix, h, val])
      simp only [intMix, hia, hjb, ↓reduceIte]
      exact fun h => hij (hinj h)
    have hpar' : ∀ i j : Fin n, intMix E a b i ≠ val → intMix E a b j ≠ val →
        Even (intMix E a b i - intMix E a b j) := by
      intro i j hi hj
      have hia : ¬ (i = a ∨ i = b) := fun h => hi (by simp [intMix, h, val])
      have hjb : ¬ (j = a ∨ j = b) := fun h => hj (by simp [intMix, h, val])
      simp only [intMix, hia, hjb, ↓reduceIte]
      exact (even_sub_iff _ _).mpr ⟨fun _ => heven j, fun _ => heven i⟩
    exact mixable_of_intMix hba.symm hevab
      (to_inv_ge7_one_doubleton hn (intMix E a b)
        (by rw [intMix_sum E hba.symm hevab, hsum]) hp' val hmult_val hsing' hpar')

/-! ### Part 6: Proof for `n = 5` and `n = 6` (direct strong induction under `NonBlocking`) -/

/-- Helper for `n = 5` or `n = 6` (single odd prime `p`): among any `3` indices, at least one
index `a` is safe with EVERY other index `b ≠ a`! -/
private lemma exists_safe_in_three_of_single_odd_prime {n p : ℕ} (hn : 5 ≤ n)
    (hp : p.Prime) (hp2 : p ≠ 2) (hpn : p ∣ n)
    (honly : ∀ q : ℕ, q.Prime → q ≠ 2 → q ∣ n → q = p)
    {E : Fin n → ℤ} (hpinc : PIncong n E)
    {S : Finset (Fin n)} (hS : 3 ≤ S.card) :
    ∃ a ∈ S, ∀ b : Fin n, a ≠ b → Even (E a - E b) → PIncong n (intMix E a b) := by
  by_cases hex : ∃ a₀ b₀ : Fin n, a₀ ≠ b₀ ∧ Even (E a₀ - E b₀) ∧
      ∀ i j : Fin n, (p : ℤ) ∣ intMix E a₀ b₀ i - intMix E a₀ b₀ j
  · obtain ⟨a₀, b₀, hab₀, hev₀, hcong₀⟩ := hex
    have hpos : 0 < (S \ {a₀, b₀}).card := by
      have h1 := Finset.card_sdiff_add_card_inter S {a₀, b₀}
      have h2 : (S ∩ {a₀, b₀}).card ≤ ({a₀, b₀} : Finset (Fin n)).card :=
        Finset.card_le_card Finset.inter_subset_right
      have h3 := Finset.card_le_two (a := a₀) (b := b₀)
      omega
    obtain ⟨a, ha⟩ := Finset.card_pos.mp hpos
    have haS : a ∈ S := (Finset.mem_sdiff.mp ha).1
    have haNot : a ∉ ({a₀, b₀} : Finset (Fin n)) := (Finset.mem_sdiff.mp ha).2
    refine ⟨a, haS, fun b hab _ q hq hq2 hqn => ?_⟩
    have hqp : q = p := honly q hq hq2 hqn
    subst hqp
    have hne : ({a₀, b₀} : Finset (Fin n)) ≠ {a, b} := fun heq => haNot (by rw [heq]; simp)
    exact unsafe_pair_unique hn hp hp2 hpn hpinc hab₀ hab hne hev₀ hcong₀
  · push Not at hex
    obtain ⟨a, haS⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    refine ⟨a, haS, fun b hab hev q hq hq2 hqn => ?_⟩
    have hqp : q = p := honly q hq hq2 hqn
    subst hqp
    exact hex a b hab hev

private lemma odd_prime_dvd_5 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq5 : q ∣ 5) : q = 5 := by
  have := (Nat.dvd_prime (by decide : Nat.Prime 5)).mp hq5
  rcases this with rfl | rfl
  · exact absurd hq.ne_one (by simp)
  · rfl

private lemma odd_prime_dvd_6 {q : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (hq6 : q ∣ 6) : q = 3 := by
  have hle : q ≤ 6 := Nat.le_of_dvd (by omega) hq6
  have h2 := hq.two_le
  rcases (show q = 2 ∨ q = 3 ∨ q = 4 ∨ q = 5 ∨ q = 6 by omega) with rfl | rfl | rfl | rfl | rfl
  · exact absurd rfl hq2
  · rfl
  · exact absurd hq (by decide)
  · exact absurd hq6 (by decide)
  · exact absurd hq (by decide)

/-- Helper: if every value in `E'` has multiplicity `< n - 2`, then `NonBlocking n E'` holds vacuously. -/
private lemma nonBlocking_of_mult_lt {n : ℕ} {E : Fin n → ℤ} (h : ∀ v : ℤ, mult E v < n - 2) :
    NonBlocking n E :=
  fun a ha => absurd ha (h a).ne

private lemma step_5_card3 {E : Fin 5 → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong 5 E) (hnb : NonBlocking 5 E)
    (hstep : ∀ {a b : Fin 5}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 5 (intMix E a b) → NonBlocking 5 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = 5)
    (h3 : L.length = 3) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h3, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2
    have h12 : e₁ ≠ e₂ := hnd.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2 e₂ rfl
    have hf2_pos : 1 ≤ mult E e₂ := by
      have := (mult_pos_iff E e₂).mpr ((hm e₂).mp (by simp)); omega
    have hall_m : ∀ w : ℤ, w ≠ e₀ → w ≠ e₁ → w ≠ e₂ → mult E w = 0 := fun w hw0 hw1 hw2 => by
      by_contra hne0
      have := (hm w).mpr ((mult_pos_iff E w).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      tauto
    by_cases hf0_3 : mult E e₀ = 3
    · -- (3, 1, 1): by NonBlocking 5 E, some e_a in {e₁, e₂} matches e₀ in parity
      obtain ⟨i, hi_ne, hi_ev⟩ := hnb e₀ hf0_3
      have hmix311 : ∀ ea eb : ℤ, e₀ ≠ ea → e₀ ≠ eb → ea ≠ eb →
          mult E ea = 1 → mult E eb = 1 → Even (e₀ - ea) →
          (∀ w, w ≠ e₀ → w ≠ ea → w ≠ eb → mult E w = 0) →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro ea eb h0a h0b hab' hfa hfb hev0a hoth
        obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
        have hab : a ≠ b := fun h => h0a (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact h0a
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev0a
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
        by_cases hmb : (E a + E b) / 2 = eb
        · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
            refine card_vals_intMix_le_two_of E (x := e₀) (y := eb) fun w hw => ?_
            by_cases hw0 : w = e₀; · exact Or.inl hw0
            by_cases hwb : w = eb; · exact Or.inr hwb
            by_cases hwa : w = ea
            · subst hwa; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw; omega
            · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hwa)
                (by rw [hmb]; exact hwb)] at hw
              have := hoth w hw0 hwa hwb; omega
          exact mixable_of_intMix hab hevab
            (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
        · have hnb' : NonBlocking 5 (intMix E a b) := by
            refine nonBlocking_of_mult_lt fun w => ?_
            by_cases hw0 : w = e₀
            · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
            by_cases hwa : w = ea
            · subst hwa; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
            by_cases hwm : w = (E a + E b) / 2
            · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
              have : mult E ((E a + E b) / 2) = 0 :=
                hoth _ (by rw [← ha]; exact mid_ne_left hneab hevab)
                  (by rw [← hb]; exact mid_ne_right hneab hevab) hmb
              omega
            · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hwa) hwm]
              by_cases hwb : w = eb
              · subst hwb; omega
              · have := hoth w hw0 hwa hwb; omega
          exact hstep hab hneab hevab hp' hnb'
      have him := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at him
      rcases him with h | h | h
      · exact absurd h hi_ne
      · exact hmix311 e₁ e₂ h01 h02 h12 (by omega) (by omega) (even_sub_symm (h ▸ hi_ev)) hall_m
      · exact hmix311 e₂ e₁ h02 h01 h12.symm (by omega) (by omega) (even_sub_symm (h ▸ hi_ev))
          (fun w h0 h2 h1 => hall_m w h0 h1 h2)
    · -- (2, 2, 1)!
      have hf0_2 : mult E e₀ = 2 := by omega
      have hf1_2 : mult E e₁ = 2 := by omega
      have hf2_1 : mult E e₂ = 1 := by omega
      by_cases h01e : Even (e₀ - e₁)
      · by_cases hmid2 : (e₀ + e₁) / 2 = e₂
        · -- e₀ + e₁ = 2 e₂, sum = 2 e₀ + 2 e₁ + e₂ = 5 e₂ = 0 ⇒ e₂ = 0, e₁ = -e₀!
          have h2m := two_mul_mid h01e
          have hEsum : (2 : ℤ) * e₀ + 2 * e₁ + e₂ = 0 := by
            have h := sum_eq_sum_mult E
            have hvs : vals E = {e₀, e₁, e₂} := by ext x; rw [← hm x]; simp
            rw [hsum, hvs, Finset.sum_insert (by simp [h01, h02]),
              Finset.sum_insert (by simp [h12]), Finset.sum_singleton, hf0_2, hf1_2, hf2_1] at h
            push_cast at h
            linarith
          have he2_0 : e₂ = 0 := by omega
          have he1_neg : e₁ = -e₀ := by omega
          refine mixable_of_paired_zero E e₀
            (Finset.univ.filter fun i => E i = e₀) (Finset.univ.filter fun i => E i = e₁)
            (by rw [Finset.disjoint_left]; intro i hi0 hi1
                exact h01 ((Finset.mem_filter.mp hi0).2.symm.trans (Finset.mem_filter.mp hi1).2))
            (by omega : mult E e₀ = mult E e₁)
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun i hi => by rw [(Finset.mem_filter.mp hi).2, he1_neg])
            (fun i hi0 hi1 => by
              have hi := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi0 hi1
              rcases hi with h | h | h
              · exact absurd h hi0
              · exact absurd h hi1
              · rw [h, he2_0])
        · obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
          have hab : a ≠ b := fun h => h01 (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact h01
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact h01e
          have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
          have hnb' : NonBlocking 5 (intMix E a b) := by
            refine nonBlocking_of_mult_lt fun w => ?_
            by_cases hw0 : w = e₀
            · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
            by_cases hw1 : w = e₁
            · subst hw1; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
            by_cases hwm : w = (E a + E b) / 2
            · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
              have : mult E ((E a + E b) / 2) = 0 :=
                hall_m _ (by rw [← ha]; exact mid_ne_left hneab hevab)
                  (by rw [← hb]; exact mid_ne_right hneab hevab) (by rw [ha, hb]; exact hmid2)
              omega
            · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hw1) hwm]
              by_cases hw2 : w = e₂
              · subst hw2; omega
              · have := hall_m w hw0 hw1 hw2; omega
          exact hstep hab hneab hevab hp' hnb'
      · -- e₀, e₁ opposite parity ⇒ e₂ matches one of e₀, e₁
        have hmix221 : ∀ ea eb : ℤ, ea ≠ eb → ea ≠ e₂ → eb ≠ e₂ →
            mult E ea = 2 → mult E eb = 2 → Even (ea - e₂) →
            (∀ w, w ≠ ea → w ≠ eb → w ≠ e₂ → mult E w = 0) →
            Mixable 2 (fun i => (E i : ℚ)) := by
          intro ea eb hab' ha2 hb2 hfa hfb heva2 hoth
          obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
          have hab : a ≠ b := fun h => ha2 (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact ha2
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact heva2
          have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
          by_cases hmb : (E a + E b) / 2 = eb
          · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
              refine card_vals_intMix_le_two_of E (x := ea) (y := eb) fun w hw => ?_
              by_cases hwa : w = ea; · exact Or.inl hwa
              by_cases hwb : w = eb; · exact Or.inr hwb
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw; omega
              · rw [mult_intMix_other E (by rw [ha]; exact hwa) (by rw [hb]; exact hw2)
                  (by rw [hmb]; exact hwb)] at hw
                have := hoth w hwa hwb hw2; omega
            exact mixable_of_intMix hab hevab
              (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
          · have hnb' : NonBlocking 5 (intMix E a b) := by
              refine nonBlocking_of_mult_lt fun w => ?_
              by_cases hwa : w = ea
              · subst hwa; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
              by_cases hwm : w = (E a + E b) / 2
              · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
                have : mult E ((E a + E b) / 2) = 0 :=
                  hoth _ (by rw [← ha]; exact mid_ne_left hneab hevab) hmb
                    (by rw [← hb]; exact mid_ne_right hneab hevab)
                omega
              · rw [mult_intMix_other E (by rw [ha]; exact hwa) (by rw [hb]; exact hw2) hwm]
                by_cases hwb : w = eb
                · subst hwb; omega
                · have := hoth w hwa hwb hw2; omega
            exact hstep hab hneab hevab hp' hnb'
        by_cases h02e : Even (e₀ - e₂)
        · exact hmix221 e₀ e₁ h01 h02 h12 hf0_2 hf1_2 h02e hall_m
        · exact hmix221 e₁ e₀ h01.symm h12 h02 hf1_2 hf0_2
            (even_sub_of_not_even_sub h01e h02e) (fun w h1 h0 h2 => hall_m w h0 h1 h2)

private lemma step_5_card4 {E : Fin 5 → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong 5 E) (_hnb : NonBlocking 5 E)
    (hstep : ∀ {a b : Fin 5}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 5 (intMix E a b) → NonBlocking 5 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = 5)
    (h4 : L.length = 4) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h4, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂, e₃], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2.1
    have h03 : e₀ ≠ e₃ := hnd.1.2.2
    have h12 : e₁ ≠ e₂ := hnd.2.1.1
    have h13 : e₁ ≠ e₃ := hnd.2.1.2
    have h23 : e₂ ≠ e₃ := hnd.2.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2.1 e₂ (Or.inl rfl)
    have hf23 : mult E e₃ ≤ mult E e₂ := hp.2.2 e₃ rfl
    have hf3_pos : 1 ≤ mult E e₃ := by
      have := (mult_pos_iff E e₃).mpr ((hm e₃).mp (by simp)); omega
    have hf0_2 : mult E e₀ = 2 := by omega
    have hf1_1 : mult E e₁ = 1 := by omega
    have hf2_1 : mult E e₂ = 1 := by omega
    have hf3_1 : mult E e₃ = 1 := by omega
    have hall_m : ∀ w : ℤ, w ≠ e₀ → w ≠ e₁ → w ≠ e₂ → w ≠ e₃ → mult E w = 0 := fun w h0 h1 h2 h3 => by
      by_contra hne0
      have := (hm w).mpr ((mult_pos_iff E w).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this
      tauto
    -- Helper: mix e₀ with u (mult 1, same parity as e₀), knowing v, w are the other two singletons
    -- and if mid = x then some remaining value in E' has the same parity as x!
    have mix_e0_with : ∀ u v w : ℤ, e₀ ≠ u → e₀ ≠ v → e₀ ≠ w → u ≠ v → u ≠ w → v ≠ w →
        mult E u = 1 → mult E v = 1 → mult E w = 1 → Even (e₀ - u) →
        (∀ z, z ≠ e₀ → z ≠ u → z ≠ v → z ≠ w → mult E z = 0) →
        ((e₀ + u) / 2 = v → Even (e₀ - v) ∨ Even (w - v)) →
        ((e₀ + u) / 2 = w → Even (e₀ - w) ∨ Even (v - w)) →
        Mixable 2 (fun i => (E i : ℚ)) := by
      intro u v w h0u h0v h0w huv huw hvw hfu hfv hfw hev0u hoth hcondv hcondw
      obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
      obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E u)
      have hab : a ≠ b := fun h => h0u (ha.symm.trans (h ▸ hb))
      have hneab : E a ≠ E b := by rw [ha, hb]; exact h0u
      have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev0u
      have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
      have hnb' : NonBlocking 5 (intMix E a b) := by
        intro x hx
        have h0lt : mult (intMix E a b) e₀ = 1 := by
          rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
        have hult : mult (intMix E a b) u = 0 := by
          rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
        by_cases hxm : x = (E a + E b) / 2
        · subst hxm
          by_cases hmv : (E a + E b) / 2 = v
          · rcases hcondv (by rw [← ha, ← hb]; exact hmv) with he0v | hewv
            · obtain ⟨i, hi⟩ := exists_eq_of_mult_pos (by omega : 0 < mult (intMix E a b) e₀)
              exact ⟨i, by rw [hi, hmv]; exact h0v, by rw [hi, hmv]; exact he0v⟩
            · have hmw1 : mult (intMix E a b) w = 1 := by
                rw [mult_intMix_other E (by rw [ha]; exact h0w.symm) (by rw [hb]; exact huw.symm)
                  (by rw [hmv]; exact hvw.symm)]; exact hfw
              obtain ⟨i, hi⟩ := exists_eq_of_mult_pos (by omega : 0 < mult (intMix E a b) w)
              exact ⟨i, by rw [hi, hmv]; exact hvw.symm, by rw [hi, hmv]; exact hewv⟩
          · by_cases hmw : (E a + E b) / 2 = w
            · rcases hcondw (by rw [← ha, ← hb]; exact hmw) with he0w | hevw
              · obtain ⟨i, hi⟩ := exists_eq_of_mult_pos (by omega : 0 < mult (intMix E a b) e₀)
                exact ⟨i, by rw [hi, hmw]; exact h0w, by rw [hi, hmw]; exact he0w⟩
              · have hmv1 : mult (intMix E a b) v = 1 := by
                  rw [mult_intMix_other E (by rw [ha]; exact h0v.symm) (by rw [hb]; exact huv.symm)
                    (by rw [hmw]; exact hvw)]; exact hfv
                obtain ⟨i, hi⟩ := exists_eq_of_mult_pos (by omega : 0 < mult (intMix E a b) v)
                exact ⟨i, by rw [hi, hmw]; exact hvw, by rw [hi, hmw]; exact hevw⟩
            · rw [mult_intMix_mid E hab hneab hevab] at hx
              have : mult E ((E a + E b) / 2) = 0 :=
                hoth _ (by rw [← ha]; exact mid_ne_left hneab hevab)
                  (by rw [← hb]; exact mid_ne_right hneab hevab) hmv hmw
              omega
        · by_cases hx0 : x = e₀; · subst hx0; omega
          by_cases hxu : x = u; · subst hxu; omega
          rw [mult_intMix_other E (by rw [ha]; exact hx0) (by rw [hb]; exact hxu) hxm] at hx
          by_cases hxv : x = v; · subst hxv; omega
          by_cases hxw : x = w; · subst hxw; omega
          have := hoth x hx0 hxu hxv hxw; omega
      exact hstep hab hneab hevab hp' hnb'
    -- Subcase helper when TWO singletons u, v match e₀ (third is w)
    have case_two : ∀ u v w : ℤ, e₀ ≠ u → e₀ ≠ v → e₀ ≠ w → u ≠ v → u ≠ w → v ≠ w →
        mult E u = 1 → mult E v = 1 → mult E w = 1 → Even (e₀ - u) → Even (e₀ - v) →
        (∀ z, z ≠ e₀ → z ≠ u → z ≠ v → z ≠ w → mult E z = 0) →
        Mixable 2 (fun i => (E i : ℚ)) := by
      intro u v w h0u h0v h0w huv huw hvw hfu hfv hfw hev0u hev0v hoth
      by_cases hmu : (e₀ + u) / 2 ≠ w
      · exact mix_e0_with u v w h0u h0v h0w huv huw hvw hfu hfv hfw hev0u hoth
          (fun _ => Or.inl hev0v) (fun h => absurd h hmu)
      · push Not at hmu
        have hmv : (e₀ + v) / 2 ≠ w := by
          have ha := two_mul_mid hev0u; have hb := two_mul_mid hev0v; omega
        exact mix_e0_with v u w h0v h0u h0w huv.symm hvw huw hfv hfu hfw hev0v
          (fun z h0 hv hu hw => hoth z h0 hu hv hw)
          (fun _ => Or.inl hev0u) (fun h => absurd h hmv)
    by_cases h01e : Even (e₀ - e₁)
    · by_cases h02e : Even (e₀ - e₂)
      · exact case_two e₁ e₂ e₃ h01 h02 h03 h12 h13 h23 hf1_1 hf2_1 hf3_1 h01e h02e hall_m
      · by_cases h03e : Even (e₀ - e₃)
        · exact case_two e₁ e₃ e₂ h01 h03 h02 h13 h12 h23.symm hf1_1 hf3_1 hf2_1 h01e h03e
            (fun z h0 h1 h3 h2 => hall_m z h0 h1 h2 h3)
        · exact mix_e0_with e₁ e₂ e₃ h01 h02 h03 h12 h13 h23 hf1_1 hf2_1 hf3_1 h01e hall_m
            (fun _ => Or.inr (even_sub_symm (even_sub_of_not_even_sub h02e h03e)))
            (fun _ => Or.inr (even_sub_of_not_even_sub h02e h03e))
    · by_cases h02e : Even (e₀ - e₂)
      · by_cases h03e : Even (e₀ - e₃)
        · exact case_two e₂ e₃ e₁ h02 h03 h01 h23 h12.symm h13.symm hf2_1 hf3_1 hf1_1 h02e h03e
            (fun z h0 h2 h3 h1 => hall_m z h0 h1 h2 h3)
        · exact mix_e0_with e₂ e₁ e₃ h02 h01 h03 h12.symm h23 h13 hf2_1 hf1_1 hf3_1 h02e
            (fun z h0 h2 h1 h3 => hall_m z h0 h1 h2 h3)
            (fun _ => Or.inr (even_sub_symm (even_sub_of_not_even_sub h01e h03e)))
            (fun _ => Or.inr (even_sub_of_not_even_sub h01e h03e))
      · by_cases h03e : Even (e₀ - e₃)
        · exact mix_e0_with e₃ e₁ e₂ h03 h01 h02 h13.symm h23.symm h12 hf3_1 hf1_1 hf2_1 h03e
            (fun z h0 h3 h1 h2 => hall_m z h0 h1 h2 h3)
            (fun _ => Or.inr (even_sub_symm (even_sub_of_not_even_sub h01e h02e)))
            (fun _ => Or.inr (even_sub_of_not_even_sub h01e h02e))
        · -- Case 3: e₁, e₂, e₃ ALL have opposite parity to e₀!
          let S123 := Finset.univ.filter fun i : Fin 5 => E i ≠ e₀
          have hS123_card : S123.card = 3 := by
            have hcompl : S123 = Finset.univ \ (Finset.univ.filter fun i => E i = e₀) := by
              ext i; simp [S123]
            rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
              Fintype.card_fin]
            change 5 - mult E e₀ = 3; omega
          obtain ⟨a, haS, hsafe_a⟩ := exists_safe_in_three_of_single_odd_prime (by omega)
            (by decide : Nat.Prime 5) (by decide) (dvd_refl 5)
            (fun q hq hq2 hq5 => odd_prime_dvd_5 hq hq2 hq5) hpinc (by omega : 3 ≤ S123.card)
          have hb_ex : (S123.erase a).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem haS]; omega
          obtain ⟨b, hb⟩ := hb_ex
          have hba : b ≠ a := (Finset.mem_erase.mp hb).1
          have hbS : b ∈ S123 := (Finset.mem_erase.mp hb).2
          have hc_ex : ((S123.erase a).erase b).Nonempty := by
            rw [← Finset.card_pos, Finset.card_erase_of_mem hb, Finset.card_erase_of_mem haS]; omega
          obtain ⟨c, hc⟩ := hc_ex
          have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
          have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
          have hcS : c ∈ S123 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
          have ha0 : E a ≠ e₀ := (Finset.mem_filter.mp haS).2
          have hb0 : E b ≠ e₀ := (Finset.mem_filter.mp hbS).2
          have hc0 : E c ≠ e₀ := (Finset.mem_filter.mp hcS).2
          have hsingS : ∀ i j : Fin 5, E i ≠ e₀ → E j ≠ e₀ → i ≠ j → E i ≠ E j := by
            intro i j hi0 hj0 hij heq
            have hmi : mult E (E i) = 1 := by
              have := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with h | h | h | h
              · exact absurd h hi0
              · rw [h]; exact hf1_1
              · rw [h]; exact hf2_1
              · rw [h]; exact hf3_1
            have hsub : ({i, j} : Finset (Fin 5)) ⊆ Finset.univ.filter (fun k => E k = E i) := by
              intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
              rcases hk with rfl | rfl <;> simp [heq]
            have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hij] at h2
            change 2 ≤ mult E (E i) at h2; omega
          have hneab : E a ≠ E b := hsingS a b ha0 hb0 hba.symm
          have hneac : E a ≠ E c := hsingS a c ha0 hc0 hca.symm
          have hnebc : E b ≠ E c := hsingS b c hb0 hc0 hcb.symm
          have hnot_ev0 : ∀ i : Fin 5, E i ≠ e₀ → ¬ Even (e₀ - E i) := fun i hi => by
            have := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
            simp only [List.mem_cons, List.not_mem_nil, or_false] at this
            rcases this with h | h | h | h
            · exact absurd h hi
            · rw [h]; exact h01e
            · rw [h]; exact h02e
            · rw [h]; exact h03e
          have hevab : Even (E a - E b) := even_sub_of_not_even_sub (hnot_ev0 a ha0) (hnot_ev0 b hb0)
          have hp' := hsafe_a b hba.symm hevab
          have hall_idx : ∀ i : Fin 5, E i = e₀ ∨ i = a ∨ i = b ∨ i = c := by
            intro i
            by_cases hi0 : E i = e₀; · exact Or.inl hi0
            have hS_eq : S123 = {a, b, c} := by
              refine Finset.eq_of_subset_of_card_le ?_ ?_ |>.symm
              · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                rcases hx with rfl | rfl | rfl <;> assumption
              · rw [hS123_card, Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
                  Finset.card_pair hcb.symm]
            have hiS : i ∈ S123 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
            rw [hS_eq] at hiS; simp only [Finset.mem_insert, Finset.mem_singleton] at hiS
            exact Or.inr hiS
          by_cases hm0c : (E a + E b) / 2 = e₀ ∨ (E a + E b) / 2 = E c
          · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
              refine card_vals_intMix_le_two_of E (x := e₀) (y := E c) fun w hw => ?_
              obtain ⟨i, hi⟩ := exists_eq_of_mult_pos hw
              rcases hall_idx i with h0 | rfl | rfl | rfl
              · by_cases hia : i = a; · subst hia; exact absurd h0 ha0
                by_cases hib : i = b; · subst hib; exact absurd h0 hb0
                simp only [intMix, hia, hib, or_self, ↓reduceIte] at hi
                exact Or.inl (hi.symm.trans h0)
              · simp only [intMix, true_or, ↓reduceIte] at hi; rw [← hi]; exact hm0c
              · simp only [intMix, or_true, ↓reduceIte] at hi; rw [← hi]; exact hm0c
              · simp only [intMix, hca, hcb, or_self, ↓reduceIte] at hi; exact Or.inr hi.symm
            exact mixable_of_intMix hba.symm hevab
              (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hba.symm hevab, hsum]) hp' hle2)
          · push Not at hm0c
            have hnb' : NonBlocking 5 (intMix E a b) := by
              refine nonBlocking_of_mult_lt fun w => ?_
              by_cases hwa : w = E a
              · subst hwa; rw [mult_intMix_left E hba.symm hneab hevab]
                have : mult E (E a) = 1 := by
                  have := (hm (E a)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ a))
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                  rcases this with h | h | h | h
                  · exact absurd h ha0
                  · rw [h]; exact hf1_1
                  · rw [h]; exact hf2_1
                  · rw [h]; exact hf3_1
                omega
              by_cases hwb : w = E b
              · subst hwb; rw [mult_intMix_right E hba.symm hneab hevab]
                have : mult E (E b) = 1 := by
                  have := (hm (E b)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ b))
                  simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                  rcases this with h | h | h | h
                  · exact absurd h hb0
                  · rw [h]; exact hf1_1
                  · rw [h]; exact hf2_1
                  · rw [h]; exact hf3_1
                omega
              by_cases hwm : w = (E a + E b) / 2
              · subst hwm; rw [mult_intMix_mid E hba.symm hneab hevab]
                have h0 : mult E ((E a + E b) / 2) = 0 := by
                  unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                  intro i _ hi
                  rcases hall_idx i with h0 | rfl | rfl | rfl
                  · exact hm0c.1 (hi.symm.trans h0)
                  · exact mid_ne_left hneab hevab hi.symm
                  · exact mid_ne_right hneab hevab hi.symm
                  · exact hm0c.2 hi.symm
                omega
              · rw [mult_intMix_other E hwa hwb hwm]
                by_cases hw0 : w = e₀; · subst hw0; omega
                by_cases hwc : w = E c
                · subst hwc
                  have : mult E (E c) = 1 := by
                    have := (hm (E c)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ c))
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
                    rcases this with h | h | h | h
                    · exact absurd h hc0
                    · rw [h]; exact hf1_1
                    · rw [h]; exact hf2_1
                    · rw [h]; exact hf3_1
                  omega
                · have h0 : mult E w = 0 := by
                    unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]
                    intro i _ hi
                    rcases hall_idx i with h0 | rfl | rfl | rfl
                    · exact hw0 (hi.symm.trans h0)
                    · exact hwa hi.symm
                    · exact hwb hi.symm
                    · exact hwc hi.symm
                  omega
            exact hstep hba.symm hneab hevab hp' hnb'

private lemma step_5_card5 {E : Fin 5 → ℤ}
    (_hsum : ∑ i, E i = 0) (hpinc : PIncong 5 E) (_hnb : NonBlocking 5 E)
    (hstep : ∀ {a b : Fin 5}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 5 (intMix E a b) → NonBlocking 5 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (_hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (_hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (_hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (_hlsum : (L.map (mult E)).sum = 5)
    (h5 : L.length = 5) : Mixable 2 (fun i => (E i : ℚ)) := by
  have hinj : Function.Injective E := by
    have hcard5 : (Finset.univ.image E).card = (Finset.univ : Finset (Fin 5)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      change (vals E).card = 5; omega
    intro i j hij
    exact Finset.injOn_of_card_image_eq hcard5 (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hmult1 : ∀ v : ℤ, mult E v ≤ 1 := fun v => by
    by_contra h
    obtain ⟨a, b, hab, ha, hb⟩ := exists_two_indices_of_two_le_mult (by omega : 2 ≤ mult E v)
    exact hab (hinj (ha.trans hb.symm))
  let Ev := Finset.univ.filter fun i : Fin 5 => Even (E i)
  let Od := Finset.univ.filter fun i : Fin 5 => ¬ Even (E i)
  have hEvOd : Ev.card + Od.card = 5 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 5)))
      (p := fun i => Even (E i))
    simpa [Ev, Od] using h
  -- Majority parity class S has card ≥ 3, complement T = univ \ S has card ≤ 2
  obtain ⟨S, hS3, hSpar, hTpar⟩ : ∃ S : Finset (Fin 5), 3 ≤ S.card ∧
      (∀ i ∈ S, ∀ j ∈ S, Even (E i - E j)) ∧
      (∀ i ∉ S, ∀ j ∉ S, Even (E i - E j)) := by
    by_cases hEv3 : 3 ≤ Ev.card
    · refine ⟨Ev, hEv3, ?_, ?_⟩
      · intro i hi j hj
        exact (even_sub_iff _ _).mpr ⟨fun _ => (Finset.mem_filter.mp hj).2,
          fun _ => (Finset.mem_filter.mp hi).2⟩
      · intro i hi j hj
        simp only [Ev, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact (even_sub_iff _ _).mpr ⟨fun h => absurd h hi, fun h => absurd h hj⟩
    · refine ⟨Od, by omega, ?_, ?_⟩
      · intro i hi j hj
        simp only [Od, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
        exact (even_sub_iff _ _).mpr ⟨fun h => absurd h hi, fun h => absurd h hj⟩
      · intro i hi j hj
        simp only [Od, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hi hj
        exact (even_sub_iff _ _).mpr ⟨fun _ => hj, fun _ => hi⟩
  obtain ⟨a, haS, hsafe_a⟩ := exists_safe_in_three_of_single_odd_prime (by omega)
    (by decide : Nat.Prime 5) (by decide) (dvd_refl 5)
    (fun q hq hq2 hq5 => odd_prime_dvd_5 hq hq2 hq5) hpinc hS3
  have hSmax : S.card ≤ 5 := (Finset.card_le_univ S).trans (by simp)
  rcases (show S.card = 5 ∨ S.card = 4 ∨ S.card = 3 by omega) with hS5 | hS4 | hS3eq
  · -- Case 1: S.card = 5 (all 5 same parity)
    have herase_ne : (S.erase a).Nonempty := by
      rw [← Finset.card_pos, Finset.card_erase_of_mem haS]; omega
    obtain ⟨b, hbmem, hbmin⟩ := Finset.exists_min_image (S.erase a)
      (fun j => (E j - E a).natAbs) herase_ne
    have hba : b ≠ a := (Finset.mem_erase.mp hbmem).1
    have hbS : b ∈ S := (Finset.mem_erase.mp hbmem).2
    have hneab : E a ≠ E b := fun h => hba.symm (hinj h)
    have hevab : Even (E a - E b) := hSpar a haS b hbS
    have hp' := hsafe_a b hba.symm hevab
    have hfresh : ∀ k : Fin 5, E k ≠ (E a + E b) / 2 := by
      intro k hk
      have hkS : k ∈ S := by
        have := Finset.eq_univ_of_card S (by simpa using hS5); rw [this]; exact Finset.mem_univ k
      have hka : k ≠ a := fun h => mid_ne_left hneab hevab (hk.symm.trans (h ▸ rfl))
      have hle := hbmin k (Finset.mem_erase.mpr ⟨hka, hkS⟩)
      have hm := two_mul_mid hevab
      have h1 : E b - E a = 2 * (E k - E a) := by omega
      have h2 : (E b - E a).natAbs = 2 * (E k - E a).natAbs := by rw [h1, Int.natAbs_mul]; simp
      have hpos : 0 < (E k - E a).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun h => hka (hinj h)))
      omega
    have hnb' : NonBlocking 5 (intMix E a b) := by
      refine nonBlocking_of_mult_lt fun w => ?_
      by_cases hwa : w = E a
      · subst hwa; rw [mult_intMix_left E hba.symm hneab hevab]; have := hmult1 (E a); omega
      by_cases hwb : w = E b
      · subst hwb; rw [mult_intMix_right E hba.symm hneab hevab]; have := hmult1 (E b); omega
      by_cases hwm : w = (E a + E b) / 2
      · subst hwm; rw [mult_intMix_mid E hba.symm hneab hevab]
        have h0 : mult E ((E a + E b) / 2) = 0 := by
          unfold mult; rw [Finset.card_eq_zero, Finset.filter_eq_empty_iff]; intro k _; exact hfresh k
        omega
      · rw [mult_intMix_other E hwa hwb hwm]; have := hmult1 w; omega
    exact hstep hba.symm hneab hevab hp' hnb'
  · -- Case 2: S.card = 4, complement has 1 element t
    have hTc : (Finset.univ \ S).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨t, ht_eq⟩ := Finset.card_eq_one.mp hTc
    have ht_notS : t ∉ S := (Finset.mem_sdiff.mp (by rw [ht_eq]; simp)).2
    have hSea : (S.erase a).card = 3 := by rw [Finset.card_erase_of_mem haS]; omega
    obtain ⟨b₁, b₂, b₃, h12, h13, h23, hSeq⟩ := Finset.card_eq_three.mp hSea
    have hb1S : b₁ ∈ S := (Finset.mem_erase.mp (by rw [hSeq]; simp)).2
    have hb2S : b₂ ∈ S := (Finset.mem_erase.mp (by rw [hSeq]; simp)).2
    have hb3S : b₃ ∈ S := (Finset.mem_erase.mp (by rw [hSeq]; simp)).2
    have h1a : b₁ ≠ a := (Finset.mem_erase.mp (by rw [hSeq]; simp)).1
    have h2a : b₂ ≠ a := (Finset.mem_erase.mp (by rw [hSeq]; simp)).1
    have h3a : b₃ ≠ a := (Finset.mem_erase.mp (by rw [hSeq]; simp)).1
    have finish4 : ∀ b c₁ c₂ : Fin 5, b ≠ a → c₁ ≠ a → c₂ ≠ a → b ≠ c₁ → b ≠ c₂ → c₁ ≠ c₂ →
        b ∈ S → c₁ ∈ S → c₂ ∈ S → (E a + E b) / 2 ≠ E t →
        Mixable 2 (fun i => (E i : ℚ)) := by
      intro b c₁ c₂ hba hc1a hc2a hbc1 hbc2 hc12 hbS hc1S hc2S hmt
      have hneab : E a ≠ E b := fun h => hba.symm (hinj h)
      have hevab : Even (E a - E b) := hSpar a haS b hbS
      have hp' := hsafe_a b hba.symm hevab
      have hnb' : NonBlocking 5 (intMix E a b) := by
        intro x hx
        by_cases hxm : x = (E a + E b) / 2
        · subst hxm
          have hex_k : ∃ k : Fin 5, E k = (E a + E b) / 2 := by
            rw [mult_intMix_mid E hba.symm hneab hevab] at hx
            exact exists_eq_of_mult_pos (by omega)
          obtain ⟨k, hk⟩ := hex_k
          have hkS : k ∈ S := by
            by_contra hknS
            have hkt : k = t := by
              have : k ∈ Finset.univ \ S := Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hknS⟩
              rw [ht_eq, Finset.mem_singleton] at this; exact this
            exact hmt (hk.symm.trans (hkt ▸ rfl))
          have hka : k ≠ a := fun h => mid_ne_left hneab hevab (hk.symm.trans (h ▸ rfl))
          have hkb : k ≠ b := fun h => mid_ne_right hneab hevab (hk.symm.trans (h ▸ rfl))
          by_cases hkc1 : k = c₁
          · refine ⟨c₂, ?_, ?_⟩
            · simp only [intMix, hc2a, hbc2.symm, or_self, ↓reduceIte]
              rw [← hk, hkc1]; exact fun h => hc12.symm (hinj h)
            · simp only [intMix, hc2a, hbc2.symm, or_self, ↓reduceIte]
              rw [← hk]; exact hSpar c₂ hc2S k hkS
          · refine ⟨c₁, ?_, ?_⟩
            · simp only [intMix, hc1a, hbc1.symm, or_self, ↓reduceIte]
              rw [← hk]; exact fun h => hkc1 (hinj h).symm
            · simp only [intMix, hc1a, hbc1.symm, or_self, ↓reduceIte]
              rw [← hk]; exact hSpar c₁ hc1S k hkS
        · by_cases hxa : x = E a
          · subst hxa; rw [mult_intMix_left E hba.symm hneab hevab] at hx; have := hmult1 (E a); omega
          by_cases hxb : x = E b
          · subst hxb; rw [mult_intMix_right E hba.symm hneab hevab] at hx; have := hmult1 (E b); omega
          rw [mult_intMix_other E hxa hxb hxm] at hx; have := hmult1 x; omega
      exact hstep hba.symm hneab hevab hp' hnb'
    by_cases hm1 : (E a + E b₁) / 2 ≠ E t
    · exact finish4 b₁ b₂ b₃ h1a h2a h3a h12 h13 h23 hb1S hb2S hb3S hm1
    · push Not at hm1
      have hm2 : (E a + E b₂) / 2 ≠ E t := by
        have hA := two_mul_mid (hSpar a haS b₁ hb1S)
        have hB := two_mul_mid (hSpar a haS b₂ hb2S)
        have hE12 : E b₁ ≠ E b₂ := fun h => h12 (hinj h)
        omega
      exact finish4 b₂ b₁ b₃ h2a h1a h3a h12.symm h23 h13 hb2S hb1S hb3S hm2
  · -- Case 3: S.card = 3, complement T has 2 elements t₁, t₂
    have hTc : (Finset.univ \ S).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.subset_univ S), Finset.card_univ, Fintype.card_fin]
      omega
    obtain ⟨t₁, t₂, ht12, ht_eq⟩ := Finset.card_eq_two.mp hTc
    have ht1_notS : t₁ ∉ S := (Finset.mem_sdiff.mp (by rw [ht_eq]; simp)).2
    have ht2_notS : t₂ ∉ S := (Finset.mem_sdiff.mp (by rw [ht_eq]; simp)).2
    have hSea : (S.erase a).card = 2 := by rw [Finset.card_erase_of_mem haS]; omega
    obtain ⟨b₁, b₂, h12, hSeq⟩ := Finset.card_eq_two.mp hSea
    have hb1S : b₁ ∈ S := (Finset.mem_erase.mp (by rw [hSeq]; simp)).2
    have hb2S : b₂ ∈ S := (Finset.mem_erase.mp (by rw [hSeq]; simp)).2
    have h1a : b₁ ≠ a := (Finset.mem_erase.mp (by rw [hSeq]; simp)).1
    have h2a : b₂ ≠ a := (Finset.mem_erase.mp (by rw [hSeq]; simp)).1
    have finish3 : ∀ b b' : Fin 5, b ≠ a → b' ≠ a → b ≠ b' → b ∈ S → b' ∈ S →
        (E b - E a).natAbs ≤ (E b' - E a).natAbs → Mixable 2 (fun i => (E i : ℚ)) := by
      intro b b' hba hb'a hbb' hbS hb'S hle
      have hneab : E a ≠ E b := fun h => hba.symm (hinj h)
      have hevab : Even (E a - E b) := hSpar a haS b hbS
      have hmid_ne_b' : (E a + E b) / 2 ≠ E b' := by
        have hm := two_mul_mid hevab
        intro heq
        have h1 : E b - E a = 2 * (E b' - E a) := by omega
        have h2 : (E b - E a).natAbs = 2 * (E b' - E a).natAbs := by rw [h1, Int.natAbs_mul]; simp
        have hpos : 0 < (E b' - E a).natAbs := Int.natAbs_pos.mpr (sub_ne_zero.mpr (fun h => hb'a (hinj h)))
        omega
      have hp' := hsafe_a b hba.symm hevab
      have hnb' : NonBlocking 5 (intMix E a b) := by
        intro x hx
        by_cases hxm : x = (E a + E b) / 2
        · subst hxm
          have hex_k : ∃ k : Fin 5, E k = (E a + E b) / 2 := by
            rw [mult_intMix_mid E hba.symm hneab hevab] at hx
            exact exists_eq_of_mult_pos (by omega)
          obtain ⟨k, hk⟩ := hex_k
          have hk_notS : k ∉ S := by
            intro hkS
            have hka : k ≠ a := fun h => mid_ne_left hneab hevab (hk.symm.trans (h ▸ rfl))
            have hkb : k ≠ b := fun h => mid_ne_right hneab hevab (hk.symm.trans (h ▸ rfl))
            have hk_in : k ∈ S.erase a := Finset.mem_erase.mpr ⟨hka, hkS⟩
            have hS_eq' : S.erase a = {b, b'} := by
              refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
              · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
                rcases hz with rfl | rfl
                · exact Finset.mem_erase.mpr ⟨hba, hbS⟩
                · exact Finset.mem_erase.mpr ⟨hb'a, hb'S⟩
              · rw [hSea, Finset.card_pair hbb']
            rw [hS_eq'] at hk_in
            simp only [Finset.mem_insert, Finset.mem_singleton] at hk_in
            rcases hk_in with rfl | rfl
            · exact hkb rfl
            · exact hmid_ne_b' hk.symm
          have hkT : k ∈ ({t₁, t₂} : Finset (Fin 5)) := by
            rw [← ht_eq]; exact Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hk_notS⟩
          simp only [Finset.mem_insert, Finset.mem_singleton] at hkT
          have ht1a : t₁ ≠ a := fun h => ht1_notS (h ▸ haS)
          have ht1b : t₁ ≠ b := fun h => ht1_notS (h ▸ hbS)
          have ht2a : t₂ ≠ a := fun h => ht2_notS (h ▸ haS)
          have ht2b : t₂ ≠ b := fun h => ht2_notS (h ▸ hbS)
          rcases hkT with hkt1 | hkt2
          · refine ⟨t₂, ?_, ?_⟩
            · simp only [intMix, ht2a, ht2b, or_self, ↓reduceIte]
              rw [← hk, hkt1]; exact fun h => ht12.symm (hinj h)
            · simp only [intMix, ht2a, ht2b, or_self, ↓reduceIte]
              rw [← hk, hkt1]; exact hTpar t₂ ht2_notS t₁ ht1_notS
          · refine ⟨t₁, ?_, ?_⟩
            · simp only [intMix, ht1a, ht1b, or_self, ↓reduceIte]
              rw [← hk, hkt2]; exact fun h => ht12 (hinj h)
            · simp only [intMix, ht1a, ht1b, or_self, ↓reduceIte]
              rw [← hk, hkt2]; exact hTpar t₁ ht1_notS t₂ ht2_notS
        · by_cases hxa : x = E a
          · subst hxa; rw [mult_intMix_left E hba.symm hneab hevab] at hx; have := hmult1 (E a); omega
          by_cases hxb : x = E b
          · subst hxb; rw [mult_intMix_right E hba.symm hneab hevab] at hx; have := hmult1 (E b); omega
          rw [mult_intMix_other E hxa hxb hxm] at hx; have := hmult1 x; omega
      exact hstep hba.symm hneab hevab hp' hnb'
    by_cases hle : (E b₁ - E a).natAbs ≤ (E b₂ - E a).natAbs
    · exact finish3 b₁ b₂ h1a h2a h12 hb1S hb2S hle
    · exact finish3 b₂ b₁ h2a h1a h12.symm hb2S hb1S (by omega)


private lemma mixable_of_inv_5 :
    ∀ (M : ℕ) (E : Fin 5 → ℤ), psi E ≤ M → ∑ i, E i = 0 → PIncong 5 E →
      NonBlocking 5 E → Mixable 2 (fun i => (E i : ℚ)) := by
  intro M
  induction M with
  | zero =>
    intro E hpsi _ _ _
    refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have h0 : ∀ k : Fin 5, E k = 0 := fun k => by
      have hk : (E k * E k).natAbs = 0 := by
        have hle := Finset.single_le_sum (f := fun i : Fin 5 => (E i * E i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        change psi E ≤ 0 at hpsi; unfold psi at hpsi; omega
      exact mul_self_eq_zero.mp (Int.natAbs_eq_zero.mp hk)
    dsimp only; rw [h0 i, h0 j]
  | succ M ih =>
    intro E hpsi hsum hpinc hnb
    by_cases hcard2 : (vals E).card ≤ 2
    · exact mixable_of_card_vals_le_two (by omega) E hsum hpinc hcard2
    have hstep : ∀ {a b : Fin 5}, a ≠ b → E a ≠ E b → Even (E a - E b) →
        PIncong 5 (intMix E a b) → NonBlocking 5 (intMix E a b) →
        Mixable 2 (fun i => (E i : ℚ)) := fun {a b} hab hne hev hp' hnb' =>
      mixable_of_intMix hab hev (ih (intMix E a b)
        (Nat.le_of_lt_succ ((intMix_psi_lt E hab hne hev).trans_le hpsi))
        (by rw [intMix_sum E hab hev, hsum]) hp' hnb')
    obtain ⟨L, hnodup, hlen, hmem, hpair, hlsum⟩ := sorted_vals E
    have hLmax : L.length ≤ 5 := by
      rw [hlen]; exact (Finset.card_image_le).trans (by simp)
    rcases (show L.length = 3 ∨ L.length = 4 ∨ L.length = 5 by omega) with h3 | h4 | h5
    · exact step_5_card3 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h3
    · exact step_5_card4 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h4
    · exact step_5_card5 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h5

private lemma step_6_card3 {E : Fin 6 → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong 6 E) (hnb : NonBlocking 6 E)
    (hstep : ∀ {a b : Fin 6}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 6 (intMix E a b) → NonBlocking 6 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = 6)
    (h3 : L.length = 3) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h3, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2
    have h12 : e₁ ≠ e₂ := hnd.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2 e₂ rfl
    have hf2_pos : 1 ≤ mult E e₂ := by
      have := (mult_pos_iff E e₂).mpr ((hm e₂).mp (by simp)); omega
    have hall_m : ∀ w : ℤ, w ≠ e₀ → w ≠ e₁ → w ≠ e₂ → mult E w = 0 := fun w h0 h1 h2 => by
      by_contra hne0
      have := (hm w).mpr ((mult_pos_iff E w).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this; tauto
    rcases (show mult E e₀ = 4 ∨ mult E e₀ = 3 ∨ mult E e₀ = 2 by omega) with hf0_4 | hf0_3 | hf0_2
    · -- (4, 1, 1)
      obtain ⟨i, hi_ne, hi_ev⟩ := hnb e₀ hf0_4
      have hmix411 : ∀ ea eb : ℤ, e₀ ≠ ea → e₀ ≠ eb → ea ≠ eb →
          mult E ea = 1 → mult E eb = 1 → Even (e₀ - ea) →
          (∀ w, w ≠ e₀ → w ≠ ea → w ≠ eb → mult E w = 0) →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro ea eb h0a h0b hab' hfa hfb hev0a hoth
        obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
        have hab : a ≠ b := fun h => h0a (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact h0a
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev0a
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
        by_cases hmb : (E a + E b) / 2 = eb
        · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
            refine card_vals_intMix_le_two_of E (x := e₀) (y := eb) fun w hw => ?_
            by_cases hw0 : w = e₀; · exact Or.inl hw0
            by_cases hwb : w = eb; · exact Or.inr hwb
            by_cases hwa : w = ea
            · subst hwa; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw; omega
            · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hwa)
                (by rw [hmb]; exact hwb)] at hw
              have := hoth w hw0 hwa hwb; omega
          exact mixable_of_intMix hab hevab
            (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
        · have hnb' : NonBlocking 6 (intMix E a b) := by
            refine nonBlocking_of_mult_lt fun w => ?_
            by_cases hw0 : w = e₀
            · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
            by_cases hwa : w = ea
            · subst hwa; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
            by_cases hwm : w = (E a + E b) / 2
            · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
              have : mult E ((E a + E b) / 2) = 0 :=
                hoth _ (by rw [← ha]; exact mid_ne_left hneab hevab)
                  (by rw [← hb]; exact mid_ne_right hneab hevab) hmb
              omega
            · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hwa) hwm]
              by_cases hwb : w = eb; · subst hwb; omega
              · have := hoth w hw0 hwa hwb; omega
          exact hstep hab hneab hevab hp' hnb'
      have him := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at him
      rcases him with h | h | h
      · exact absurd h hi_ne
      · exact hmix411 e₁ e₂ h01 h02 h12 (by omega) (by omega) (even_sub_symm (h ▸ hi_ev)) hall_m
      · exact hmix411 e₂ e₁ h02 h01 h12.symm (by omega) (by omega) (even_sub_symm (h ▸ hi_ev))
          (fun w h0 h2 h1 => hall_m w h0 h1 h2)
    · -- (3, 2, 1)
      have hf1_2 : mult E e₁ = 2 := by omega
      have hf2_1 : mult E e₂ = 1 := by omega
      by_cases h01e : Even (e₀ - e₁)
      · obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
        have hab : a ≠ b := fun h => h01 (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact h01
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact h01e
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
        have hnb' : NonBlocking 6 (intMix E a b) := by
          refine nonBlocking_of_mult_lt fun w => ?_
          by_cases hw0 : w = e₀
          · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
          by_cases hw1 : w = e₁
          · subst hw1; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
          by_cases hwm : w = (E a + E b) / 2
          · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
            by_cases hm2 : (E a + E b) / 2 = e₂
            · rw [hm2]; omega
            · have := hall_m ((E a + E b) / 2) (by rw [← ha]; exact mid_ne_left hneab hevab)
                (by rw [← hb]; exact mid_ne_right hneab hevab) hm2; omega
          · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hw1) hwm]
            by_cases hw2 : w = e₂; · subst hw2; omega
            · have := hall_m w hw0 hw1 hw2; omega
        exact hstep hab hneab hevab hp' hnb'
      · by_cases h02e : Even (e₀ - e₂)
        · obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
          have hab : a ≠ b := fun h => h02 (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact h02
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact h02e
          have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
          by_cases hm1 : (E a + E b) / 2 = e₁
          · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
              refine card_vals_intMix_le_two_of E (x := e₀) (y := e₁) fun w hw => ?_
              by_cases hw0 : w = e₀; · exact Or.inl hw0
              by_cases hw1 : w = e₁; · exact Or.inr hw1
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw; omega
              · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hw2)
                  (by rw [hm1]; exact hw1)] at hw
                have := hall_m w hw0 hw1 hw2; omega
            exact mixable_of_intMix hab hevab
              (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
          · have hnb' : NonBlocking 6 (intMix E a b) := by
              refine nonBlocking_of_mult_lt fun w => ?_
              by_cases hw0 : w = e₀
              · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
              by_cases hwm : w = (E a + E b) / 2
              · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
                have := hall_m ((E a + E b) / 2) (by rw [← ha]; exact mid_ne_left hneab hevab)
                  hm1 (by rw [← hb]; exact mid_ne_right hneab hevab); omega
              · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hw2) hwm]
                by_cases hw1 : w = e₁; · subst hw1; omega
                · have := hall_m w hw0 hw1 hw2; omega
            exact hstep hab hneab hevab hp' hnb'
        · -- Mix e₁ and e₂!
          have h12e := even_sub_of_not_even_sub h01e h02e
          obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₁)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
          have hab : a ≠ b := fun h => h12 (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact h12
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact h12e
          have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
          by_cases hm0 : (E a + E b) / 2 = e₀
          · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
              refine card_vals_intMix_le_two_of E (x := e₀) (y := e₁) fun w hw => ?_
              by_cases hw0 : w = e₀; · exact Or.inl hw0
              by_cases hw1 : w = e₁; · exact Or.inr hw1
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hw; omega
              · rw [mult_intMix_other E (by rw [ha]; exact hw1) (by rw [hb]; exact hw2)
                  (by rw [hm0]; exact hw0)] at hw
                have := hall_m w hw0 hw1 hw2; omega
            exact mixable_of_intMix hab hevab
              (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hab hevab, hsum]) hp' hle2)
          · have hnb' : NonBlocking 6 (intMix E a b) := by
              refine nonBlocking_of_mult_lt fun w => ?_
              by_cases hw1 : w = e₁
              · subst hw1; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
              by_cases hw2 : w = e₂
              · subst hw2; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
              by_cases hwm : w = (E a + E b) / 2
              · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
                have := hall_m ((E a + E b) / 2) hm0 (by rw [← ha]; exact mid_ne_left hneab hevab)
                  (by rw [← hb]; exact mid_ne_right hneab hevab); omega
              · rw [mult_intMix_other E (by rw [ha]; exact hw1) (by rw [hb]; exact hw2) hwm]
                by_cases hw0 : w = e₀; · subst hw0; omega
                · have := hall_m w hw0 hw1 hw2; omega
            exact hstep hab hneab hevab hp' hnb'
    · -- (2, 2, 2)
      have hf1_2 : mult E e₁ = 2 := by omega
      have hf2_2 : mult E e₂ = 2 := by omega
      have hmix222 : ∀ ea eb ec : ℤ, ea ≠ eb → ea ≠ ec → eb ≠ ec →
          mult E ea = 2 → mult E eb = 2 → mult E ec = 2 → Even (ea - eb) →
          (∀ w, w ≠ ea → w ≠ eb → w ≠ ec → mult E w = 0) →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro ea eb ec hab' hac hbc hfa hfb hfc hevab' hoth
        by_cases hmc : (ea + eb) / 2 = ec
        · have h2m := two_mul_mid hevab'
          have hEsum : (2 : ℤ) * ea + 2 * eb + 2 * ec = 0 := by
            have h := sum_eq_sum_mult E
            have hvs : vals E = {ea, eb, ec} := by
              ext x; simp only [Finset.mem_insert, Finset.mem_singleton]
              constructor
              · intro hx; by_contra h; push Not at h
                have := hoth x h.1 h.2.1 h.2.2
                have := (mult_pos_iff E x).mpr hx; omega
              · rintro (rfl | rfl | rfl) <;> exact (mult_pos_iff E _).mp (by omega)
            rw [hsum, hvs, Finset.sum_insert (by simp [hab', hac]),
              Finset.sum_insert (by simp [hbc]), Finset.sum_singleton, hfa, hfb, hfc] at h
            push_cast at h
            linarith
          have hec0 : ec = 0 := by omega
          have heb_neg : eb = -ea := by omega
          refine mixable_of_paired_zero E ea
            (Finset.univ.filter fun i => E i = ea) (Finset.univ.filter fun i => E i = eb)
            (by rw [Finset.disjoint_left]; intro i hi1 hi2
                exact hab' ((Finset.mem_filter.mp hi1).2.symm.trans (Finset.mem_filter.mp hi2).2))
            (by omega : mult E ea = mult E eb)
            (fun i hi => (Finset.mem_filter.mp hi).2)
            (fun i hi => by rw [(Finset.mem_filter.mp hi).2, heb_neg])
            (fun i hi1 hi2 => by
              simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hi1 hi2
              by_cases hic : E i = ec
              · rw [hic, hec0]
              · have := hoth (E i) hi1 hi2 hic
                have := (mult_pos_iff E (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
                omega)
        · obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
          obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E eb)
          have hab : a ≠ b := fun h => hab' (ha.symm.trans (h ▸ hb))
          have hneab : E a ≠ E b := by rw [ha, hb]; exact hab'
          have hevab : Even (E a - E b) := by rw [ha, hb]; exact hevab'
          have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
          have hnb' : NonBlocking 6 (intMix E a b) := by
            refine nonBlocking_of_mult_lt fun w => ?_
            by_cases hwa : w = ea
            · subst hwa; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
            by_cases hwb : w = eb
            · subst hwb; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
            by_cases hwm : w = (E a + E b) / 2
            · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
              have := hoth ((E a + E b) / 2) (by rw [← ha]; exact mid_ne_left hneab hevab)
                (by rw [← hb]; exact mid_ne_right hneab hevab) (by rw [ha, hb]; exact hmc); omega
            · rw [mult_intMix_other E (by rw [ha]; exact hwa) (by rw [hb]; exact hwb) hwm]
              by_cases hwc : w = ec; · subst hwc; omega
              · have := hoth w hwa hwb hwc; omega
          exact hstep hab hneab hevab hp' hnb'
      by_cases h01e : Even (e₀ - e₁)
      · exact hmix222 e₀ e₁ e₂ h01 h02 h12 hf0_2 hf1_2 hf2_2 h01e hall_m
      · by_cases h02e : Even (e₀ - e₂)
        · exact hmix222 e₀ e₂ e₁ h02 h01 h12.symm hf0_2 hf2_2 hf1_2 h02e
            (fun w h0 h2 h1 => hall_m w h0 h1 h2)
        · exact hmix222 e₁ e₂ e₀ h12 h01.symm h02.symm hf1_2 hf2_2 hf0_2
            (even_sub_of_not_even_sub h01e h02e) (fun w h1 h2 h0 => hall_m w h0 h1 h2)

private lemma step_6_card4 {E : Fin 6 → ℤ}
    (hsum : ∑ i, E i = 0) (hpinc : PIncong 6 E) (_hnb : NonBlocking 6 E)
    (hstep : ∀ {a b : Fin 6}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 6 (intMix E a b) → NonBlocking 6 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = 6)
    (h4 : L.length = 4) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h4, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂, e₃], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have h01 : e₀ ≠ e₁ := hnd.1.1
    have h02 : e₀ ≠ e₂ := hnd.1.2.1
    have h03 : e₀ ≠ e₃ := hnd.1.2.2
    have h12 : e₁ ≠ e₂ := hnd.2.1.1
    have h13 : e₁ ≠ e₃ := hnd.2.1.2
    have h23 : e₂ ≠ e₃ := hnd.2.2
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2.1 e₂ (Or.inl rfl)
    have hf23 : mult E e₃ ≤ mult E e₂ := hp.2.2 e₃ rfl
    have hf3_pos : 1 ≤ mult E e₃ := by
      have := (mult_pos_iff E e₃).mpr ((hm e₃).mp (by simp)); omega
    have hall_m : ∀ w : ℤ, w ≠ e₀ → w ≠ e₁ → w ≠ e₂ → w ≠ e₃ → mult E w = 0 := fun w h0 h1 h2 h3 => by
      by_contra hne0
      have := (hm w).mpr ((mult_pos_iff E w).mp (by omega))
      simp only [List.mem_cons, List.not_mem_nil, or_false] at this; tauto
    by_cases hf0_3 : mult E e₀ = 3
    · -- (3, 1, 1, 1)
      have hf1_1 : mult E e₁ = 1 := by omega
      have hf2_1 : mult E e₂ = 1 := by omega
      have hf3_1 : mult E e₃ = 1 := by omega
      have mix3111 : ∀ u : ℤ, e₀ ≠ u → mult E u = 1 → Even (e₀ - u) →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro u h0u hfu hev0u
        obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E u)
        have hab : a ≠ b := fun h => h0u (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact h0u
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact hev0u
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
        have hnb' : NonBlocking 6 (intMix E a b) := by
          refine nonBlocking_of_mult_lt fun w => ?_
          by_cases hw0 : w = e₀
          · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
          by_cases hwu : w = u
          · subst hwu; rw [← hb, mult_intMix_right E hab hneab hevab, hb]; omega
          by_cases hwm : w = (E a + E b) / 2
          · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
            have hle1 : mult E ((E a + E b) / 2) ≤ 1 := by
              have hne0 : (E a + E b) / 2 ≠ e₀ := by rw [← ha]; exact mid_ne_left hneab hevab
              by_cases h1 : (E a + E b) / 2 = e₁; · rw [h1]; omega
              by_cases h2 : (E a + E b) / 2 = e₂; · rw [h2]; omega
              by_cases h3 : (E a + E b) / 2 = e₃; · rw [h3]; omega
              have := hall_m _ hne0 h1 h2 h3; omega
            omega
          · rw [mult_intMix_other E (by rw [ha]; exact hw0) (by rw [hb]; exact hwu) hwm]
            by_cases h1 : w = e₁; · rw [h1]; omega
            by_cases h2 : w = e₂; · rw [h2]; omega
            by_cases h3 : w = e₃; · rw [h3]; omega
            have := hall_m w hw0 h1 h2 h3; omega
        exact hstep hab hneab hevab hp' hnb'
      by_cases h01e : Even (e₀ - e₁)
      · exact mix3111 e₁ h01 hf1_1 h01e
      · by_cases h02e : Even (e₀ - e₂)
        · exact mix3111 e₂ h02 hf2_1 h02e
        · by_cases h03e : Even (e₀ - e₃)
          · exact mix3111 e₃ h03 hf3_1 h03e
          · -- e₁, e₂, e₃ all opposite parity to e₀!
            let S123 := Finset.univ.filter fun i : Fin 6 => E i ≠ e₀
            have hS123_card : S123.card = 3 := by
              have hcompl : S123 = Finset.univ \ (Finset.univ.filter fun i => E i = e₀) := by
                ext i; simp [S123]
              rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
                Fintype.card_fin]
              change 6 - mult E e₀ = 3; omega
            obtain ⟨a, haS, hsafe_a⟩ := exists_safe_in_three_of_single_odd_prime (by omega)
              (by decide : Nat.Prime 3) (by decide) (by decide : 3 ∣ 6)
              (fun q hq hq2 hq6 => odd_prime_dvd_6 hq hq2 hq6) hpinc (by omega : 3 ≤ S123.card)
            obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haS]; omega : 0 < (S123.erase a).card)
            have hba : b ≠ a := (Finset.mem_erase.mp hb).1
            have hbS : b ∈ S123 := (Finset.mem_erase.mp hb).2
            obtain ⟨c, hc⟩ := Finset.card_pos.mp
              (by rw [Finset.card_erase_of_mem hb, Finset.card_erase_of_mem haS]; omega : 0 < ((S123.erase a).erase b).card)
            have hcb : c ≠ b := (Finset.mem_erase.mp hc).1
            have hca : c ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).1
            have hcS : c ∈ S123 := (Finset.mem_erase.mp (Finset.mem_erase.mp hc).2).2
            have ha0 : E a ≠ e₀ := (Finset.mem_filter.mp haS).2
            have hb0 : E b ≠ e₀ := (Finset.mem_filter.mp hbS).2
            have hc0 : E c ≠ e₀ := (Finset.mem_filter.mp hcS).2
            have hmult1S : ∀ i : Fin 6, E i ≠ e₀ → mult E (E i) = 1 := fun i hi0 => by
              have := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with h | h | h | h
              · exact absurd h hi0
              · rw [h]; exact hf1_1
              · rw [h]; exact hf2_1
              · rw [h]; exact hf3_1
            have hneab : E a ≠ E b := by
              intro heq
              have hsub : ({a, b} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun k => E k = E a) := by
                intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
                rcases hk with rfl | rfl <;> simp [heq]
              have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hba.symm] at h2
              have := hmult1S a ha0; change 2 ≤ mult E (E a) at h2; omega
            have hnot_ev0 : ∀ i : Fin 6, E i ≠ e₀ → ¬ Even (e₀ - E i) := fun i hi => by
              have := (hm (E i)).mpr (Finset.mem_image_of_mem E (Finset.mem_univ i))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with h | h | h | h
              · exact absurd h hi
              · rw [h]; exact h01e
              · rw [h]; exact h02e
              · rw [h]; exact h03e
            have hevab : Even (E a - E b) := even_sub_of_not_even_sub (hnot_ev0 a ha0) (hnot_ev0 b hb0)
            have hp' := hsafe_a b hba.symm hevab
            have hall_idx : ∀ i : Fin 6, E i = e₀ ∨ i = a ∨ i = b ∨ i = c := by
              intro i
              by_cases hi0 : E i = e₀; · exact Or.inl hi0
              have hS_eq : S123 = {a, b, c} := by
                refine (Finset.eq_of_subset_of_card_le ?_ ?_).symm
                · intro x hx; simp only [Finset.mem_insert, Finset.mem_singleton] at hx
                  rcases hx with rfl | rfl | rfl <;> assumption
                · rw [hS123_card, Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
                    Finset.card_pair hcb.symm]
              have hiS : i ∈ S123 := Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩
              rw [hS_eq] at hiS; simp only [Finset.mem_insert, Finset.mem_singleton] at hiS
              exact Or.inr hiS
            by_cases hm0 : (E a + E b) / 2 = e₀
            · have hle2 : (vals (intMix E a b)).card ≤ 2 := by
                refine card_vals_intMix_le_two_of E (x := e₀) (y := E c) fun w hw => ?_
                obtain ⟨i, hi⟩ := exists_eq_of_mult_pos hw
                rcases hall_idx i with h0 | rfl | rfl | rfl
                · by_cases hia : i = a; · subst hia; exact absurd h0 ha0
                  by_cases hib : i = b; · subst hib; exact absurd h0 hb0
                  simp only [intMix, hia, hib, or_self, ↓reduceIte] at hi
                  exact Or.inl (hi.symm.trans h0)
                · simp only [intMix, true_or, ↓reduceIte] at hi; exact Or.inl (hi.symm.trans hm0)
                · simp only [intMix, or_true, ↓reduceIte] at hi; exact Or.inl (hi.symm.trans hm0)
                · simp only [intMix, hca, hcb, or_self, ↓reduceIte] at hi; exact Or.inr hi.symm
              exact mixable_of_intMix hba.symm hevab
                (mixable_of_card_vals_le_two (by omega) _ (by rw [intMix_sum E hba.symm hevab, hsum]) hp' hle2)
            · have hnb' : NonBlocking 6 (intMix E a b) := by
                refine nonBlocking_of_mult_lt fun w => ?_
                by_cases hwa : w = E a
                · subst hwa; rw [mult_intMix_left E hba.symm hneab hevab]; have := hmult1S a ha0; omega
                by_cases hwb : w = E b
                · subst hwb; rw [mult_intMix_right E hba.symm hneab hevab]; have := hmult1S b hb0; omega
                by_cases hwm : w = (E a + E b) / 2
                · subst hwm; rw [mult_intMix_mid E hba.symm hneab hevab]
                  have hle1 : mult E ((E a + E b) / 2) ≤ 1 := by
                    by_cases h1 : (E a + E b) / 2 = e₁; · rw [h1]; omega
                    by_cases h2 : (E a + E b) / 2 = e₂; · rw [h2]; omega
                    by_cases h3 : (E a + E b) / 2 = e₃; · rw [h3]; omega
                    have := hall_m _ hm0 h1 h2 h3; omega
                  omega
                · rw [mult_intMix_other E hwa hwb hwm]
                  by_cases hw0 : w = e₀; · subst hw0; omega
                  by_cases h1 : w = e₁; · rw [h1]; omega
                  by_cases h2 : w = e₂; · rw [h2]; omega
                  by_cases h3 : w = e₃; · rw [h3]; omega
                  have := hall_m w hw0 h1 h2 h3; omega
              exact hstep hba.symm hneab hevab hp' hnb'
    · -- (2, 2, 1, 1)
      have hf0_2 : mult E e₀ = 2 := by omega
      have hf1_2 : mult E e₁ = 2 := by omega
      have hf2_1 : mult E e₂ = 1 := by omega
      have hf3_1 : mult E e₃ = 1 := by omega
      -- Helper: mix u (mult 2) with v (mult ≥ 1) where mid ∉ {e₀, e₁} (so max mult in E' ≤ 3 < 4!)
      have mix2211_safe : ∀ u v : ℤ, u ≠ v → 2 ≤ mult E u → 1 ≤ mult E v → Even (u - v) →
          (u + v) / 2 ≠ e₀ → (u + v) / 2 ≠ e₁ → Mixable 2 (fun i => (E i : ℚ)) := by
        intro u v huv hfu hfv hevuv hm0 hm1
        obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E u)
        obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E v)
        have hab : a ≠ b := fun h => huv (ha.symm.trans (h ▸ hb))
        have hneab : E a ≠ E b := by rw [ha, hb]; exact huv
        have hevab : Even (E a - E b) := by rw [ha, hb]; exact hevuv
        have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; exact hfu)
        have hnb' : NonBlocking 6 (intMix E a b) := by
          refine nonBlocking_of_mult_lt fun w => ?_
          by_cases hwu : w = u
          · rw [hwu, ← ha, mult_intMix_left E hab hneab hevab, ha]
            have hle2 : mult E u ≤ 2 := by
              have := (hm u).mpr ((mult_pos_iff E u).mp (by omega))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with rfl | rfl | rfl | rfl <;> omega
            omega
          by_cases hwv : w = v
          · rw [hwv, ← hb, mult_intMix_right E hab hneab hevab, hb]
            have hle2 : mult E v ≤ 2 := by
              have := (hm v).mpr ((mult_pos_iff E v).mp (by omega))
              simp only [List.mem_cons, List.not_mem_nil, or_false] at this
              rcases this with rfl | rfl | rfl | rfl <;> omega
            omega
          by_cases hwm : w = (E a + E b) / 2
          · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
            have hle1 : mult E ((E a + E b) / 2) ≤ 1 := by
              by_cases h2 : (E a + E b) / 2 = e₂; · rw [h2]; omega
              by_cases h3 : (E a + E b) / 2 = e₃; · rw [h3]; omega
              have := hall_m _ (by rw [ha, hb]; exact hm0) (by rw [ha, hb]; exact hm1) h2 h3; omega
            omega
          · rw [mult_intMix_other E (by rw [ha]; exact hwu) (by rw [hb]; exact hwv) hwm]
            by_cases h0 : w = e₀; · rw [h0]; omega
            by_cases h1 : w = e₁; · rw [h1]; omega
            by_cases h2 : w = e₂; · rw [h2]; omega
            by_cases h3 : w = e₃; · rw [h3]; omega
            have := hall_m w h0 h1 h2 h3; omega
        exact hstep hab hneab hevab hp' hnb'
      by_cases h01e : Even (e₀ - e₁)
      · exact mix2211_safe e₀ e₁ h01 (by omega) (by omega) h01e
          (mid_ne_left h01 h01e) (mid_ne_right h01 h01e)
      · -- e₀, e₁ have OPPOSITE parities!
        have opp_helper : ∀ ea eb : ℤ, ea ≠ eb → ea ≠ e₂ → ea ≠ e₃ → eb ≠ e₂ → eb ≠ e₃ →
            mult E ea = 2 → mult E eb = 2 → Even (ea - e₂) → ¬ Even (ea - eb) →
            (ea = e₀ ∧ eb = e₁ ∨ ea = e₁ ∧ eb = e₀) →
            Mixable 2 (fun i => (E i : ℚ)) := by
          intro ea eb hab' ha2 ha3 hb2 hb3 hfa hfb heva2 hne_ab hab_eq
          by_cases hmb : (ea + e₂) / 2 ≠ eb
          · have hma : (ea + e₂) / 2 ≠ ea := mid_ne_left ha2 heva2
            exact mix2211_safe ea e₂ ha2 (by omega) (by omega) heva2
              (by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
              (by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
          · push Not at hmb
            by_cases hev3b : Even (e₃ - eb)
            · -- Mix (ea, e₂): eb gets mult 4, AND e₃ has same parity as eb!
              obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E ea)
              obtain ⟨b, hb⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₂)
              have hab : a ≠ b := fun h => ha2 (ha.symm.trans (h ▸ hb))
              have hneab : E a ≠ E b := by rw [ha, hb]; exact ha2
              have hevab : Even (E a - E b) := by rw [ha, hb]; exact heva2
              have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
              have hnb' : NonBlocking 6 (intMix E a b) := by
                intro x hx
                have hmb' : (E a + E b) / 2 = eb := by rw [ha, hb]; exact hmb
                by_cases hxb : x = eb
                · subst hxb
                  have hm3 : mult (intMix E a b) e₃ = 1 := by
                    rw [mult_intMix_other E (by rw [ha]; exact ha3.symm)
                      (by rw [hb]; exact h23.symm) (by rw [hmb']; exact hb3.symm)]; exact hf3_1
                  obtain ⟨i, hi⟩ := exists_eq_of_mult_pos (by omega : 0 < mult (intMix E a b) e₃)
                  exact ⟨i, by rw [hi]; exact hb3.symm, by rw [hi]; exact hev3b⟩
                · by_cases hxa : x = ea
                  · subst hxa; rw [← ha, mult_intMix_left E hab hneab hevab, ha] at hx; omega
                  by_cases hx2 : x = e₂
                  · subst hx2; rw [← hb, mult_intMix_right E hab hneab hevab, hb] at hx; omega
                  rw [mult_intMix_other E (by rw [ha]; exact hxa) (by rw [hb]; exact hx2)
                    (by rw [hmb']; exact hxb)] at hx
                  by_cases hx3 : x = e₃; · subst hx3; omega
                  have h0 : mult E x = 0 := by
                    rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
                    · exact hall_m x hxa hxb hx2 hx3
                    · exact hall_m x hxb hxa hx2 hx3
                  omega
              exact hstep hab hneab hevab hp' hnb'
            · -- e₃ has same parity as ea, and (ea + e₃)/2 ≠ eb!
              have heva3 : Even (ea - e₃) := by
                rw [even_sub_iff] at hne_ab hev3b ⊢; tauto
              have hmb3 : (ea + e₃) / 2 ≠ eb := by
                have hA := two_mul_mid heva2; have hB := two_mul_mid heva3; omega
              have hma3 : (ea + e₃) / 2 ≠ ea := mid_ne_left ha3 heva3
              exact mix2211_safe ea e₃ ha3 (by omega) (by omega) heva3
                (by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
                (by rcases hab_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;> assumption)
        by_cases h02e : Even (e₀ - e₂)
        · exact opp_helper e₀ e₁ h01 h02 h03 h12 h13 hf0_2 hf1_2 h02e h01e (Or.inl ⟨rfl, rfl⟩)
        · exact opp_helper e₁ e₀ h01.symm h12 h13 h02 h03 hf1_2 hf0_2
            (even_sub_of_not_even_sub h01e h02e) (fun h => h01e (even_sub_symm h)) (Or.inr ⟨rfl, rfl⟩)

private lemma step_6_card5 {E : Fin 6 → ℤ}
    (_hsum : ∑ i, E i = 0) (hpinc : PIncong 6 E) (_hnb : NonBlocking 6 E)
    (hstep : ∀ {a b : Fin 6}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 6 (intMix E a b) → NonBlocking 6 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (hlsum : (L.map (mult E)).sum = 6)
    (h5 : L.length = 5) : Mixable 2 (fun i => (E i : ℚ)) := by
  match L, h5, hnodup, hmem, hpair, hlsum with
  | [e₀, e₁, e₂, e₃, e₄], _, hnd, hm, hp, hs =>
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      List.nodup_nil, not_false_eq_true, and_true] at hnd
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      List.Pairwise.nil, false_implies, implies_true, and_true] at hp
    simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, add_zero] at hs
    have hf01 : mult E e₁ ≤ mult E e₀ := hp.1 e₁ (Or.inl rfl)
    have hf12 : mult E e₂ ≤ mult E e₁ := hp.2.1 e₂ (Or.inl rfl)
    have hf23 : mult E e₃ ≤ mult E e₂ := hp.2.2.1 e₃ (Or.inl rfl)
    have hf34 : mult E e₄ ≤ mult E e₃ := hp.2.2.2 e₄ rfl
    have hf4_pos : 1 ≤ mult E e₄ := by
      have := (mult_pos_iff E e₄).mpr ((hm e₄).mp (by simp)); omega
    have hf0_2 : mult E e₀ = 2 := by omega
    have hmult_other_le1 : ∀ w : ℤ, w ≠ e₀ → mult E w ≤ 1 := fun w hw0 => by
      by_cases hmw : w ∈ vals E
      · have := (hm w).mpr hmw
        simp only [List.mem_cons, List.not_mem_nil, or_false] at this
        rcases this with rfl | rfl | rfl | rfl | rfl <;> omega
      · have : mult E w = 0 := by by_contra h0; exact hmw ((mult_pos_iff E w).mp (by omega))
        omega
    by_cases hex : ∃ j : Fin 6, E j ≠ e₀ ∧ Even (e₀ - E j)
    · obtain ⟨b, hb0, hbev⟩ := hex
      obtain ⟨a, ha⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E e₀)
      have hab : a ≠ b := fun h => hb0 (h ▸ ha)
      have hneab : E a ≠ E b := by rw [ha]; exact hb0.symm
      have hevab : Even (E a - E b) := by rw [ha]; exact hbev
      have hp' := pIncong_of_nonSingleton hpinc hneab hevab (by rw [ha]; omega)
      have hnb' : NonBlocking 6 (intMix E a b) := by
        refine nonBlocking_of_mult_lt fun w => ?_
        by_cases hw0 : w = e₀
        · subst hw0; rw [← ha, mult_intMix_left E hab hneab hevab, ha]; omega
        by_cases hwb : w = E b
        · subst hwb; rw [mult_intMix_right E hab hneab hevab]; have := hmult_other_le1 (E b) hb0; omega
        by_cases hwm : w = (E a + E b) / 2
        · subst hwm; rw [mult_intMix_mid E hab hneab hevab]
          have := hmult_other_le1 ((E a + E b) / 2) (by rw [← ha]; exact mid_ne_left hneab hevab); omega
        · rw [mult_intMix_other E (by rw [ha]; exact hw0) hwb hwm]
          have := hmult_other_le1 w hw0; omega
      exact hstep hab hneab hevab hp' hnb'
    · -- All 4 singletons have opposite parity to e₀ (same parity as each other, pairwise distinct!)
      push Not at hex
      let S4 := Finset.univ.filter fun i : Fin 6 => E i ≠ e₀
      have hS4_card : S4.card = 4 := by
        have hcompl : S4 = Finset.univ \ (Finset.univ.filter fun i => E i = e₀) := by
          ext i; simp [S4]
        rw [hcompl, Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ,
          Fintype.card_fin]
        change 6 - mult E e₀ = 4; omega
      obtain ⟨a, haS, hsafe_a⟩ := exists_safe_in_three_of_single_odd_prime (by omega)
        (by decide : Nat.Prime 3) (by decide) (by decide : 3 ∣ 6)
        (fun q hq hq2 hq6 => odd_prime_dvd_6 hq hq2 hq6) hpinc (by omega : 3 ≤ S4.card)
      have hS4_inj : ∀ i ∈ S4, ∀ j ∈ S4, E i = E j → i = j := by
        intro i hi j hj heq
        by_contra hij
        have hsub : ({i, j} : Finset (Fin 6)) ⊆ Finset.univ.filter (fun k => E k = E i) := by
          intro k hk; simp only [Finset.mem_insert, Finset.mem_singleton] at hk
          rcases hk with rfl | rfl <;> simp [heq]
        have h2 := Finset.card_le_card hsub; rw [Finset.card_pair hij] at h2
        have := hmult_other_le1 (E i) (Finset.mem_filter.mp hi).2
        change 2 ≤ mult E (E i) at h2; omega
      -- In S4.erase a (card 3), pick two distinct b₁, b₂; at least one has (E a + E b)/2 ≠ e₀!
      have hcard3 : (S4.erase a).card = 3 := by rw [Finset.card_erase_of_mem haS]; omega
      obtain ⟨b₁, hb1⟩ := Finset.card_pos.mp (by omega : 0 < (S4.erase a).card)
      obtain ⟨b₂, hb2⟩ := Finset.card_pos.mp
        (by rw [Finset.card_erase_of_mem hb1]; omega : 0 < ((S4.erase a).erase b₁).card)
      have hb1a : b₁ ≠ a := (Finset.mem_erase.mp hb1).1
      have hb1S : b₁ ∈ S4 := (Finset.mem_erase.mp hb1).2
      have hb21 : b₂ ≠ b₁ := (Finset.mem_erase.mp hb2).1
      have hb2a : b₂ ≠ a := (Finset.mem_erase.mp (Finset.mem_erase.mp hb2).2).1
      have hb2S : b₂ ∈ S4 := (Finset.mem_erase.mp (Finset.mem_erase.mp hb2).2).2
      have ha0 : E a ≠ e₀ := (Finset.mem_filter.mp haS).2
      have finish5 : ∀ b : Fin 6, b ≠ a → b ∈ S4 → (E a + E b) / 2 ≠ e₀ →
          Mixable 2 (fun i => (E i : ℚ)) := by
        intro b hba hbS hne0
        have hb0 : E b ≠ e₀ := (Finset.mem_filter.mp hbS).2
        have hneab : E a ≠ E b := fun h => hba.symm (hS4_inj a haS b hbS h)
        have hevab : Even (E a - E b) := even_sub_of_not_even_sub (hex a ha0) (hex b hb0)
        have hp' := hsafe_a b hba.symm hevab
        have hnb' : NonBlocking 6 (intMix E a b) := by
          refine nonBlocking_of_mult_lt fun w => ?_
          by_cases hwa : w = E a
          · subst hwa; rw [mult_intMix_left E hba.symm hneab hevab]; have := hmult_other_le1 (E a) ha0; omega
          by_cases hwb : w = E b
          · subst hwb; rw [mult_intMix_right E hba.symm hneab hevab]; have := hmult_other_le1 (E b) hb0; omega
          by_cases hwm : w = (E a + E b) / 2
          · subst hwm; rw [mult_intMix_mid E hba.symm hneab hevab]
            have := hmult_other_le1 ((E a + E b) / 2) hne0; omega
          · rw [mult_intMix_other E hwa hwb hwm]
            by_cases hw0 : w = e₀; · subst hw0; omega
            have := hmult_other_le1 w hw0; omega
        exact hstep hba.symm hneab hevab hp' hnb'
      by_cases hm1 : (E a + E b₁) / 2 ≠ e₀
      · exact finish5 b₁ hb1a hb1S hm1
      · push Not at hm1
        have hm2 : (E a + E b₂) / 2 ≠ e₀ := by
          have hA := two_mul_mid (even_sub_of_not_even_sub (hex a ha0) (hex b₁ (Finset.mem_filter.mp hb1S).2))
          have hB := two_mul_mid (even_sub_of_not_even_sub (hex a ha0) (hex b₂ (Finset.mem_filter.mp hb2S).2))
          have hE12 : E b₁ ≠ E b₂ := fun h => hb21.symm (hS4_inj b₁ hb1S b₂ hb2S h)
          omega
        exact finish5 b₂ hb2a hb2S hm2

private lemma step_6_card6 {E : Fin 6 → ℤ}
    (_hsum : ∑ i, E i = 0) (hpinc : PIncong 6 E) (_hnb : NonBlocking 6 E)
    (hstep : ∀ {a b : Fin 6}, a ≠ b → E a ≠ E b → Even (E a - E b) →
      PIncong 6 (intMix E a b) → NonBlocking 6 (intMix E a b) →
      Mixable 2 (fun i => (E i : ℚ)))
    (L : List ℤ) (_hnodup : L.Nodup) (hlen : L.length = (vals E).card)
    (_hmem : ∀ v, v ∈ L ↔ v ∈ vals E)
    (_hpair : L.Pairwise (fun u v => mult E v ≤ mult E u)) (_hlsum : (L.map (mult E)).sum = 6)
    (h6 : L.length = 6) : Mixable 2 (fun i => (E i : ℚ)) := by
  have hinj : Function.Injective E := by
    have hcard6 : (Finset.univ.image E).card = (Finset.univ : Finset (Fin 6)).card := by
      simp only [Finset.card_univ, Fintype.card_fin]
      change (vals E).card = 6; omega
    intro i j hij
    exact Finset.injOn_of_card_image_eq hcard6 (Finset.mem_univ i) (Finset.mem_univ j) hij
  have hmult1 : ∀ v : ℤ, mult E v ≤ 1 := fun v => by
    by_contra h
    obtain ⟨a, b, hab, ha, hb⟩ := exists_two_indices_of_two_le_mult (by omega : 2 ≤ mult E v)
    exact hab (hinj (ha.trans hb.symm))
  let Ev := Finset.univ.filter fun i : Fin 6 => Even (E i)
  let Od := Finset.univ.filter fun i : Fin 6 => ¬ Even (E i)
  have hEvOd : Ev.card + Od.card = 6 := by
    have h := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin 6)))
      (p := fun i => Even (E i))
    simpa [Ev, Od] using h
  obtain ⟨S, hS3, hSpar⟩ : ∃ S : Finset (Fin 6), 3 ≤ S.card ∧ ∀ i ∈ S, ∀ j ∈ S, Even (E i - E j) := by
    by_cases hEv3 : 3 ≤ Ev.card
    · refine ⟨Ev, hEv3, fun i hi j hj => (even_sub_iff _ _).mpr
        ⟨fun _ => (Finset.mem_filter.mp hj).2, fun _ => (Finset.mem_filter.mp hi).2⟩⟩
    · refine ⟨Od, by omega, fun i hi j hj => ?_⟩
      simp only [Od, Finset.mem_filter, Finset.mem_univ, true_and] at hi hj
      exact (even_sub_iff _ _).mpr ⟨fun h => absurd h hi, fun h => absurd h hj⟩
  obtain ⟨a, haS, hsafe_a⟩ := exists_safe_in_three_of_single_odd_prime (by omega)
    (by decide : Nat.Prime 3) (by decide) (by decide : 3 ∣ 6)
    (fun q hq hq2 hq6 => odd_prime_dvd_6 hq hq2 hq6) hpinc hS3
  obtain ⟨b, hb⟩ := Finset.card_pos.mp (by rw [Finset.card_erase_of_mem haS]; omega : 0 < (S.erase a).card)
  have hba : b ≠ a := (Finset.mem_erase.mp hb).1
  have hbS : b ∈ S := (Finset.mem_erase.mp hb).2
  have hneab : E a ≠ E b := fun h => hba.symm (hinj h)
  have hevab : Even (E a - E b) := hSpar a haS b hbS
  have hp' := hsafe_a b hba.symm hevab
  have hnb' : NonBlocking 6 (intMix E a b) := by
    refine nonBlocking_of_mult_lt fun w => ?_
    by_cases hwa : w = E a
    · subst hwa; rw [mult_intMix_left E hba.symm hneab hevab]; have := hmult1 (E a); omega
    by_cases hwb : w = E b
    · subst hwb; rw [mult_intMix_right E hba.symm hneab hevab]; have := hmult1 (E b); omega
    by_cases hwm : w = (E a + E b) / 2
    · subst hwm; rw [mult_intMix_mid E hba.symm hneab hevab]; have := hmult1 ((E a + E b) / 2); omega
    · rw [mult_intMix_other E hwa hwb hwm]; have := hmult1 w; omega
  exact hstep hba.symm hneab hevab hp' hnb'


private lemma mixable_of_inv_6 :
    ∀ (M : ℕ) (E : Fin 6 → ℤ), psi E ≤ M → ∑ i, E i = 0 → PIncong 6 E →
      NonBlocking 6 E → Mixable 2 (fun i => (E i : ℚ)) := by
  intro M
  induction M with
  | zero =>
    intro E hpsi _ _ _
    refine ⟨fun i => (E i : ℚ), Relation.ReflTransGen.refl, fun i j => ?_⟩
    have h0 : ∀ k : Fin 6, E k = 0 := fun k => by
      have hk : (E k * E k).natAbs = 0 := by
        have hle := Finset.single_le_sum (f := fun i : Fin 6 => (E i * E i).natAbs)
          (fun _ _ => Nat.zero_le _) (Finset.mem_univ k)
        change psi E ≤ 0 at hpsi; unfold psi at hpsi; omega
      exact mul_self_eq_zero.mp (Int.natAbs_eq_zero.mp hk)
    dsimp only; rw [h0 i, h0 j]
  | succ M ih =>
    intro E hpsi hsum hpinc hnb
    by_cases hcard2 : (vals E).card ≤ 2
    · exact mixable_of_card_vals_le_two (by omega) E hsum hpinc hcard2
    have hstep : ∀ {a b : Fin 6}, a ≠ b → E a ≠ E b → Even (E a - E b) →
        PIncong 6 (intMix E a b) → NonBlocking 6 (intMix E a b) →
        Mixable 2 (fun i => (E i : ℚ)) := fun {a b} hab hne hev hp' hnb' =>
      mixable_of_intMix hab hev (ih (intMix E a b)
        (Nat.le_of_lt_succ ((intMix_psi_lt E hab hne hev).trans_le hpsi))
        (by rw [intMix_sum E hab hev, hsum]) hp' hnb')
    obtain ⟨L, hnodup, hlen, hmem, hpair, hlsum⟩ := sorted_vals E
    have hLmax : L.length ≤ 6 := by
      rw [hlen]; exact (Finset.card_image_le).trans (by simp)
    rcases (show L.length = 3 ∨ L.length = 4 ∨ L.length = 5 ∨ L.length = 6 by omega) with
      h3 | h4 | h5 | h6
    · exact step_6_card3 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h3
    · exact step_6_card4 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h4
    · exact step_6_card5 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h5
    · exact step_6_card6 hsum hpinc hnb hstep L hnodup hlen hmem hpair hlsum h6

/-! ### Part 7: Assembly into `H1` -/

private lemma pIncong_of_rad_dvd_two {n : ℕ} {v : Fin n → ℤ}
    (hnc : ∃ i j : Fin n, v i ≠ v j) (hrad : rad (G v) ∣ 2) :
    PIncong n (fun i => 2 * v i) := by
  intro p hp hp2 _
  by_contra hall
  push Not at hall
  have hv_div : ∀ i j : Fin n, (p : ℤ) ∣ v i - v j := by
    intro i j
    have h2v : (p : ℤ) ∣ 2 * (v i - v j) := by
      have := hall i j
      rwa [show 2 * v i - 2 * v j = 2 * (v i - v j) by ring] at this
    have hpz : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
    rcases hpz.dvd_or_dvd h2v with h2 | hv
    · have : p ∣ 2 := by exact_mod_cast h2
      have := (Nat.dvd_prime Nat.prime_two).mp this
      rcases this with rfl | rfl
      · exact absurd rfl hp.ne_one
      · exact absurd rfl hp2
    · exact hv
  have hpG : p ∣ G v := by
    unfold G
    refine Finset.dvd_gcd fun q _ => ?_
    exact Int.natCast_dvd.mp (hv_div q.1 q.2)
  have hGne0 : G v ≠ 0 := by
    obtain ⟨i, j, hij⟩ := hnc
    intro h0
    have hd : G v ∣ (v i - v j).natAbs :=
      Finset.gcd_dvd (f := fun q : Fin n × Fin n => (v q.1 - v q.2).natAbs) (Finset.mem_univ (i, j))
    rw [h0, zero_dvd_iff, Int.natAbs_eq_zero, sub_eq_zero] at hd
    exact hij hd
  have hpmem : p ∈ (G v).primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpG, hGne0⟩
  have hprad : p ∣ rad (G v) := Finset.dvd_prod_of_mem (fun q => q) hpmem
  have hp2dvd : p ∣ 2 := hprad.trans hrad
  rcases (Nat.dvd_prime Nat.prime_two).mp hp2dvd with rfl | rfl
  · exact hp.ne_one rfl
  · exact hp2 rfl

private lemma main_proof : H1 := by
  intro n hn _ x hx v hv hrad
  obtain ⟨⟨c, hc0, hc⟩, _⟩ := hv
  have hv_sum : ∑ i : Fin n, v i = 0 := by
    have hq : c * ∑ i : Fin n, (v i : ℚ) = 0 := by
      rw [Finset.mul_sum]
      have h1 : ∑ i : Fin n, c * (v i : ℚ) = ∑ i : Fin n, (x i - mean x) :=
        Finset.sum_congr rfl fun i _ => (hc i).symm
      rw [h1, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mean]
      have hn' : (n : ℚ) ≠ 0 := by exact_mod_cast (by omega : n ≠ 0)
      field_simp
      ring
    have hsumq : (∑ i : Fin n, v i : ℤ) = (0 : ℚ) := by
      push_cast
      exact (mul_eq_zero.mp hq).resolve_left hc0
    exact_mod_cast hsumq
  have hv_nc : ∃ i j : Fin n, v i ≠ v j := by
    obtain ⟨i, j, hij⟩ := hx
    refine ⟨i, j, fun h => hij ?_⟩
    have hi := hc i; have hj := hc j; rw [h] at hi
    linarith
  let E : Fin n → ℤ := fun i => 2 * v i
  have hE_sum : ∑ i : Fin n, E i = 0 := by
    simp only [E, ← Finset.mul_sum, hv_sum, mul_zero]
  have hE_pinc : PIncong n E := pIncong_of_rad_dvd_two hv_nc hrad
  have hE_even : ∀ i : Fin n, Even (E i) := fun i => ⟨v i, by simp [E]; ring⟩
  have hE_nc : ∃ i j : Fin n, E i ≠ E j := by
    obtain ⟨i, j, hij⟩ := hv_nc
    exact ⟨i, j, by simp [E]; omega⟩
  have hEmix : Mixable 2 (fun i => (E i : ℚ)) := by
    rcases (show n = 5 ∨ n = 6 ∨ 7 ≤ n by omega) with rfl | rfl | hn7
    · refine mixable_of_inv_5 (psi E) E le_rfl hE_sum hE_pinc ?_
      intro a ha
      obtain ⟨i, j, hij⟩ := hE_nc
      by_cases hi : E i = a
      · exact ⟨j, fun h => hij (hi.trans h.symm),
          (even_sub_iff _ _).mpr ⟨fun _ => hi ▸ hE_even i, fun _ => hE_even j⟩⟩
      · exact ⟨i, hi, (even_sub_iff _ _).mpr ⟨fun _ => by
            obtain ⟨k, hk⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E a)
            exact hk ▸ hE_even k, fun _ => hE_even i⟩⟩
    · refine mixable_of_inv_6 (psi E) E le_rfl hE_sum hE_pinc ?_
      intro a ha
      obtain ⟨i, j, hij⟩ := hE_nc
      by_cases hi : E i = a
      · exact ⟨j, fun h => hij (hi.trans h.symm),
          (even_sub_iff _ _).mpr ⟨fun _ => hi ▸ hE_even i, fun _ => hE_even j⟩⟩
      · exact ⟨i, hi, (even_sub_iff _ _).mpr ⟨fun _ => by
            obtain ⟨k, hk⟩ := exists_eq_of_mult_pos (by omega : 0 < mult E a)
            exact hk ▸ hE_even k, fun _ => hE_even i⟩⟩
    · exact mixable_of_even_ge7 hn7 E hE_sum hE_pinc hE_even hE_nc
  have haff : (fun i : Fin n => (2 / c) * x i + (-(2 / c) * mean x)) = fun i => (E i : ℚ) := by
    funext i
    have hci := hc i
    simp only [E]
    push_cast
    have : (2 / c) * (x i - mean x) = 2 * (v i : ℚ) := by rw [hci]; field_simp
    linarith
  refine mixable_of_affine (by omega : 2 ≠ 0) (2 / c) (-(2 / c) * mean x) x ?_ (div_ne_zero (by norm_num) hc0)
  rw [haff]
  exact hEmix

end OMA.BinaryMixability

theorem OMA.solution :
    OMA.R_the_sharp_dimension_threshold_for_finite_k_ary_averaging_p_0027_R1_H1_R1.H1 :=
  OMA.BinaryMixability.main_proof
