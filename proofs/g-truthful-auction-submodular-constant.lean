import OMAStatements.S_g_truthful_auction_submodular_constant

namespace OMA.P_g_truthful_auction_submodular_constant

open OMA.S_g_truthful_auction_submodular_constant

private lemma alloc_eq {n m : ℕ} {a b : Allocation n m} (h : a.bundle = b.bundle) : a = b := by
  cases a
  cases b
  simp only [Allocation.mk.injEq]
  exact h

/-! ### Submodular valuation lemmas -/

private lemma submod_nonneg {m : ℕ} {v : Valuation m}
    (hv : IsNormalizedMonotoneSubmodular v) (S : Finset (Fin m)) : 0 ≤ v S := by
  rw [← hv.1]
  exact hv.2.1 ∅ S (Finset.empty_subset S)

private lemma submod_subadditive {m : ℕ} {v : Valuation m}
    (hv : IsNormalizedMonotoneSubmodular v) (S T : Finset (Fin m)) :
    v (S ∪ T) ≤ v S + v T := by
  have h1 := hv.2.2 S T
  have h2 := submod_nonneg hv (S ∩ T)
  linarith

private lemma submod_le_sum_singletons {m : ℕ} {v : Valuation m}
    (hv : IsNormalizedMonotoneSubmodular v) (S : Finset (Fin m)) :
    v S ≤ ∑ j ∈ S, v {j} := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [hv.1]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    have h1 : insert a s = {a} ∪ s := by ext x; simp
    rw [h1]
    linarith [submod_subadditive hv {a} s]

private lemma submod_diminishing {m : ℕ} {v : Valuation m}
    (hv : IsNormalizedMonotoneSubmodular v) {S T : Finset (Fin m)} {j : Fin m}
    (hST : S ⊆ T) (hjT : j ∉ T) :
    v (insert j T) - v T ≤ v (insert j S) - v S := by
  classical
  have h1 := hv.2.2 (insert j S) T
  have hunion : insert j S ∪ T = insert j T := by
    ext x
    simp only [Finset.mem_union, Finset.mem_insert]
    exact ⟨fun h => h.elim (fun h' => h'.elim Or.inl (fun hx => Or.inr (hST hx))) Or.inr,
      fun h => h.elim (fun hx => Or.inl (Or.inl hx)) Or.inr⟩
  have hinter : insert j S ∩ T = S := by
    ext x
    simp only [Finset.mem_inter, Finset.mem_insert]
    exact ⟨fun ⟨ha, hb⟩ => ha.elim (fun hx => absurd (hx ▸ hb) hjT) id,
      fun hx => ⟨Or.inr hx, hST hx⟩⟩
  rw [hunion, hinter] at h1
  linarith

/-! ### Part 1: Randomized 1-query mechanism -/

private noncomputable def dictatorMech {n m : ℕ} (i : Fin n) : DeterministicMechanism n m where
  alloc v :=
    { bundle := fun k => by
        classical
        exact if k = i ∧ 0 ≤ v i Finset.univ then Finset.univ else ∅
      disjoint := fun a b hab => by
        classical
        by_cases ha : a = i
        · have hb : b ≠ i := fun h => hab (ha.trans h.symm)
          simp [hb]
        · simp [ha] }
  pay _ _ := 0

private lemma dictatorMech_query {n m : ℕ} (i : Fin n) :
    ValueQueryBounded (dictatorMech (m := m) i) 1 := by
  refine ⟨{Finset.univ}, by simp, fun v₁ v₂ h => ?_⟩
  have hv : v₁ i Finset.univ = v₂ i Finset.univ := h i Finset.univ (by simp)
  refine ⟨alloc_eq ?_, rfl⟩
  funext k
  simp [dictatorMech, hv]

private lemma dictatorMech_dsic {n m : ℕ} (i : Fin n) :
    IsDSIC (dictatorMech (m := m) i) := by
  classical
  intro v hv0 k v'
  by_cases hki : k = i
  · subst hki
    simp only [dictatorMech, true_and, Function.update_self, sub_zero]
    by_cases h0 : 0 ≤ v k Finset.univ
    · by_cases h' : 0 ≤ v' Finset.univ
      · simp [h0, h']
      · simp [h0, h', hv0 k]
    · by_cases h' : 0 ≤ v' Finset.univ
      · simp [h0, h', hv0 k]; linarith
      · simp [h0, h', hv0 k]
  · simp [dictatorMech, hki]

private lemma dictatorMech_ir {n m : ℕ} (i : Fin n) :
    IsIndividuallyRational (dictatorMech (m := m) i) := by
  classical
  intro v hv0 k
  refine ⟨?_, le_rfl⟩
  simp only [dictatorMech, sub_zero]
  by_cases hk : k = i ∧ 0 ≤ v i Finset.univ
  · rcases hk with ⟨rfl, h0⟩
    simp [h0]
  · simp [hk, hv0 k]

private lemma dictatorMech_welfare {n m : ℕ} (i : Fin n)
    (v : Fin n → Valuation m) (hv : ∀ k, IsNormalizedMonotoneSubmodular (v k)) :
    welfare v ((dictatorMech i).alloc v) = v i Finset.univ := by
  classical
  have h0 : 0 ≤ v i Finset.univ := submod_nonneg (hv i) Finset.univ
  simp only [welfare, dictatorMech, h0, and_true]
  rw [Finset.sum_eq_single i]
  · simp
  · intro k _ hki
    simp [hki, (hv k).1]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

private noncomputable def maxOther {n : ℕ} (b : Fin n → ℝ) (i : Fin n) : ℝ := by
  classical
  exact ((Finset.univ.erase i).image b ∪ {0}).max' (by simp)

private lemma maxOther_nonneg {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    0 ≤ maxOther b i := by
  classical
  exact Finset.le_max' _ 0 (by simp)

private lemma le_maxOther {n : ℕ} (b : Fin n → ℝ) {i k : Fin n} (hki : k ≠ i) :
    b k ≤ maxOther b i := by
  classical
  exact Finset.le_max' _ (b k) (Finset.mem_union_left _ (Finset.mem_image.mpr ⟨k, Finset.mem_erase.mpr ⟨hki, Finset.mem_univ k⟩, rfl⟩))

private lemma maxOther_eq_or {n : ℕ} (b : Fin n → ℝ) (i : Fin n) :
    maxOther b i = 0 ∨ ∃ k : Fin n, k ≠ i ∧ maxOther b i = b k := by
  classical
  have hmem := Finset.max'_mem ((Finset.univ.erase i).image b ∪ {0}) (by simp)
  rcases Finset.mem_union.mp hmem with h1 | h2
  · rcases Finset.mem_image.mp h1 with ⟨k, hk, hbk⟩
    exact Or.inr ⟨k, (Finset.mem_erase.mp hk).1, hbk.symm⟩
  · exact Or.inl (Finset.mem_singleton.mp h2)

private lemma maxOther_update {n : ℕ} (b : Fin n → ℝ) (i : Fin n) (x : ℝ) :
    maxOther (Function.update b i x) i = maxOther b i := by
  classical
  unfold maxOther
  congr 1
  congr 1
  ext y
  simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true]
  constructor
  · rintro ⟨k, hki, rfl⟩
    exact ⟨k, hki, (Function.update_of_ne hki x b).symm⟩
  · rintro ⟨k, hki, rfl⟩
    exact ⟨k, hki, Function.update_of_ne hki x b⟩

private noncomputable def winner {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) : Fin n :=
  Classical.choose (Finset.exists_max_image Finset.univ b ⟨⟨0, hn⟩, Finset.mem_univ _⟩)

private lemma winner_spec {n : ℕ} (hn : 0 < n) (b : Fin n → ℝ) (k : Fin n) :
    b k ≤ b (winner hn b) :=
  (Classical.choose_spec (Finset.exists_max_image Finset.univ b ⟨⟨0, hn⟩, Finset.mem_univ _⟩)).2
    k (Finset.mem_univ k)

private def itemBids {n m : ℕ} (j : Fin m) (v : Fin n → Valuation m) : Fin n → ℝ :=
  fun i => v i {j}

private noncomputable def singleItemVCG {n m : ℕ} (hn : 0 < n) (j : Fin m) :
    DeterministicMechanism n m where
  alloc v :=
    { bundle := fun k => by
        classical
        exact if k = winner hn (itemBids j v) ∧ 0 ≤ itemBids j v (winner hn (itemBids j v))
          then {j} else ∅
      disjoint := fun a b hab => by
        classical
        by_cases ha : a = winner hn (itemBids j v)
        · have hb : b ≠ winner hn (itemBids j v) := fun h => hab (ha.trans h.symm)
          simp [hb]
        · simp [ha] }
  pay v k := by
    classical
    exact if k = winner hn (itemBids j v) ∧ 0 ≤ itemBids j v (winner hn (itemBids j v))
      then maxOther (itemBids j v) k else 0

private lemma singleItemVCG_query {n m : ℕ} (hn : 0 < n) (j : Fin m) :
    ValueQueryBounded (singleItemVCG hn j) 1 := by
  refine ⟨{{j}}, by simp, fun v₁ v₂ h => ?_⟩
  have hb : itemBids j v₁ = itemBids j v₂ := by
    funext i
    exact h i {j} (by simp)
  refine ⟨alloc_eq ?_, ?_⟩
  · funext k
    simp [singleItemVCG, hb]
  · funext k
    simp [singleItemVCG, hb]

private lemma singleItemVCG_util {n m : ℕ} (hn : 0 < n) (j : Fin m)
    (v : Fin n → Valuation m) (hv0 : ∀ k, v k ∅ = 0) (i : Fin n) :
    v i (((singleItemVCG hn j).alloc v).bundle i) - (singleItemVCG hn j).pay v i =
      max (itemBids j v i - maxOther (itemBids j v) i) 0 := by
  classical
  set b := itemBids j v
  by_cases hwin : i = winner hn b ∧ 0 ≤ b (winner hn b)
  · rcases hwin with ⟨hiw, h0⟩
    have hmo : maxOther b i ≤ b i := by
      rcases maxOther_eq_or b i with hzero | ⟨k, _, hk⟩
      · rw [hzero, hiw]; exact h0
      · rw [hk, hiw]; exact winner_spec hn b k
    have hcond : i = winner hn b ∧ 0 ≤ b (winner hn b) := ⟨hiw, h0⟩
    have h1 : ((singleItemVCG hn j).alloc v).bundle i = {j} := by simp [singleItemVCG, b, hcond]
    have h2 : (singleItemVCG hn j).pay v i = maxOther b i := by simp [singleItemVCG, b, hcond]
    rw [h1, h2]
    change b i - maxOther b i = max (b i - maxOther b i) 0
    exact (max_eq_left (sub_nonneg.mpr hmo)).symm
  · have hle : b i ≤ maxOther b i := by
      by_cases hiw : i = winner hn b
      · have hneg : ¬ (0 ≤ b (winner hn b)) := fun h => hwin ⟨hiw, h⟩
        have hmo0 : 0 ≤ maxOther b i := maxOther_nonneg b i
        rw [hiw] at hmo0 ⊢
        linarith
      · have hw : winner hn b ≠ i := fun h => hiw h.symm
        exact le_trans (winner_spec hn b i) (le_maxOther b hw)
    have h1 : ((singleItemVCG hn j).alloc v).bundle i = ∅ := by simp [singleItemVCG, b, hwin]
    have h2 : (singleItemVCG hn j).pay v i = 0 := by simp [singleItemVCG, b, hwin]
    rw [h1, h2, hv0 i, sub_zero]
    exact (max_eq_right (sub_nonpos.mpr hle)).symm

private lemma singleItemVCG_dsic {n m : ℕ} (hn : 0 < n) (j : Fin m) :
    IsDSIC (singleItemVCG hn j) := by
  classical
  intro v hv0 i v'
  rw [singleItemVCG_util hn j v hv0 i]
  set b := itemBids j v
  set v'' := Function.update v i v'
  have hb' : itemBids j v'' = Function.update b i (v' {j}) := by
    funext k
    by_cases hki : k = i
    · subst hki; simp [itemBids, v'', b]
    · simp [itemBids, v'', b, hki]
  have hmo : maxOther (itemBids j v'') i = maxOther b i := by
    rw [hb', maxOther_update]
  by_cases hwin : i = winner hn (itemBids j v'') ∧ 0 ≤ itemBids j v'' (winner hn (itemBids j v''))
  · have h1 : ((singleItemVCG hn j).alloc v'').bundle i = {j} := by simp [singleItemVCG, hwin]
    have h2 : (singleItemVCG hn j).pay v'' i = maxOther (itemBids j v'') i := by simp [singleItemVCG, hwin]
    rw [h1, h2, hmo]
    exact le_max_left (b i - maxOther b i) 0
  · have h1 : ((singleItemVCG hn j).alloc v'').bundle i = ∅ := by simp [singleItemVCG, hwin]
    have h2 : (singleItemVCG hn j).pay v'' i = 0 := by simp [singleItemVCG, hwin]
    rw [h1, h2, hv0 i, sub_zero]
    exact le_max_right (b i - maxOther b i) 0

private lemma singleItemVCG_ir {n m : ℕ} (hn : 0 < n) (j : Fin m) :
    IsIndividuallyRational (singleItemVCG hn j) := by
  classical
  intro v hv0 i
  refine ⟨?_, ?_⟩
  · rw [singleItemVCG_util hn j v hv0 i]
    exact le_max_right _ 0
  · simp only [singleItemVCG]
    split_ifs
    · exact maxOther_nonneg _ i
    · exact le_rfl

private lemma singleItemVCG_welfare {n m : ℕ} (hn : 0 < n) (j : Fin m)
    (v : Fin n → Valuation m) (hv : ∀ k, IsNormalizedMonotoneSubmodular (v k)) :
    welfare v ((singleItemVCG hn j).alloc v) = v (winner hn (itemBids j v)) {j} := by
  classical
  set w := winner hn (itemBids j v)
  have h0 : 0 ≤ itemBids j v w := submod_nonneg (hv w) {j}
  unfold welfare
  rw [Finset.sum_eq_single w]
  · have hbw : ((singleItemVCG hn j).alloc v).bundle w = {j} := by
      simp [singleItemVCG, w, h0]
    rw [hbw]
  · intro k _ hkw
    have hbk : ((singleItemVCG hn j).alloc v).bundle k = ∅ := by
      simp [singleItemVCG, w, hkw]
    rw [hbk, (hv k).1]
  · intro hw
    exact absurd (Finset.mem_univ w) hw

private lemma sum_fin_add_equiv {n m : ℕ} (f : Fin n ⊕ Fin m → ℝ) :
    ∑ r : Fin (n + m), f (finSumFinEquiv.symm r) =
      (∑ i : Fin n, f (Sum.inl i)) + ∑ j : Fin m, f (Sum.inr j) := by
  rw [Fintype.sum_equiv finSumFinEquiv.symm _ f (fun _ => rfl), Fintype.sum_sum_type]

private noncomputable def randMech {n m : ℕ} (hn : 0 < n) (hm : 0 < m) :
    RandomizedMechanism n m where
  k := n + m
  weight r :=
    match finSumFinEquiv.symm r with
    | Sum.inl _ => 1 / (2 * (n : ℝ))
    | Sum.inr _ => 1 / (2 * (m : ℝ))
  mech r :=
    match finSumFinEquiv.symm r with
    | Sum.inl i => dictatorMech i
    | Sum.inr j => singleItemVCG hn j
  weight_nonneg r := by
    cases finSumFinEquiv.symm r <;> positivity
  weight_sum := by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hn)
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hm)
    let f : Fin n ⊕ Fin m → ℝ := fun s =>
      match s with
      | Sum.inl _ => 1 / (2 * (n : ℝ))
      | Sum.inr _ => 1 / (2 * (m : ℝ))
    change ∑ r : Fin (n + m), f (finSumFinEquiv.symm r) = 1
    rw [sum_fin_add_equiv f]
    simp only [f, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    field_simp
    ring

private lemma part1 (n m : ℕ) (hn : 0 < n) (hm : 0 < m) :
    ∃ R : RandomizedMechanism n m,
      IsUniversallyTruthful R ∧
      (∀ r, ValueQueryBounded (R.mech r) 1) ∧
      ∀ (v : Fin n → Valuation m),
        (∀ i, IsNormalizedMonotoneSubmodular (v i)) →
        ∀ (opt : Allocation n m),
          ((1 / (n : ℝ) + 1 / (m : ℝ)) / 2) * welfare v opt ≤ expWelfare R v := by
  refine ⟨randMech hn hm, ?_, ?_, ?_⟩
  · intro r
    simp only [randMech]
    cases finSumFinEquiv.symm r with
    | inl i => exact ⟨dictatorMech_dsic i, dictatorMech_ir i⟩
    | inr j => exact ⟨singleItemVCG_dsic hn j, singleItemVCG_ir hn j⟩
  · intro r
    simp only [randMech]
    cases finSumFinEquiv.symm r with
    | inl i => exact dictatorMech_query i
    | inr j => exact singleItemVCG_query hn j
  · intro v hv opt
    classical
    let f : Fin n ⊕ Fin m → ℝ := fun s =>
      match s with
      | Sum.inl i => (1 / (2 * (n : ℝ))) * welfare v ((dictatorMech i).alloc v)
      | Sum.inr j => (1 / (2 * (m : ℝ))) * welfare v ((singleItemVCG hn j).alloc v)
    have hexp : expWelfare (randMech hn hm) v =
        (1 / (2 * (n : ℝ))) * (∑ i : Fin n, welfare v ((dictatorMech i).alloc v)) +
        (1 / (2 * (m : ℝ))) * (∑ j : Fin m, welfare v ((singleItemVCG hn j).alloc v)) := by
      have h1 : expWelfare (randMech hn hm) v = ∑ r : Fin (n + m), f (finSumFinEquiv.symm r) := by
        unfold expWelfare
        refine Finset.sum_congr rfl fun r _ => ?_
        simp only [randMech]
        cases finSumFinEquiv.symm r <;> simp [f]
      rw [h1, sum_fin_add_equiv f]
      simp only [f, ← Finset.mul_sum]
    rw [hexp]
    have hdict : welfare v opt ≤ ∑ i : Fin n, welfare v ((dictatorMech i).alloc v) := by
      change ∑ i : Fin n, v i (opt.bundle i) ≤ ∑ i : Fin n, welfare v ((dictatorMech i).alloc v)
      refine Finset.sum_le_sum fun i _ => ?_
      rw [dictatorMech_welfare i v hv]
      exact (hv i).2.1 (opt.bundle i) Finset.univ (Finset.subset_univ _)
    have hvcg : welfare v opt ≤ ∑ j : Fin m, welfare v ((singleItemVCG hn j).alloc v) := by
      set M : Fin m → ℝ := fun j => welfare v ((singleItemVCG hn j).alloc v)
      have hM_ge : ∀ (i : Fin n) (j : Fin m), v i {j} ≤ M j := by
        intro i j
        simp only [M, singleItemVCG_welfare hn j v hv]
        exact winner_spec hn (itemBids j v) i
      have hM_nonneg : ∀ j : Fin m, 0 ≤ M j := by
        intro j
        exact le_trans (submod_nonneg (hv ⟨0, hn⟩) {j}) (hM_ge ⟨0, hn⟩ j)
      have hstep1 : welfare v opt ≤ ∑ i : Fin n, ∑ j ∈ opt.bundle i, M j := by
        unfold welfare
        refine Finset.sum_le_sum fun i _ => ?_
        exact le_trans (submod_le_sum_singletons (hv i) (opt.bundle i))
          (Finset.sum_le_sum fun j _ => hM_ge i j)
      have hstep2 : ∑ i : Fin n, ∑ j ∈ opt.bundle i, M j =
          ∑ j ∈ Finset.univ.biUnion opt.bundle, M j := by
        symm
        exact Finset.sum_biUnion fun a _ b _ hab => opt.disjoint a b hab
      have hstep3 : ∑ j ∈ Finset.univ.biUnion opt.bundle, M j ≤ ∑ j : Fin m, M j :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun j _ _ => hM_nonneg j)
      exact le_trans hstep1 (hstep2 ▸ hstep3)
    have h1 : (1 / (2 * (n : ℝ))) * welfare v opt ≤
        (1 / (2 * (n : ℝ))) * ∑ i : Fin n, welfare v ((dictatorMech i).alloc v) :=
      mul_le_mul_of_nonneg_left hdict (by positivity)
    have h2 : (1 / (2 * (m : ℝ))) * welfare v opt ≤
        (1 / (2 * (m : ℝ))) * ∑ j : Fin m, welfare v ((singleItemVCG hn j).alloc v) :=
      mul_le_mul_of_nonneg_left hvcg (by positivity)
    have hcoeff : ((1 / (n : ℝ) + 1 / (m : ℝ)) / 2) * welfare v opt =
        (1 / (2 * (n : ℝ))) * welfare v opt + (1 / (2 * (m : ℝ))) * welfare v opt := by
      ring
    linarith

/-! ### Part 2: Balanced static posted-price theorem -/

private def preSet {n m : ℕ} (opt : Allocation n m) (i : Fin n) (j : Fin m) : Finset (Fin m) :=
  (opt.bundle i).filter (· < j)

private def ltSet {m : ℕ} (S : Finset (Fin m)) (k : ℕ) : Finset (Fin m) :=
  S.filter (fun x : Fin m => x.1 < k)

private lemma ltSet_zero {m : ℕ} (S : Finset (Fin m)) : ltSet S 0 = ∅ := by
  ext x; simp [ltSet]

private lemma ltSet_full {m : ℕ} (S : Finset (Fin m)) : ltSet S m = S := by
  ext x; simp [ltSet]

private lemma preSet_eq_ltSet {n m : ℕ} (opt : Allocation n m) (i : Fin n) {k : ℕ} (hk : k < m) :
    preSet opt i ⟨k, hk⟩ = ltSet (opt.bundle i) k := by
  ext x
  simp [preSet, ltSet, Fin.lt_def]

private lemma ltSet_succ_of_mem {m : ℕ} {S : Finset (Fin m)} {k : ℕ} (hk : k < m)
    (hmem : (⟨k, hk⟩ : Fin m) ∈ S) :
    ltSet S (k + 1) = insert ⟨k, hk⟩ (ltSet S k) := by
  ext x
  simp only [ltSet, Finset.mem_filter, Finset.mem_insert]
  constructor
  · rintro ⟨hxS, hxk⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hxk with hlt | heq
    · exact Or.inr ⟨hxS, hlt⟩
    · exact Or.inl (Fin.ext heq)
  · rintro (rfl | ⟨hxS, hlt⟩)
    · exact ⟨hmem, Nat.lt_succ_self k⟩
    · exact ⟨hxS, Nat.lt_succ_of_lt hlt⟩

private lemma ltSet_succ_of_not_mem {m : ℕ} {S : Finset (Fin m)} {k : ℕ} (hk : k < m)
    (hnot : (⟨k, hk⟩ : Fin m) ∉ S) :
    ltSet S (k + 1) = ltSet S k := by
  ext x
  simp only [ltSet, Finset.mem_filter]
  constructor
  · rintro ⟨hxS, hxk⟩
    rcases Nat.lt_succ_iff_lt_or_eq.mp hxk with hlt | heq
    · exact ⟨hxS, hlt⟩
    · have hx : x = ⟨k, hk⟩ := Fin.ext heq
      exact absurd (hx ▸ hxS) hnot
  · rintro ⟨hxS, hlt⟩
    exact ⟨hxS, Nat.lt_succ_of_lt hlt⟩

private lemma not_mem_ltSet {m : ℕ} (S : Finset (Fin m)) {k : ℕ} (hk : k < m) :
    (⟨k, hk⟩ : Fin m) ∉ ltSet S k := by
  simp [ltSet]

private noncomputable def optPrice {n m : ℕ} (v : Fin n → Valuation m) (opt : Allocation n m)
    (j : Fin m) : ℝ := by
  classical
  exact if h : ∃ i : Fin n, j ∈ opt.bundle i then
    let i := Classical.choose h
    (1 / 2 : ℝ) * (v i (insert j (preSet opt i j)) - v i (preSet opt i j))
  else 0

private lemma optPrice_eq_of_mem {n m : ℕ} (v : Fin n → Valuation m) (opt : Allocation n m)
    {i : Fin n} {j : Fin m} (hj : j ∈ opt.bundle i) :
    optPrice v opt j = (1 / 2 : ℝ) * (v i (insert j (preSet opt i j)) - v i (preSet opt i j)) := by
  classical
  have hex : ∃ i' : Fin n, j ∈ opt.bundle i' := ⟨i, hj⟩
  simp only [optPrice, dif_pos hex]
  have hi' : Classical.choose hex = i := by
    by_contra hne
    exact Finset.disjoint_left.mp (opt.disjoint _ _ hne) (Classical.choose_spec hex) hj
  rw [hi']

private lemma optPrice_nonneg {n m : ℕ} (v : Fin n → Valuation m)
    (hv : ∀ i, IsNormalizedMonotoneSubmodular (v i)) (opt : Allocation n m) (j : Fin m) :
    0 ≤ optPrice v opt j := by
  classical
  simp only [optPrice]
  split_ifs with h
  · set i := Classical.choose h
    have hmon := (hv i).2.1 (preSet opt i j) (insert j (preSet opt i j)) (Finset.subset_insert _ _)
    linarith
  · exact le_rfl

private lemma optPrice_telescope_aux {n m : ℕ} (v : Fin n → Valuation m)
    (hv : ∀ i, IsNormalizedMonotoneSubmodular (v i)) (opt : Allocation n m) (i : Fin n) :
    ∀ k ≤ m, ∑ j ∈ ltSet (opt.bundle i) k, optPrice v opt j =
      (1 / 2 : ℝ) * v i (ltSet (opt.bundle i) k) := by
  classical
  intro k hk
  induction k with
  | zero =>
    simp [ltSet_zero, (hv i).1]
  | succ k ih =>
    have hkm : k < m := hk
    have ih' := ih (Nat.le_of_lt hkm)
    by_cases hj : (⟨k, hkm⟩ : Fin m) ∈ opt.bundle i
    · rw [ltSet_succ_of_mem hkm hj, Finset.sum_insert (not_mem_ltSet _ hkm), ih',
        optPrice_eq_of_mem v opt hj, preSet_eq_ltSet opt i hkm]
      ring
    · rw [ltSet_succ_of_not_mem hkm hj]
      exact ih'

private lemma optPrice_telescope {n m : ℕ} (v : Fin n → Valuation m)
    (hv : ∀ i, IsNormalizedMonotoneSubmodular (v i)) (opt : Allocation n m) (i : Fin n) :
    ∑ j ∈ opt.bundle i, optPrice v opt j = (1 / 2 : ℝ) * v i (opt.bundle i) := by
  have h := optPrice_telescope_aux v hv opt i m le_rfl
  rwa [ltSet_full] at h

private lemma optPrice_diminishing_aux {n m : ℕ} (v : Fin n → Valuation m)
    (hv : ∀ i, IsNormalizedMonotoneSubmodular (v i)) (opt : Allocation n m)
    (Sold : Finset (Fin m)) (i : Fin n) :
    ∀ k ≤ m,
      v i ((opt.bundle i \ Sold) ∪ ltSet (opt.bundle i ∩ Sold) k) - v i (opt.bundle i \ Sold) ≤
        ∑ j ∈ ltSet (opt.bundle i ∩ Sold) k, (2 * optPrice v opt j) := by
  classical
  set T := opt.bundle i \ Sold
  set U := opt.bundle i ∩ Sold
  intro k hk
  induction k with
  | zero =>
    simp [ltSet_zero]
  | succ k ih =>
    have hkm : k < m := hk
    have ih' := ih (Nat.le_of_lt hkm)
    by_cases hjU : (⟨k, hkm⟩ : Fin m) ∈ U
    · set j : Fin m := ⟨k, hkm⟩
      have hjOpt : j ∈ opt.bundle i := (Finset.mem_inter.mp hjU).1
      have hjSold : j ∈ Sold := (Finset.mem_inter.mp hjU).2
      have hjNotT : j ∉ T := fun h => (Finset.mem_sdiff.mp h).2 hjSold
      have hjNotLt : j ∉ ltSet U k := not_mem_ltSet U hkm
      have hjNotTU : j ∉ T ∪ ltSet U k := by
        simp [hjNotT, hjNotLt]
      have hsub : preSet opt i j ⊆ T ∪ ltSet U k := by
        intro x hx
        rw [preSet_eq_ltSet opt i hkm] at hx
        rcases Finset.mem_filter.mp hx with ⟨hxOpt, hxk⟩
        by_cases hxSold : x ∈ Sold
        · exact Finset.mem_union_right _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨hxOpt, hxSold⟩, hxk⟩)
        · exact Finset.mem_union_left _ (Finset.mem_sdiff.mpr ⟨hxOpt, hxSold⟩)
      have hdim := submod_diminishing (hv i) hsub hjNotTU
      have hprice := optPrice_eq_of_mem v opt hjOpt
      have hstep : T ∪ ltSet U (k + 1) = insert j (T ∪ ltSet U k) := by
        rw [ltSet_succ_of_mem hkm hjU, Finset.union_insert]
      rw [hstep, ltSet_succ_of_mem hkm hjU, Finset.sum_insert hjNotLt]
      linarith
    · rw [ltSet_succ_of_not_mem hkm hjU]
      exact ih'

private lemma optPrice_diminishing {n m : ℕ} (v : Fin n → Valuation m)
    (hv : ∀ i, IsNormalizedMonotoneSubmodular (v i)) (opt : Allocation n m)
    (Sold : Finset (Fin m)) (i : Fin n) :
    v i (opt.bundle i) - v i (opt.bundle i \ Sold) ≤
      2 * ∑ j ∈ opt.bundle i ∩ Sold, optPrice v opt j := by
  have h := optPrice_diminishing_aux v hv opt Sold i m le_rfl
  rw [ltSet_full, Finset.sdiff_union_inter, ← Finset.mul_sum] at h
  exact h

private noncomputable def bestBundle {m : ℕ} (p : Fin m → ℝ) (ui : Valuation m)
    (rem : Finset (Fin m)) : Finset (Fin m) :=
  Classical.choose
    (Finset.exists_max_image rem.powerset (fun B => ui B - ∑ j ∈ B, p j)
      ⟨∅, Finset.empty_mem_powerset rem⟩)

private lemma bestBundle_subset {m : ℕ} (p : Fin m → ℝ) (ui : Valuation m)
    (rem : Finset (Fin m)) : bestBundle p ui rem ⊆ rem :=
  Finset.mem_powerset.mp
    (Classical.choose_spec
      (Finset.exists_max_image rem.powerset (fun B => ui B - ∑ j ∈ B, p j)
        ⟨∅, Finset.empty_mem_powerset rem⟩)).1

private lemma bestBundle_spec {m : ℕ} (p : Fin m → ℝ) (ui : Valuation m)
    (rem : Finset (Fin m)) {B : Finset (Fin m)} (hB : B ⊆ rem) :
    ui B - ∑ j ∈ B, p j ≤ ui (bestBundle p ui rem) - ∑ j ∈ bestBundle p ui rem, p j :=
  (Classical.choose_spec
    (Finset.exists_max_image rem.powerset (fun B => ui B - ∑ j ∈ B, p j)
      ⟨∅, Finset.empty_mem_powerset rem⟩)).2 B (Finset.mem_powerset.mpr hB)

private noncomputable def seqRem {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → Valuation m) :
    ℕ → Finset (Fin m)
  | 0 => Finset.univ
  | k + 1 =>
    if hk : k < n then
      seqRem p u k \ bestBundle p (u ⟨k, hk⟩) (seqRem p u k)
    else
      seqRem p u k

private noncomputable def seqBundle {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → Valuation m)
    (i : Fin n) : Finset (Fin m) :=
  bestBundle p (u i) (seqRem p u i.1)

private lemma seqRem_antitone {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → Valuation m)
    {k₁ k₂ : ℕ} (h : k₁ ≤ k₂) : seqRem p u k₂ ⊆ seqRem p u k₁ := by
  induction h with
  | refl => exact Finset.Subset.refl _
  | step _ ih =>
    rename_i k _
    refine Finset.Subset.trans ?_ ih
    simp only [seqRem]
    split_ifs
    · exact Finset.sdiff_subset
    · exact Finset.Subset.refl _

private lemma seqBundle_disjoint {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → Valuation m)
    (a b : Fin n) (hab : a ≠ b) : Disjoint (seqBundle p u a) (seqBundle p u b) := by
  have hlt_disj : ∀ x y : Fin n, x < y → Disjoint (seqBundle p u x) (seqBundle p u y) := by
    intro x y hxy
    have h1 : seqBundle p u y ⊆ seqRem p u y.1 := bestBundle_subset p (u y) (seqRem p u y.1)
    have h2 : seqRem p u y.1 ⊆ seqRem p u (x.1 + 1) := seqRem_antitone p u hxy
    have h3 : seqRem p u (x.1 + 1) = seqRem p u x.1 \ seqBundle p u x := by
      simp [seqRem, x.2, seqBundle]
    rw [h3] at h2
    exact Disjoint.symm (Finset.disjoint_of_subset_left (Finset.Subset.trans h1 h2) Finset.sdiff_disjoint)
  rcases lt_or_gt_of_ne hab with hlt | hgt
  · exact hlt_disj a b hlt
  · exact (hlt_disj b a hgt).symm

private lemma subset_seqRem_of_disjoint {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → Valuation m)
    (B : Finset (Fin m)) :
    ∀ k ≤ n, (∀ r : Fin n, r.1 < k → Disjoint B (seqBundle p u r)) → B ⊆ seqRem p u k := by
  intro k hk hdisj
  induction k with
  | zero =>
    simp [seqRem]
  | succ k ih =>
    have hkn : k < n := hk
    have hBsub : B ⊆ seqRem p u k :=
      ih (Nat.le_of_lt hkn) (fun r hr => hdisj r (Nat.lt_succ_of_lt hr))
    have hBk : Disjoint B (seqBundle p u ⟨k, hkn⟩) := hdisj ⟨k, hkn⟩ (Nat.lt_succ_self k)
    simp only [seqRem, dif_pos hkn]
    exact Finset.subset_sdiff.mpr ⟨hBsub, hBk⟩

private lemma seqRem_update {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → Valuation m)
    (i : Fin n) (v' : Valuation m) :
    ∀ k ≤ i.1, seqRem p (Function.update u i v') k = seqRem p u k := by
  intro k hk
  induction k with
  | zero => rfl
  | succ k ih =>
    have hki : k < i.1 := hk
    have hkn : k < n := lt_trans hki i.2
    have hne : (⟨k, hkn⟩ : Fin n) ≠ i := fun h => Nat.ne_of_lt hki (congrArg Fin.val h)
    have ih' := ih (Nat.le_of_lt hki)
    simp only [seqRem, dif_pos hkn, ih', Function.update_of_ne hne]

private noncomputable def postedPriceMech {n m : ℕ} (p : Fin m → ℝ) :
    DeterministicMechanism n m where
  alloc u :=
    { bundle := seqBundle p u
      disjoint := seqBundle_disjoint p u }
  pay u i := ∑ j ∈ seqBundle p u i, p j

private lemma postedPriceMech_outcome {n m : ℕ} (p : Fin m → ℝ) (u : Fin n → Valuation m) :
    IsPostedPriceOutcome p u ((postedPriceMech p).alloc u) := by
  intro i B hB
  have hsub : B ⊆ seqRem p u i.1 :=
    subset_seqRem_of_disjoint p u B i.1 (Nat.le_of_lt i.2) (fun r hr => hB r hr)
  exact bestBundle_spec p (u i) (seqRem p u i.1) hsub

private lemma postedPriceMech_dsic {n m : ℕ} (p : Fin m → ℝ) :
    IsDSIC (postedPriceMech (n := n) p) := by
  intro u _ i v'
  have hrem : seqRem p (Function.update u i v') i.1 = seqRem p u i.1 :=
    seqRem_update p u i v' i.1 le_rfl
  have hsub : seqBundle p (Function.update u i v') i ⊆ seqRem p u i.1 := by
    rw [← hrem]
    exact bestBundle_subset p (Function.update u i v' i) (seqRem p (Function.update u i v') i.1)
  exact bestBundle_spec p (u i) (seqRem p u i.1) hsub

private lemma postedPriceMech_ir {n m : ℕ} (p : Fin m → ℝ) (hp : ∀ j, 0 ≤ p j) :
    IsIndividuallyRational (postedPriceMech (n := n) p) := by
  intro u hu0 i
  refine ⟨?_, Finset.sum_nonneg fun j _ => hp j⟩
  have h := bestBundle_spec p (u i) (seqRem p u i.1) (Finset.empty_subset _)
  simpa [postedPriceMech, seqBundle, hu0 i] using h

private lemma part2 (n m : ℕ) (v : Fin n → Valuation m)
    (hv : ∀ i, IsNormalizedMonotoneSubmodular (v i)) (opt : Allocation n m) :
    ∃ (p : Fin m → ℝ) (M : DeterministicMechanism n m),
      (∀ j, 0 ≤ p j) ∧
      IsDSIC M ∧
      IsIndividuallyRational M ∧
      (∀ u, IsPostedPriceOutcome p u (M.alloc u)) ∧
      (∀ u i, M.pay u i = ∑ j ∈ (M.alloc u).bundle i, p j) ∧
      welfare v opt ≤ 2 * welfare v (M.alloc v) := by
  classical
  set p := optPrice v opt
  have hp : ∀ j, 0 ≤ p j := optPrice_nonneg v hv opt
  refine ⟨p, postedPriceMech p, hp, postedPriceMech_dsic p, postedPriceMech_ir p hp,
    postedPriceMech_outcome p, fun _ _ => rfl, ?_⟩
  set A := (postedPriceMech p).alloc v
  set Sold : Finset (Fin m) := Finset.univ.biUnion A.bundle
  have hper : ∀ i : Fin n,
      (1 / 2 : ℝ) * v i (opt.bundle i) - ∑ j ∈ opt.bundle i ∩ Sold, p j ≤
        v i (A.bundle i) - ∑ j ∈ A.bundle i, p j := by
    intro i
    have hdisj : ∀ k : Fin n, k < i → Disjoint (opt.bundle i \ Sold) (A.bundle k) := by
      intro k _
      refine Finset.disjoint_left.mpr fun j hjS hjAk => ?_
      exact (Finset.mem_sdiff.mp hjS).2 (Finset.mem_biUnion.mpr ⟨k, Finset.mem_univ k, hjAk⟩)
    have hpp := postedPriceMech_outcome p v i (opt.bundle i \ Sold) hdisj
    have htel := optPrice_telescope v hv opt i
    have hdim := optPrice_diminishing v hv opt Sold i
    have hsplit : (∑ j ∈ opt.bundle i \ Sold, p j) + (∑ j ∈ opt.bundle i ∩ Sold, p j) =
        ∑ j ∈ opt.bundle i, p j := by
      rw [← Finset.sum_union (Finset.disjoint_sdiff_inter (opt.bundle i) Sold), Finset.sdiff_union_inter]
    linarith
  have hsum : ∑ i : Fin n, ((1 / 2 : ℝ) * v i (opt.bundle i) - ∑ j ∈ opt.bundle i ∩ Sold, p j) ≤
      ∑ i : Fin n, (v i (A.bundle i) - ∑ j ∈ A.bundle i, p j) :=
    Finset.sum_le_sum fun i _ => hper i
  simp only [Finset.sum_sub_distrib, ← Finset.mul_sum] at hsum
  have hSold : ∑ i : Fin n, ∑ j ∈ A.bundle i, p j = ∑ j ∈ Sold, p j := by
    symm
    exact Finset.sum_biUnion fun a _ b _ hab => A.disjoint a b hab
  have hInter : ∑ i : Fin n, ∑ j ∈ opt.bundle i ∩ Sold, p j =
      ∑ j ∈ Finset.univ.biUnion (fun i => opt.bundle i ∩ Sold), p j := by
    symm
    refine Finset.sum_biUnion fun a _ b _ hab => ?_
    exact (opt.disjoint a b hab).mono Finset.inter_subset_left Finset.inter_subset_left
  have hInter_le : ∑ j ∈ Finset.univ.biUnion (fun i => opt.bundle i ∩ Sold), p j ≤
      ∑ j ∈ Sold, p j := by
    refine Finset.sum_le_sum_of_subset_of_nonneg ?_ (fun j _ _ => hp j)
    intro j hj
    rcases Finset.mem_biUnion.mp hj with ⟨i, _, hi⟩
    exact (Finset.mem_inter.mp hi).2
  unfold welfare
  linarith

end OMA.P_g_truthful_auction_submodular_constant

theorem OMA.solution : type_of% @OMA.S_g_truthful_auction_submodular_constant.main :=
  ⟨OMA.P_g_truthful_auction_submodular_constant.part1,
   OMA.P_g_truthful_auction_submodular_constant.part2⟩
