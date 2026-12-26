import OMAStatements.S_g_submodular_minimization_randomized_lower_bound

namespace OMA.P_g_submodular_minimization_randomized_lower_bound

open OMA.S_g_submodular_minimization_randomized_lower_bound

private def gSub {n : ℕ} (T S : Finset (Fin n)) : ℤ :=
  if S ⊆ T then 0 else 1

private def gSup {n : ℕ} (T S : Finset (Fin n)) : ℤ :=
  if T ⊆ S then 0 else 1

private def fHide {n : ℕ} (T S : Finset (Fin n)) : ℤ :=
  gSub T S + gSup T S

private lemma gSub_submodular {n : ℕ} (T : Finset (Fin n)) : IsSubmodular (gSub T) := by
  intro A B
  unfold gSub
  by_cases hA : A ⊆ T <;> by_cases hB : B ⊆ T
  · have hu : A ∪ B ⊆ T := Finset.union_subset hA hB
    have hi : A ∩ B ⊆ T := Finset.Subset.trans Finset.inter_subset_left hA
    simp [hA, hB, hu, hi]
  · have hi : A ∩ B ⊆ T := Finset.Subset.trans Finset.inter_subset_left hA
    split_ifs <;> omega
  · have hi : A ∩ B ⊆ T := Finset.Subset.trans Finset.inter_subset_right hB
    split_ifs <;> omega
  · split_ifs <;> omega

private lemma gSup_submodular {n : ℕ} (T : Finset (Fin n)) : IsSubmodular (gSup T) := by
  intro A B
  unfold gSup
  by_cases hA : T ⊆ A <;> by_cases hB : T ⊆ B
  · have hu : T ⊆ A ∪ B := Finset.Subset.trans hA Finset.subset_union_left
    have hi : T ⊆ A ∩ B := Finset.subset_inter hA hB
    simp [hA, hB, hu, hi]
  · have hu : T ⊆ A ∪ B := Finset.Subset.trans hA Finset.subset_union_left
    split_ifs <;> omega
  · have hu : T ⊆ A ∪ B := Finset.Subset.trans hB Finset.subset_union_right
    split_ifs <;> omega
  · split_ifs <;> omega

private lemma fHide_submodular {n : ℕ} (T : Finset (Fin n)) : IsSubmodular (fHide T) := by
  intro A B
  have h1 := gSub_submodular T A B
  have h2 := gSup_submodular T A B
  unfold fHide
  omega

private lemma fHide_self {n : ℕ} (T : Finset (Fin n)) : fHide T T = 0 := by
  simp [fHide, gSub, gSup]

private lemma fHide_nonneg {n : ℕ} (T S : Finset (Fin n)) : 0 ≤ fHide T S := by
  unfold fHide gSub gSup
  split_ifs <;> omega

private lemma fHide_eq_zero_iff {n : ℕ} (T S : Finset (Fin n)) : fHide T S = 0 ↔ S = T := by
  constructor
  · intro h
    unfold fHide gSub gSup at h
    by_cases h1 : S ⊆ T <;> by_cases h2 : T ⊆ S
    · exact Finset.Subset.antisymm h1 h2
    · simp [h1, h2] at h
    · simp [h1, h2] at h
    · simp [h1, h2] at h
  · rintro rfl
    exact fHide_self S

private lemma fHide_minimizer_iff {n : ℕ} (T S : Finset (Fin n)) :
    IsMinimizer (fHide T) S ↔ S = T := by
  constructor
  · intro hmin
    have hle : fHide T S ≤ 0 := by
      simpa [fHide_self] using hmin T
    have hge : 0 ≤ fHide T S := fHide_nonneg T S
    exact (fHide_eq_zero_iff T S).mp (by omega)
  · rintro rfl U
    rw [fHide_self]
    exact fHide_nonneg S U

private lemma card_solved_le {n : ℕ} (M : ℕ) (hM : 1 ≤ M)
    (ℱ : Finset (Finset (Fin n)))
    (hvals : ∀ S : Finset (Fin n), ∃ V : Finset ℤ, V.card ≤ M ∧ ∀ T ∈ ℱ, fHide T S ∈ V) :
    ∀ (q : ℕ) (t : DecisionTree n), t.DepthLe q →
      (ℱ.filter (fun T => evalTree t (fHide T) = T)).card ≤ M ^ q := by
  intro q
  induction q with
  | zero =>
    intro t hdepth
    cases t with
    | leaf out =>
      have hcard : (ℱ.filter (fun T => evalTree (.leaf out) (fHide T) = T)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact ha.2.symm.trans hb.2
      simpa using hcard
    | query S next =>
      exact False.elim hdepth
  | succ q ih =>
    intro t hdepth
    cases t with
    | leaf out =>
      have hcard : (ℱ.filter (fun T => evalTree (.leaf out) (fHide T) = T)).card ≤ 1 := by
        refine Finset.card_le_one.mpr ?_
        intro a ha b hb
        rw [Finset.mem_filter] at ha hb
        exact ha.2.symm.trans hb.2
      have hpow : 1 ≤ M ^ (q + 1) := Nat.one_le_pow (q + 1) M hM
      exact le_trans hcard hpow
    | query S next =>
      obtain ⟨V, hVcard, hVmem⟩ := hvals S
      have hsub : ℱ.filter (fun T => evalTree (.query S next) (fHide T) = T) ⊆
          V.biUnion (fun v => ℱ.filter (fun T => evalTree (next v) (fHide T) = T)) := by
        intro T hT
        rw [Finset.mem_filter] at hT
        rw [Finset.mem_biUnion]
        refine ⟨fHide T S, hVmem T hT.1, ?_⟩
        rw [Finset.mem_filter]
        exact ⟨hT.1, hT.2⟩
      calc (ℱ.filter (fun T => evalTree (.query S next) (fHide T) = T)).card
          ≤ (V.biUnion (fun v => ℱ.filter (fun T => evalTree (next v) (fHide T) = T))).card :=
            Finset.card_le_card hsub
        _ ≤ ∑ v ∈ V, (ℱ.filter (fun T => evalTree (next v) (fHide T) = T)).card :=
            Finset.card_biUnion_le
        _ ≤ ∑ _v ∈ V, M ^ q :=
            Finset.sum_le_sum fun v _ => ih (next v) (hdepth v)
        _ = V.card * M ^ q := by simp
        _ ≤ M * M ^ q := Nat.mul_le_mul_right (M ^ q) hVcard
        _ = M ^ (q + 1) := by rw [pow_succ, mul_comm]

private lemma yao_bound {n q M : ℕ} (hM : 1 ≤ M) (p : ℝ) (A : RandAlg n q)
    (hp : ∀ f : Finset (Fin n) → ℤ, IsSubmodular f → p ≤ successProb A f)
    (ℱ : Finset (Finset (Fin n)))
    (hvals : ∀ S : Finset (Fin n), ∃ V : Finset ℤ, V.card ≤ M ∧ ∀ T ∈ ℱ, fHide T S ∈ V) :
    p * (ℱ.card : ℝ) ≤ (M : ℝ) ^ q := by
  have h1 : ∑ _T ∈ ℱ, p ≤ ∑ T ∈ ℱ, successProb A (fHide T) :=
    Finset.sum_le_sum fun T _ => hp (fHide T) (fHide_submodular T)
  have hlhs : ∑ _T ∈ ℱ, p = p * (ℱ.card : ℝ) := by
    rw [Finset.sum_const, nsmul_eq_mul, mul_comm]
  rw [hlhs] at h1
  have hrhs : ∑ T ∈ ℱ, successProb A (fHide T) ≤ (M : ℝ) ^ q := by
    unfold successProb
    rw [Finset.sum_comm]
    have hbranch : ∀ i : Fin A.numBranches,
        ∑ T ∈ ℱ, @ite ℝ (IsMinimizer (fHide T) (evalTree (A.tree i) (fHide T)))
            (Classical.propDecidable _) (A.weight i) 0 ≤
          (M : ℝ) ^ q * A.weight i := by
      intro i
      have heq :
          ∑ T ∈ ℱ, @ite ℝ (IsMinimizer (fHide T) (evalTree (A.tree i) (fHide T)))
              (Classical.propDecidable _) (A.weight i) 0 =
          ((ℱ.filter (fun T => evalTree (A.tree i) (fHide T) = T)).card : ℝ) * A.weight i := by
        have hcongr :
            ∑ T ∈ ℱ, @ite ℝ (IsMinimizer (fHide T) (evalTree (A.tree i) (fHide T)))
                (Classical.propDecidable _) (A.weight i) 0 =
            ∑ T ∈ ℱ, if evalTree (A.tree i) (fHide T) = T then A.weight i else 0 := by
          refine Finset.sum_congr rfl fun T _ => ?_
          by_cases h : evalTree (A.tree i) (fHide T) = T
          · have hm : IsMinimizer (fHide T) (evalTree (A.tree i) (fHide T)) :=
              (fHide_minimizer_iff T _).mpr h
            rw [if_pos hm, if_pos h]
          · have hm : ¬ IsMinimizer (fHide T) (evalTree (A.tree i) (fHide T)) := by
              rwa [fHide_minimizer_iff]
            rw [if_neg hm, if_neg h]
        rw [hcongr, Finset.sum_ite, Finset.sum_const, Finset.sum_const_zero, add_zero, nsmul_eq_mul]
      rw [heq]
      have hcard : ((ℱ.filter (fun T => evalTree (A.tree i) (fHide T) = T)).card : ℝ) ≤ (M : ℝ) ^ q := by
        have hc := card_solved_le M hM ℱ hvals q (A.tree i) (A.depth_le i)
        exact_mod_cast hc
      exact mul_le_mul_of_nonneg_right hcard (A.weight_nonneg i)
    calc ∑ i : Fin A.numBranches,
            ∑ T ∈ ℱ, @ite ℝ (IsMinimizer (fHide T) (evalTree (A.tree i) (fHide T)))
              (Classical.propDecidable _) (A.weight i) 0
        ≤ ∑ i : Fin A.numBranches, (M : ℝ) ^ q * A.weight i :=
          Finset.sum_le_sum fun i _ => hbranch i
      _ = (M : ℝ) ^ q * ∑ i : Fin A.numBranches, A.weight i := by
          rw [← Finset.mul_sum]
      _ = (M : ℝ) ^ q := by
          rw [A.weight_sum, mul_one]
  exact le_trans h1 hrhs

private lemma powersetCard_two_vals {n k : ℕ} (S : Finset (Fin n)) :
    ∃ V : Finset ℤ, V.card ≤ 2 ∧
      ∀ T ∈ Finset.powersetCard k (Finset.univ : Finset (Fin n)), fHide T S ∈ V := by
  by_cases hlt : S.card < k
  · refine ⟨{1, 2}, by decide, fun T hT => ?_⟩
    have hTk : T.card = k := (Finset.mem_powersetCard.mp hT).2
    have hnsup : ¬ T ⊆ S := fun hsub => by
      have := Finset.card_le_card hsub
      omega
    unfold fHide gSub gSup
    by_cases hsub : S ⊆ T <;> simp [hsub, hnsup]
  · by_cases hgt : k < S.card
    · refine ⟨{1, 2}, by decide, fun T hT => ?_⟩
      have hTk : T.card = k := (Finset.mem_powersetCard.mp hT).2
      have hnsub : ¬ S ⊆ T := fun hsub => by
        have := Finset.card_le_card hsub
        omega
      unfold fHide gSub gSup
      by_cases hsup : T ⊆ S <;> simp [hnsub, hsup]
    · have heq : S.card = k := by omega
      refine ⟨{0, 2}, by decide, fun T hT => ?_⟩
      have hTk : T.card = k := (Finset.mem_powersetCard.mp hT).2
      unfold fHide gSub gSup
      by_cases hsub : S ⊆ T
      · have hST : S = T := Finset.eq_of_subset_of_card_le hsub (by omega)
        subst hST
        simp
      · have hnsup : ¬ T ⊆ S := fun hsup => by
          have hTS : T = S := Finset.eq_of_subset_of_card_le hsup (by omega)
          exact hsub (by simp [hTS])
        simp [hsub, hnsup]

private lemma univ_three_vals {n : ℕ} (S : Finset (Fin n)) :
    ∃ V : Finset ℤ, V.card ≤ 3 ∧
      ∀ T ∈ (Finset.univ : Finset (Finset (Fin n))), fHide T S ∈ V := by
  refine ⟨{0, 1, 2}, by decide, fun T _ => ?_⟩
  unfold fHide gSub gSup
  by_cases h1 : S ⊆ T <;> by_cases h2 : T ⊆ S <;> simp [h1, h2]

end OMA.P_g_submodular_minimization_randomized_lower_bound

theorem OMA.solution :
    type_of% @OMA.S_g_submodular_minimization_randomized_lower_bound.main := by
  intro n q p A hp
  have hchoose : ∀ k : ℕ, p * (Nat.choose n k : ℝ) ≤ (2 : ℝ) ^ q := by
    intro k
    have hy := OMA.P_g_submodular_minimization_randomized_lower_bound.yao_bound
      (M := 2) (by decide) p A hp
      (Finset.powersetCard k (Finset.univ : Finset (Fin n)))
      OMA.P_g_submodular_minimization_randomized_lower_bound.powersetCard_two_vals
    have hcard : (Finset.powersetCard k (Finset.univ : Finset (Fin n))).card = Nat.choose n k := by
      simp
    simpa [hcard] using hy
  refine ⟨hchoose, ?_, ?_⟩
  · have hsum :
        ∑ k ∈ Finset.range (n + 1), p * (Nat.choose n k : ℝ) ≤
        ∑ _k ∈ Finset.range (n + 1), (2 : ℝ) ^ q :=
      Finset.sum_le_sum fun k _ => hchoose k
    have hlhs :
        ∑ k ∈ Finset.range (n + 1), p * (Nat.choose n k : ℝ) = p * (2 : ℝ) ^ n := by
      rw [← Finset.mul_sum]
      congr 1
      have hc : (∑ k ∈ Finset.range (n + 1), Nat.choose n k) = 2 ^ n := Nat.sum_range_choose n
      exact_mod_cast hc
    have hrhs :
        ∑ _k ∈ Finset.range (n + 1), (2 : ℝ) ^ q = ((n : ℝ) + 1) * (2 : ℝ) ^ q := by
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
      push_cast
      rfl
    linarith
  · have hy := OMA.P_g_submodular_minimization_randomized_lower_bound.yao_bound
      (M := 3) (by decide) p A hp
      (Finset.univ : Finset (Finset (Fin n)))
      OMA.P_g_submodular_minimization_randomized_lower_bound.univ_three_vals
    have hcard : ((Finset.univ : Finset (Finset (Fin n))).card : ℝ) = (2 : ℝ) ^ n := by
      have hc : (Finset.univ : Finset (Finset (Fin n))).card = 2 ^ n := by
        simp
      exact_mod_cast hc
    simpa [hcard] using hy
