import OMAReductions.R_decision_tree_vs_degree_R1

open OMA.S_decision_tree_vs_degree

-- An S-character changes sign along any coordinate in S. A monomial
-- missing that coordinate is constant along the same edge.
theorem OMA.solution : OMA.R_decision_tree_vs_degree_R1.H1 := by
  intro n f d hf S hS
  obtain ⟨c, hc, he⟩ := hf
  let χ := fun x : Fin n → Bool => ∏ i ∈ S, (if x i then (-1 : ℝ) else 1)
  have cancel (T : Finset (Fin n)) (ht : T.card < S.card) :
      ∑ x : Fin n → Bool, (∏ j ∈ T, (if x j then (1 : ℝ) else 0)) * χ x = 0 := by
    obtain ⟨i, hi, hit⟩ := Finset.not_subset.mp
      (show ¬ S ⊆ T from fun h => (not_le_of_gt ht) (Finset.card_le_card h))
    let σ := fun (x : Fin n → Bool) (j : Fin n) => if j = i then !(x j) else x j
    have inv : Function.Involutive σ := by
      intro x
      funext j
      by_cases h : j = i <;> simp [σ, h]
    let g := fun x : Fin n → Bool => (∏ j ∈ T, (if x j then (1 : ℝ) else 0)) * χ x
    have neg (x : Fin n → Bool) : g (σ x) = -g x := by
      have fixed (U : Finset (Fin n)) (h : i ∉ U) (v : Bool → ℝ) :
          ∏ j ∈ U, v (σ x j) = ∏ j ∈ U, v (x j) := by
        apply Finset.prod_congr rfl
        intro j hj
        have hji : j ≠ i := by rintro rfl; exact h hj
        simp [σ, hji]
      have hχ : χ (σ x) = -χ x := by
        unfold χ
        rw [← Finset.prod_erase_mul _ _ hi, ← Finset.prod_erase_mul S (fun j => if x j then (-1 : ℝ) else 1) hi,
            fixed _ (Finset.notMem_erase i S) (fun b => if b then -1 else 1)]
        have hs : σ x i = !(x i) := by simp [σ]
        rw [hs]
        cases x i <;> simp
      unfold g
      rw [fixed T hit (fun b => if b then 1 else 0), hχ, mul_neg]
    have h := Equiv.sum_comp (inv.toPerm σ) g
    change (∑ x, g (σ x)) = ∑ x, g x at h
    simp_rw [neg] at h
    rw [Finset.sum_neg_distrib] at h
    change ∑ x, g x = 0
    linarith
  have hc0 : ∑ x, χ x = 0 := by
    simpa using cancel ∅ (by rw [Finset.card_empty]; omega)
  have hpoly : ∑ x, polyEval c x * χ x = 0 := by
    unfold polyEval
    simp_rw [Finset.sum_mul]
    rw [Finset.sum_comm]
    apply Finset.sum_eq_zero
    intro T _
    by_cases h : d < T.card
    · simp [hc T h]
    · simp_rw [mul_assoc]
      rw [← Finset.mul_sum, cancel T (by omega), mul_zero]
  have sign (x : Fin n → Bool) :
      (if f x then (1 : ℝ) else -1) = 2 * polyEval c x - 1 := by
    rw [he x]
    cases f x <;> norm_num
  change (∑ x, (if f x then (1 : ℝ) else -1) * χ x) = 0
  simp_rw [sign, sub_mul, one_mul, mul_assoc]
  rw [Finset.sum_sub_distrib, ← Finset.mul_sum, hpoly, hc0]
  norm_num
