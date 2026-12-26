import OMAStatements.S_mo_314438

open OMA.S_mo_314438

theorem OMA.solution : type_of% @OMA.S_mo_314438.main := by
  intro n
  constructor
  · intro A hA
    have h : ∀ i j, A j i = - A i j := by
      intro i j
      have := congrFun (congrFun hA i) j
      simpa [Matrix.transpose_apply] using this
    have key : (A * A).trace = -∑ i, ∑ j, (A i j) ^ 2 := by
      simp only [Matrix.trace, Matrix.diag_apply, Matrix.mul_apply]
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro i _
      rw [← Finset.sum_neg_distrib]
      apply Finset.sum_congr rfl
      intro j _
      rw [h i j]
      ring
    have nn : ∀ i, 0 ≤ ∑ j, (A i j) ^ 2 := fun i => Finset.sum_nonneg (fun j _ => sq_nonneg _)
    have nn2 : 0 ≤ ∑ i, ∑ j, (A i j) ^ 2 := Finset.sum_nonneg (fun i _ => nn i)
    refine ⟨by rw [key]; linarith, ?_⟩
    intro h0
    rw [key] at h0
    have hs : ∑ i, ∑ j, (A i j) ^ 2 = 0 := by linarith
    ext i j
    have h1 := (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => nn i)).1 hs i (Finset.mem_univ i)
    have h2 := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ => sq_nonneg (A i j))).1 h1 j
      (Finset.mem_univ j)
    simpa using h2
  · intro B hB
    have he : (!![0, 1; 0, 0] : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_two]
    have hh : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ).trace = 0 := by
      simp [Matrix.trace, Fin.sum_univ_two]
    have hc : (!![1, 0; 0, -1] : Matrix (Fin 2) (Fin 2) ℝ) * !![0, 1; 0, 0]
        - !![0, 1; 0, 0] * !![1, 0; 0, -1] = (2 : ℝ) • !![0, 1; 0, 0] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num
    refine ⟨!![0, 1; 0, 0], ?_, he, ?_⟩
    · intro h0
      have := congrFun (congrFun h0 0) 1
      simp at this
    · have h1 := hB !![1, 0; 0, -1] !![0, 1; 0, 0] !![0, 1; 0, 0] hh he he
      rw [hc, sub_self, map_zero, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
      linarith
