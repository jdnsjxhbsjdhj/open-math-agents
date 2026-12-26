import OMAStatements.S_mo_250239

open OMA.S_mo_250239
open Matrix

theorem OMA.solution : type_of% @OMA.S_mo_250239.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro k e hk h1 h2
    simp [mdot, sig, Fin.sum_univ_two] at h1 h2
    have h0 : k 0 ≠ 0 := by
      intro h
      apply hk
      have : k 1 * k 1 = 0 := by rw [h] at h1; linarith
      ext i; fin_cases i
      · exact h
      · exact mul_self_eq_zero.mp this
    refine ⟨e 0 / k 0, ?_⟩
    ext i; fin_cases i
    · simp [h0]
    · show e 1 = e 0 / k 0 * k 1
      rw [div_mul_eq_mul_div, eq_div_iff h0]
      have h3 : k 1 ≠ 0 := by
        intro h; rw [h] at h1; apply h0; exact mul_self_eq_zero.mp (by linarith)
      have h4 : k 1 * (e 1 * k 0) = k 1 * (e 0 * k 1) := by
        linear_combination e 0 * h1 - k 0 * h2
      exact mul_left_cancel₀ h3 h4
  · refine ⟨![1, 1, 0], ![0, 0, 1], ?_, ?_, ?_, ?_⟩
    · intro h; simpa using congrFun h 0
    · simp [mdot, sig, Fin.sum_univ_three]
    · simp [mdot, sig, Fin.sum_univ_three]
    · intro c h; simpa using congrFun h 2
  · intro d ξ k hξ hk
    have hs : ∀ i : Fin (d + 1), sig i * sig i = 1 := by
      intro i; unfold sig; split <;> norm_num
    have main : kin ξ k * prop ξ k = 1 := by
      have e1 : diagonal sig * diagonal sig = (1 : Matrix (Fin (d + 1)) (Fin (d + 1)) ℝ) := by
        rw [diagonal_mul_diagonal]; simp [hs]
      have e2 : diagonal sig * vecMulVec k k = vecMulVec (low k) k := by
        ext i j; simp [diagonal_mul, vecMulVec_apply, low, mul_assoc]
      have e3 : vecMulVec (low k) (low k) * diagonal sig = vecMulVec (low k) k := by
        ext i j
        simp only [mul_diagonal, vecMulVec_apply, low]
        linear_combination (sig i * k i * k j) * hs j
      have e4 : vecMulVec (low k) (low k) * vecMulVec k k = mdot k k • vecMulVec (low k) k := by
        ext i j
        simp only [Matrix.mul_apply, vecMulVec_apply, Matrix.smul_apply, smul_eq_mul, mdot,
          Finset.sum_mul]
        refine Finset.sum_congr rfl fun x _ => ?_
        simp only [low]; ring
      unfold kin prop
      simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_sub, Matrix.sub_mul, e1, e2, e3, e4]
      ext i j
      simp only [Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
      field_simp
      ring
    exact ⟨main, mul_eq_one_comm.mp main⟩
  · intro d k
    ext i
    have h : (low k) ⬝ᵥ k = mdot k k := by
      simp only [dotProduct, low, mdot]
    rw [sub_mulVec, smul_mulVec]
    simp only [Pi.sub_apply, Pi.smul_apply, mulVec_diagonal, smul_eq_mul, Pi.zero_apply]
    have : (vecMulVec (low k) (low k) *ᵥ k) i = low k i * mdot k k := by
      rw [← h]
      simp only [mulVec, dotProduct, vecMulVec_apply, Finset.mul_sum, mul_assoc]
    rw [this]; simp only [low]; ring
