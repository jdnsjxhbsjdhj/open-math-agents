import OMAStatements.S_mo_164208
import Mathlib

open OMA.S_mo_164208

private lemma det_eq_one_of_sq_eq_neg_one (n : ℕ)
    (J : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) (hJ : J * J = -1) :
    J.det ^ 2 = 1 ∧ J.det = 1 := by
  have hsq : J.det ^ 2 = 1 := by
    have := congrArg Matrix.det hJ
    rw [Matrix.det_mul, Matrix.det_neg, Matrix.det_one, Fintype.card_fin, pow_mul] at this
    norm_num at this
    linarith
  refine ⟨hsq, ?_⟩
  let γ : ℝ → ℝ := fun t => (Real.cos t • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) +
    Real.sin t • J).det
  have hne : ∀ t : ℝ, γ t ≠ 0 := by
    intro t
    have hinv : (Real.cos t • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) + Real.sin t • J) *
        (Real.cos t • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) - Real.sin t • J) = 1 := by
      simp only [Matrix.mul_sub, Matrix.add_mul, Matrix.smul_mul, Matrix.mul_smul,
        Matrix.one_mul, Matrix.mul_one, hJ, smul_add, smul_neg, sub_neg_eq_add, smul_smul]
      have hsc : Real.cos t * Real.cos t + Real.sin t * Real.sin t = 1 := by
        nlinarith [Real.sin_sq_add_cos_sq t]
      calc _ = (Real.cos t * Real.cos t + Real.sin t * Real.sin t) •
              (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) +
            (Real.cos t * Real.sin t - Real.sin t * Real.cos t) • J := by
              simp only [add_smul, sub_smul]; abel
        _ = 1 := by rw [hsc, show Real.cos t * Real.sin t - Real.sin t * Real.cos t = 0 by ring,
            one_smul, zero_smul, add_zero]
    have hdet := congrArg Matrix.det hinv
    rw [Matrix.det_mul, Matrix.det_one] at hdet
    intro h0
    change (Real.cos t • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) + Real.sin t • J).det = 0 at h0
    rw [h0, zero_mul] at hdet
    norm_num at hdet
  have hcont : Continuous γ := by
    have hm : Continuous (fun t : ℝ => Real.cos t • (1 : Matrix (Fin (2 * n)) (Fin (2 * n)) ℝ) +
        Real.sin t • J) :=
      (Real.continuous_cos.smul continuous_const).add (Real.continuous_sin.smul continuous_const)
    exact hm.matrix_det
  have h0 : γ 0 = 1 := by simp [γ]
  have hpi : γ (Real.pi / 2) = J.det := by simp [γ]
  by_contra hne1
  have hm1 : J.det = -1 := by
    rcases sq_eq_one_iff.mp hsq with h | h
    · exact absurd h hne1
    · exact h
  have hpos_mem : (0 : ℝ) ∈ Set.Icc (γ (Real.pi / 2)) (γ 0) := by
    rw [h0, hpi, hm1]; norm_num
  have hmem : (0 : ℝ) ∈ γ '' Set.Icc 0 (Real.pi / 2) :=
    intermediate_value_Icc' (by positivity : (0 : ℝ) ≤ Real.pi / 2) hcont.continuousOn hpos_mem
  obtain ⟨t, _, ht⟩ := hmem
  exact hne t ht

theorem OMA.solution : type_of% @OMA.S_mo_164208.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · -- (1) Parity and c_1^2 formula on k # CP^2
    intro k
    refine ⟨?_, by ring⟩
    constructor
    · rintro ⟨m, hm⟩
      refine ⟨(m - 1).toNat, ?_⟩
      omega
    · rintro ⟨m, rfl⟩
      refine ⟨(m + 1 : ℤ), by push_cast; ring⟩
  · -- (2) Explicit k = 2 vs k = 3 witnesses
    refine ⟨?_, ⟨2, by norm_num⟩, by norm_num, by norm_num, ⟨1, by norm_num⟩, ⟨0, by norm_num⟩⟩
    rintro ⟨m, hm⟩; omega
  · -- (3) det(J) = 1 for every real J with J^2 = -1
    exact det_eq_one_of_sq_eq_neg_one
  · -- (4) J-invariant 2-plane span{v, J v}
    intro V _ _ J hJ v hv
    refine ⟨fun a b hab => ?_, fun a b => ⟨-b, a, ?_⟩⟩
    · have hJhab := congrArg J hab
      rw [map_add, map_smul, map_smul, map_zero, hJ v, smul_neg] at hJhab
      have hsq : (a ^ 2 + b ^ 2) • v = 0 := by
        calc (a ^ 2 + b ^ 2) • v
            = a • (a • v + b • J v) - b • (a • J v - b • v) := by
              simp only [smul_add, smul_sub, smul_smul, add_smul]
              have h1 : a * b = b * a := mul_comm a b
              have h2 : a * a = a ^ 2 := by ring
              have h3 : b * b = b ^ 2 := by ring
              rw [h1, h2, h3]; abel
          _ = 0 := by
              rw [hab, smul_zero, show a • J v - b • v = a • J v + -(b • v) by abel,
                  hJhab, smul_zero, sub_zero]
      have hsc : a ^ 2 + b ^ 2 = 0 := (smul_eq_zero.mp hsq).resolve_right hv
      exact ⟨by nlinarith [sq_nonneg a, sq_nonneg b], by nlinarith [sq_nonneg a, sq_nonneg b]⟩
    · rw [map_add, map_smul, map_smul, hJ v, smul_neg, neg_smul]
      abel
  · -- (5) Explicit 4x4 almost-complex matrix J_0
    have hsq : standardJ4 * standardJ4 = -1 := by
      ext i j
      rw [Matrix.mul_apply, Fin.sum_univ_four, Matrix.neg_apply, Matrix.one_apply]
      fin_cases i <;> fin_cases j <;> simp [standardJ4]
    exact ⟨hsq, (det_eq_one_of_sq_eq_neg_one 2 standardJ4 hsq).2⟩
