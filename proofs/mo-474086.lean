import OMAStatements.S_mo_474086
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_474086.main := by
  constructor
  · intro n hn u g W W' Φ ψ s hup hdiag hψ hW hW'
    dsimp only
    let last : Fin n := ⟨n - 1, by omega⟩
    let en : Fin n → ℝ := Pi.single last 1
    have hdet : u.det = 1 := by
      rw [Matrix.det_of_isUpperTriangular hup]
      exact Finset.prod_eq_one fun i _ ↦ hdiag i
    have hvec : Matrix.vecMul en u = en := by
      ext j
      rw [Matrix.vecMul_eq_sum]
      rw [Finset.sum_eq_single last]
      · simp only [en, Pi.single_eq_same, one_smul]
        by_cases hj : j = last
        · subst hj; simp [hdiag last]
        · have hlt : j < last := lt_of_le_of_ne (Fin.le_def.mpr (by dsimp [last]; omega)) hj
          rw [Pi.single_eq_of_ne hj]
          simpa [one_smul] using hup hlt
      · intro i _ hi
        simp [en, Pi.single_eq_of_ne hi]
      · intro h; exact absurd (Finset.mem_univ _) h
    refine ⟨hdet, hvec, ?_⟩
    rw [hW, hW', ← Matrix.vecMul_vecMul, hvec, Matrix.det_mul, hdet, one_mul]
    have hcancel : ψ * W g * (ψ⁻¹ * W' g) = W g * W' g := by
      calc ψ * W g * (ψ⁻¹ * W' g) = (ψ * ψ⁻¹) * (W g * W' g) := by ring
        _ = W g * W' g := by rw [mul_inv_cancel₀ hψ, one_mul]
    rw [hcancel]
  · intro n a s g
    rw [Matrix.det_smul, Fintype.card_fin, abs_mul, abs_pow,
      Real.mul_rpow (by positivity) (abs_nonneg _)]
