import OMAStatements.S_mo_138162

open OMA.S_mo_138162
open scoped Matrix

theorem OMA.solution : type_of% @OMA.S_mo_138162.main := by
  intro n m A₀ A hA P _ x hx G b
  have hsum : Function.Injective (fun c : Fin m → ℝ => ∑ i, c i • A i) := by
    intro c d h
    apply hA.fintypeLinearCombination_injective
    simpa only [Fintype.linearCombination_apply] using h
  let B : Matrix (Fin n × Fin n) (Fin m) ℝ := fun p i => (A i).vec p
  have hB (c : Fin m → ℝ) : B *ᵥ c = Matrix.vec (∑ i, c i • A i) := by
    funext p
    simp only [Matrix.mulVec, dotProduct, B, Matrix.vec_sum, Matrix.vec_smul,
      Finset.sum_apply, Pi.smul_apply, smul_eq_mul, mul_comm]
  have hBinj : Function.Injective B.mulVec := by
    intro c d h
    rw [hB, hB] at h
    exact hsum (Matrix.vec_inj.mp h)
  have hG : G = B.transpose * B := by
    ext i j
    change ((A i).transpose * A j).trace = (B.transpose * B) i j
    rw [← Matrix.vec_dotProduct_vec]
    rfl
  have hpos : G.PosDef := by
    rw [hG, ← Matrix.conjTranspose_eq_transpose_of_trivial B]
    simpa only [Matrix.mul_one] using
      (Matrix.PosDef.one (n := Fin n × Fin n) (R := ℝ)).conjTranspose_mul_mul_same hBinj
  have hx' : ∑ i, x i • A i = P - A₀ := eq_sub_of_add_eq (by simpa only [add_comm] using hx)
  have hb : b = G *ᵥ x := by
    rw [hG, ← Matrix.mulVec_mulVec, hB, hx']
    funext i
    change ((A i).transpose * (P - A₀)).trace = (B.transpose *ᵥ (P - A₀).vec) i
    rw [← Matrix.vec_dotProduct_vec]
    rfl
  refine ⟨hpos, ?_, ?_⟩
  · rw [hb, Matrix.mulVec_mulVec,
      Matrix.nonsing_inv_mul G ((Matrix.isUnit_iff_isUnit_det G).mp hpos.isUnit), Matrix.one_mulVec]
  · intro y hy
    apply hsum
    exact add_left_cancel (hy.trans hx.symm)
