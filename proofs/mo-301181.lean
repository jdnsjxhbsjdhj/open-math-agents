import OMAStatements.S_mo_301181

open Polynomial

theorem OMA.solution : type_of% @OMA.S_mo_301181.main := by
  intro W C
  have hval : (C.u : ℤ[X]) = 1 ∨ (C.u : ℤ[X]) = -1 := by
    obtain ⟨r, hr, hrC⟩ := Polynomial.isUnit_iff.mp C.u.isUnit
    rcases Int.isUnit_iff.mp hr with h | h
    · left
      rw [← hrC, h, C_1]
    · right
      rw [← hrC, h, C_neg, C_1]
  have h2 : C.u * C.u = 1 := by
    ext
    rcases hval with h | h <;> simp [h]
  have hinv : ((C.u⁻¹ : ℤ[X]ˣ) : ℤ[X]) = (C.u : ℤ[X]) := by
    rw [inv_eq_of_mul_eq_one_right h2]
  refine ⟨hval, ?_, ?_, ?_⟩
  · rw [WeierstrassCurve.variableChange_Δ, hinv]
    rcases hval with h | h <;> rw [h] <;> norm_num
  · rw [WeierstrassCurve.variableChange_c₄, hinv]
    rcases hval with h | h <;> rw [h] <;> norm_num
  · rw [WeierstrassCurve.variableChange_c₆, hinv]
    rcases hval with h | h <;> rw [h] <;> norm_num
