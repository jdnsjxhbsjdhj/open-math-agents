import OMAStatements.S_mo_416486
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_416486.main := by
  intro r k m p z z₁ z₂ z₃ c w i
  have hkC : ((k + 2 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hkQ : (k : ℚ) + 2 ≠ 0 := by positivity
  have key : ∀ a b : ℂ, a ≠ b → HasDerivAt (fun x : ℂ => (x - b)⁻¹) (-((a - b) ^ 2)⁻¹) a := by
    intro a b hab
    have h := ((hasDerivAt_id a).sub_const b).fun_inv (sub_ne_zero.mpr hab)
    refine h.congr_deriv ?_
    simp [neg_div]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro h12 h23 h31
    have d12 : z₁ - z₂ ≠ 0 := sub_ne_zero.mpr h12
    have d23 : z₂ - z₃ ≠ 0 := sub_ne_zero.mpr h23
    have d31 : z₃ - z₁ ≠ 0 := sub_ne_zero.mpr h31
    field_simp
    ring
  · intro h12
    refine ⟨((key z₁ z₂ h12).const_mul c).congr_deriv ?_,
      ((key z₂ z₁ h12.symm).const_mul c).congr_deriv ?_⟩
    · rw [div_eq_mul_inv]; ring
    · rw [show (z₂ - z₁) ^ 2 = (z₁ - z₂) ^ 2 by ring, div_eq_mul_inv]; ring
  · intro hz
    have h := (HasDerivAt.fun_sum (u := Finset.univ) (fun j _ =>
      (key z (p j) (hz j)).const_mul ((m j : ℂ) / ((k + 2 : ℕ) : ℂ)))).fun_neg
    refine HasDerivAt.congr_deriv (f := OMA.S_mo_416486.hypConn (k + 2) m p) h ?_
    simp [Finset.sum_neg_distrib]
  · unfold OMA.S_mo_416486.kzMonodromy
    rw [← Complex.exp_nat_mul, Complex.exp_eq_one_iff]
    exact ⟨m i, by field_simp⟩
  · unfold OMA.S_mo_416486.kzMonodromy
    rw [Complex.exp_eq_exp_iff_exists_int]
    refine ⟨1, ?_⟩
    rw [Int.cast_add, Int.cast_natCast, add_div, div_self hkC]
    push_cast
    ring
  · intro hs
    unfold OMA.S_mo_416486.kzMonodromy
    rw [← Complex.exp_sum, ← Finset.mul_sum, ← Finset.sum_div, ← Int.cast_sum, hs]
    simp
  · unfold OMA.S_mo_416486.kzWeight
    field_simp
    ring
