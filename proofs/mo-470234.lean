import OMAStatements.S_mo_470234
import Mathlib

namespace OMA_Helpers

open Polynomial in
lemma mult (t : ℚ) (p : Polynomial ℚ) (n : ℕ) (h : p.eval t ≠ 0) :
    rootMultiplicity t (p * (X - C t) ^ n) = n := by
  have hp : p ≠ 0 := by
    rintro rfl
    simp at h
  rw [rootMultiplicity_mul_X_sub_C_pow hp, rootMultiplicity_eq_zero h, zero_add]

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_470234.main := by
  intro q u v w z a b c d t L hu hv hw hz h
  have h1 := OMA_Helpers.mult t (u * z) (a + d)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hu hz)
  have h2 := OMA_Helpers.mult t (w * v) (c + b)
    (by rw [Polynomial.eval_mul]; exact mul_ne_zero hw hv)
  have h3 : (u * z) * L ^ (a + d) = (w * v) * L ^ (c + b) := by
    rw [pow_add, pow_add]
    linear_combination h
  have h4 : a + d = c + b := by
    rw [← h1, ← h2]
    exact congrArg (Polynomial.rootMultiplicity t) h3
  omega
