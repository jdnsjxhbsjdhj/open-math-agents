import OMAStatements.S_mo_323520
import Mathlib

namespace OMA.P_mo_323520

open OMA.S_mo_323520

end OMA.P_mo_323520

open OMA.P_mo_323520 OMA.S_mo_323520 in
theorem OMA.solution : type_of% @OMA.S_mo_323520.main := by
  intro n
  have hA : alexMat = 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [alexMat, intPair22, Matrix.of_apply, Matrix.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; decide)
  have hT : t3Mat = 1 := by
    apply Matrix.ext; intro i j
    fin_cases i <;> fin_cases j <;>
      (simp only [t3Mat, intPair21, Matrix.of_apply, Matrix.one_apply,
        Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
        Matrix.head_cons, Matrix.tail_cons]; decide)
  refine ⟨?_, by decide, by decide, by decide, ⟨hA, by rw [hA, Matrix.det_one]⟩, ?_,
    ⟨hT, by rw [hT, Matrix.det_one]⟩, ?_⟩
  · intro hn
    have h := add_pow (-1 : ℤ) (1 : ℤ) n
    simp only [neg_add_cancel, zero_pow (by omega : n ≠ 0), one_pow, mul_one] at h
    exact h.symm
  · unfold intPair31
    decide
  · decide
