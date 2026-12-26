import OMAStatements.S_mo_359888
import Mathlib

namespace OMA.P_mo_359888

open OMA.S_mo_359888

end OMA.P_mo_359888

open OMA.P_mo_359888 OMA.S_mo_359888 in
theorem OMA.solution : type_of% @OMA.S_mo_359888.main := by
  intro R _ g₁ g₂ α β t u
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sym2]
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [sym2, Matrix.mul_apply, Fin.sum_univ_two, Fin.sum_univ_three]
      ring
  · simp [sym2, Matrix.trace, Matrix.diag, Matrix.det_fin_two, Fin.sum_univ_two, Fin.sum_univ_three]
    ring
  · simp [sym2, Matrix.det_fin_three, Matrix.det_fin_two]
    ring
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [sym2]
  · simp [sym2, Matrix.det_fin_three, Matrix.one_apply]
  · ext i j
    fin_cases i <;> fin_cases j <;>
    · simp [sym2, discForm, Matrix.mul_apply, Matrix.det_fin_two, Fin.sum_univ_three]
      ring
