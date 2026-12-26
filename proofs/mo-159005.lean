import OMAStatements.S_mo_159005
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_159005.main := by
  intro R _ I
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g g' h h'
    simp only [Matrix.mul_apply, Fin.sum_univ_two]
    refine ⟨I.add_mem (I.mul_mem_right _ h) (I.mul_mem_left _ h'), ?_, ?_⟩
    · rw [add_sub_cancel_left]
      exact I.mul_mem_left _ h'
    · rw [add_sub_cancel_right]
      exact I.mul_mem_right _ h
  · intro g _ h
    rw [Matrix.inv_def, Matrix.adjugate_fin_two]
    simpa using I.mul_mem_left (Ring.inverse g.det) h
  · intro x
    simp
  · intro y
    simp
  · intro t x
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]
