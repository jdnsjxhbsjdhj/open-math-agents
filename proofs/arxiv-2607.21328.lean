import OMAStatements.S_arxiv_2607_21328

open OMA.S_arxiv_2607_21328

theorem OMA.solution : type_of% @OMA.S_arxiv_2607_21328.main := by
  intro R _ Δ δ p q hΔδ hδΔ
  apply Matrix.ext
  intro i j
  fin_cases i <;> fin_cases j <;>
    simp [linearization, correction, Matrix.mul_apply, Fin.sum_univ_two]
  · noncomm_ring
  · simp [← mul_assoc, hΔδ]
  · simp [mul_assoc, hδΔ]
  · noncomm_ring
