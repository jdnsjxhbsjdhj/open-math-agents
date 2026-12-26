import OMAStatements.S_arxiv_2603_02868
import Mathlib

theorem OMA.solution : type_of% @OMA.S_arxiv_2603_02868.main := by
  intro H J hH
  have h : ∀ x, ∑ j : Fin 3, ∑ k : Fin 3,
      (H x j k * J x j k - H x j k * J x k j) = 0 := by
    intro x
    simp only [Fin.sum_univ_three]
    rw [hH x 1 0, hH x 2 0, hH x 2 1]
    ring
  simp only [h, MeasureTheory.integral_zero]
