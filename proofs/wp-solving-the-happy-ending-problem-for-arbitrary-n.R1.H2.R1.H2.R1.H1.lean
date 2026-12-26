import OMAReductions.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1_H2_R1
import Mathlib

/-! The three points span a nondegenerate triangle: if the determinant vanished, `a` would lie on
the line through `b` and `c` (with the projection coefficient `⟪a - b, c - b⟫ / ‖c - b‖²`), so
`{a, b, c}` would be a collinear 3-subset of `S`. -/

theorem OMA.solution : OMA.R_wp_solving_the_happy_ending_problem_for_arbitrary_n_R1_H2_R1_H2_R1.H1 := by
  intro S hS a _ b _ c _ _ hbc hca hdet
  have hD : (c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2 ≠ 0 := fun h =>
    hbc (by ext i; fin_cases i <;> simp <;> nlinarith)
  apply hS {a, b, c} <;> simp [Finset.subset_iff, *, hca.symm]
  apply collinear_insert_of_mem_affineSpan_pair
  rw [← vsub_vadd a b, vadd_left_mem_affineSpan_pair]
  use ((a 0 - b 0) * (c 0 - b 0) + (a 1 - b 1) * (c 1 - b 1)) / ((c 0 - b 0) ^ 2 + (c 1 - b 1) ^ 2)
  ext i
  fin_cases i <;> simp <;> field_simp
  · linear_combination (c 1 - b 1) * hdet
  · linear_combination (b 0 - c 0) * hdet
