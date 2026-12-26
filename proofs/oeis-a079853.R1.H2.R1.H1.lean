import OMAReductions.R_oeis_a079853_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a079853_R1_H2_R1.H1 := by
  intro p hp hgt hle hmod
  rcases (by omega :
      p = 3 ∨ p = 4 ∨ p = 5 ∨ p = 6 ∨ p = 7 ∨ p = 8 ∨
      p = 9 ∨ p = 10 ∨ p = 11 ∨ p = 12 ∨ p = 13) with
    rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · decide
  · exact absurd hp (by decide)
  · revert hmod; decide
  · exact absurd hp (by decide)
  · revert hmod; decide
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · exact absurd hp (by decide)
  · decide
  · exact absurd hp (by decide)
  · revert hmod; decide
