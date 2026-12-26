import OMAReductions.R_oeis_a059928_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a059928_R1_H2_R1.H1 := by
  rintro m ⟨q, hq, rfl⟩
  rwa [Nat.sqrt_eq]
