import OMAReductions.R_oeis_a087485_R1_H2_R1
import Mathlib

open OMA.S_oeis_a087485

theorem OMA.solution : OMA.R_oeis_a087485_R1_H2_R1.H1 := by
  intro x p q hD hpq hlt hmul
  have hpqZ : (p : ℤ) < (q : ℤ) := by exact_mod_cast hpq
  refine ⟨(2 * (x : ℤ) - sigma x) * p - sigma x,
          (2 * (x : ℤ) - sigma x) * q - sigma x,
          by linarith, by nlinarith, hmul, by ring, by ring⟩
