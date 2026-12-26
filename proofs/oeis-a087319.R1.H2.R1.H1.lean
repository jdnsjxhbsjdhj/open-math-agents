import OMAReductions.R_oeis_a087319_R1_H2_R1
import Mathlib

open OMA.S_oeis_a087319

theorem OMA.solution : OMA.R_oeis_a087319_R1_H2_R1.H1 := by
  have hdec : ∀ n ∈ ({12, 20, 28, 48, 50, 52, 55} : Finset ℕ),
      ∀ k ∈ Finset.range 2, tau (n ^ k + 1) ≠ tau n := by
    decide
  intro n hn k hle
  exact hdec n hn k (Finset.mem_range.mpr (by omega))
