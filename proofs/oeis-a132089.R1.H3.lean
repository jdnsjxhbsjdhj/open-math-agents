-- oeis-a132089.R1: L j 0 = (1 + 1)/2 = 1, so the first column of L * M is the row sum of M.
import OMAReductions.R_oeis_a132089_R1

open OMA.S_oeis_a132089

theorem L0 (j : ℕ) : L j 0 = 1 := by
  simp [L]


theorem OMA.solution : OMA.R_oeis_a132089_R1.H3 := by
  intro m i
  rw [Lpow]
  simp [L0]
