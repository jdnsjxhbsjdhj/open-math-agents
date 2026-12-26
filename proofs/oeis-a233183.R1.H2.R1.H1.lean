import OMAReductions.R_oeis_a233183_R1_H2_R1
import Mathlib

theorem OMA.solution : OMA.R_oeis_a233183_R1_H2_R1.H1 := by
  intro n hn hcases
  rcases hcases with h1 | h2 | h3
  · refine ⟨1, n - 1, by omega, by omega, by omega, ?_⟩
    have hc : Nat.choose (2 * 1) 1 = 2 := by decide
    have hm : n - 1 - 1 = n - 2 := by omega
    rwa [hc, hm]
  · refine ⟨2, n - 2, by omega, by omega, by omega, ?_⟩
    have hc : Nat.choose (2 * 2) 2 = 6 := by decide
    have hm : n - 2 - 1 = n - 3 := by omega
    rwa [hc, hm]
  · refine ⟨3, n - 3, by omega, by omega, by omega, ?_⟩
    have hc : Nat.choose (2 * 3) 3 = 20 := by decide
    have hm : n - 3 - 1 = n - 4 := by omega
    rwa [hc, hm]
