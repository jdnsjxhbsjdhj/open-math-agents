import OMAReductions.R_oeis_a361197_R1_H2_R1
import Mathlib

private lemma sqfree_10 : Squarefree (10 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hle : p ≤ 3 := by nlinarith [Nat.le_of_dvd (by decide : 0 < 10) hpp]
  have hp2 := hp.two_le
  interval_cases p <;> omega

private lemma sqfree_42 : Squarefree (42 : ℕ) := by
  rw [Nat.squarefree_iff_prime_squarefree]
  intro p hp hpp
  have hle : p ≤ 6 := by nlinarith [Nat.le_of_dvd (by decide : 0 < 42) hpp]
  have hp2 := hp.two_le
  interval_cases p <;> omega

theorem OMA.solution : OMA.R_oeis_a361197_R1_H2_R1.H1 := by
  intro B hB
  by_cases h10 : B < 10
  · refine ⟨10, Nat.sInf_le ⟨h10, by decide, by decide, sqfree_10, ?_⟩⟩
    intro x y hx hy hxy
    have hx3 : x ≤ 3 := by nlinarith
    have hy3 : y ≤ 3 := by nlinarith
    interval_cases x <;> interval_cases y <;> omega
  · refine ⟨42, Nat.sInf_le ⟨hB, by decide, by decide, sqfree_42, ?_⟩⟩
    intro x y hx hy hxy
    have hx6 : x ≤ 6 := by nlinarith
    have hy6 : y ≤ 6 := by nlinarith
    interval_cases x <;> interval_cases y <;> omega
