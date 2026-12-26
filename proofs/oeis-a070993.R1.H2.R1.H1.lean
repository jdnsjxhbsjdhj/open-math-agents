import OMAReductions.R_oeis_a070993_R1_H2_R1
import Mathlib

open OMA.S_oeis_a070993

theorem OMA.solution : OMA.R_oeis_a070993_R1_H2_R1.H1 := by
  constructor
  · decide
  · intro n i hn2 hi
    rcases (by omega : i = 0 ∨ i = 1 ∨ i = 2 ∨ 3 ≤ i) with rfl | rfl | rfl | hi3
    · simp at hi
    · simp only [Function.iterate_one, T] at hi
      split_ifs at hi <;> omega
    · rw [Function.iterate_succ_apply', Function.iterate_one] at hi
      by_cases h0 : n % 2 = 0
      · have h1 : T n = n / 2 := by simp [T, h0]
        rw [h1] at hi
        unfold T at hi
        split_ifs at hi <;> omega
      · have h1 : T n = 3 * n + 1 := by simp [T, h0]
        rw [h1] at hi
        have hev : (3 * n + 1) % 2 = 0 := by omega
        have h2 : T (3 * n + 1) = (3 * n + 1) / 2 := by simp [T, hev]
        rw [h2] at hi
        omega
    · exact hi3
