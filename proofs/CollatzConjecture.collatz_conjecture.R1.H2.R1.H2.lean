import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1

/-! A trajectory minimum cannot be even (one step descends), or be 1 modulo 4
(three steps descend when the starting value exceeds 1). -/

open CollatzConjecture

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1.H2 := by
  intro n hn h
  have := h 1
  have := h 3
  simp [collatzStep, Nat.even_iff] at *
  split_ifs at * <;> omega
