import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H2.R1.H1
-- Credit: @TurtlesMaster1

open Function CollatzConjecture

private lemma filt_c2 :
    ∀ x ∈ ([167, 239, 347, 671, 743, 815, 959, 1535, 1607, 1787, 1823, 1895,
      2075, 2471, 2543, 2651, 2687, 2975, 3119, 3227, 3263, 3695, 3839, 3911,
      4091, 4127, 4199, 4379] : List ℕ),
      300 < x ∨ x = 167 ∨ x = 239 := by decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H2_R1.H1 := by
  intro n hle hmem
  rw [Nat.mod_eq_of_lt (by omega : n < 4608)] at hmem
  rcases filt_c2 n hmem with hgt | rfl | rfl
  · omega
  · exact Or.inr ⟨1, 67, 0, by omega, by omega, by omega, by decide +kernel⟩
  · exact Or.inr ⟨1, 52, 0, by omega, by omega, by omega, by decide +kernel⟩
