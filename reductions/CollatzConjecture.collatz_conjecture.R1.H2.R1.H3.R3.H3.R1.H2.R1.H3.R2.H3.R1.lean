import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2

/-!
Split H3 interval 600000 ≤ n at n = 1574575419577561356470.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1

open Function Finset CollatzConjecture

def H1 : Prop :=
  ∀ n : ℕ, 600000 ≤ n → n ≤ 1574575419577561356470 → n < 3149150839155122112940 → ∃ i : ℕ, collatzStep^[i] n < n

def H2 : Prop :=
  ∀ n : ℕ, 1574575419577561356470 < n → n < 3149150839155122112940 → ∃ i : ℕ, collatzStep^[i] n < n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1574575419577561356470
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R1_H2_R1_H3_R3_H3_R1_H2_R1_H3_R2_H3_R1
