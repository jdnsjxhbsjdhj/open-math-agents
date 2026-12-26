import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1

/-!
Split tail 2 ≤ N at N = 302.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1_H2_R1

open CollatzConjecture
open scoped Classical

def H1 : Prop :=
  ∀ N : ℕ, 2 ≤ N → N ≤ 302 → ∃ X a : ℕ, N ≤ X ∧ 0 < a ∧
    (4 : ℚ) * ∑ m ∈ (Finset.Ico 1 X).filter
      (fun m => Odd m ∧ ¬ ∃ t k : ℕ, collatzStep^[t] m = 2 ^ k * a), (1 : ℚ) / m <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

def H2 : Prop :=
  ∀ N : ℕ, 302 < N → ∃ X a : ℕ, N ≤ X ∧ 0 < a ∧
    (4 : ℚ) * ∑ m ∈ (Finset.Ico 1 X).filter
      (fun m => Odd m ∧ ¬ ∃ t k : ℕ, collatzStep^[t] m = 2 ^ k * a), (1 : ℚ) / m <
    ∑ n ∈ Finset.Ico 1 X, (1 : ℚ) / n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1.H2 := by
  intro h1 h2 N hlo
  by_cases hle : N ≤ 302
  · exact h1 N hlo hle
  · exact h2 N (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H1_R1_H2_R1
