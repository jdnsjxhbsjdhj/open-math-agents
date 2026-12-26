import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1

/-!
Split H2 at m = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H2_R1

open CollatzConjecture
open scoped Classical

def H1 : Prop :=
  ∀ m N : ℕ, m ≤ 300 → 2 ≤ m → 2 ≤ N → ∃ Y a : ℕ, N ≤ Y ∧ 0 < a ∧
    ((2 ^ m : ℕ) : ℚ) * ∑ r ∈ (Finset.Ico 1 Y).filter
      (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ ¬ ∃ t k : ℕ, collatzStep^[t] r = 2 ^ k * a),
      (1 : ℚ) / r < ∑ n ∈ Finset.Ico 1 Y, (1 : ℚ) / n

def H2 : Prop :=
  ∀ m N : ℕ, 300 < m → 2 ≤ m → 2 ≤ N → ∃ Y a : ℕ, N ≤ Y ∧ 0 < a ∧
    ((2 ^ m : ℕ) : ℚ) * ∑ r ∈ (Finset.Ico 1 Y).filter
      (fun r => (r % 6 = 1 ∨ r % 6 = 5) ∧ ¬ ∃ t k : ℕ, collatzStep^[t] r = 2 ^ k * a),
      (1 : ℚ) / r < ∑ n ∈ Finset.Ico 1 Y, (1 : ℚ) / n

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1.H2 := by
  intro h1 h2 m N
  by_cases hle : m ≤ 300
  · exact h1 m N hle
  · exact h2 m N (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R1_H2_R1_H2_R1
