import OMAReductions.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2

/-!
Split H2 at d = 300.
-/

namespace OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1

open CollatzConjecture
open Classical

def H1 : Prop :=
  ∀ d M : ℕ, d ≤ 300 → 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ m ∈ @Finset.filter ℕ
      (fun m => 13 ≤ m ∧ (m % 6 = 1 ∨ m % 6 = 3) ∧
        ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (3 ^ k)),
      (1 : ℚ) / m ≤ (k : ℚ)

def H2 : Prop :=
  ∀ d M : ℕ, 300 < d → 0 < d → ∃ k : ℕ, M ≤ k ∧
    (d : ℚ) * ∑ m ∈ @Finset.filter ℕ
      (fun m => 13 ≤ m ∧ (m % 6 = 1 ∨ m % 6 = 3) ∧
        ¬ ∃ t : ℕ, collatzStep^[t] m = 1)
      (fun _ => Classical.propDecidable _) (Finset.range (3 ^ k)),
      (1 : ℚ) / m ≤ (k : ℚ)

theorem main : H1 → H2 → OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2.H2 := by
  intro h1 h2 d M
  by_cases hle : d ≤ 300
  · exact h1 d M hle
  · exact h2 d M (by omega)

end OMA.R_CollatzConjecture_collatz_conjecture_R3_H1_R4_H2_R2_H2_R1
