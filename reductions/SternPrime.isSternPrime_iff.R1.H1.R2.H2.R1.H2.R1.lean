import OMAReductions.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1

/-!
Split tail 1643 < q at q = 2643.
-/

namespace OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1_H2_R1

def H1 : Prop :=
  ∀ q : ℕ, 1643 < q → q ≤ 2643 → q.Prime → q % 3 = 2 → (¬ ∃ b : ℕ, 0 < b ∧ q = 3 + 2 * b ^ 2) → (¬ ∃ b : ℕ, 0 < b ∧ q = 5 + 2 * b ^ 2) → ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime

def H2 : Prop :=
  ∀ q : ℕ, 2643 < q → q.Prime → q % 3 = 2 → (¬ ∃ b : ℕ, 0 < b ∧ q = 3 + 2 * b ^ 2) → (¬ ∃ b : ℕ, 0 < b ∧ q = 5 + 2 * b ^ 2) → ∃ b : ℕ, 0 < b ∧ (18 * b ^ 2) % 5 ≠ q % 5 ∧ (q - 18 * b ^ 2).Prime

theorem main : H1 → H2 → OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1.H2 := by
  intro h1 h2 q hlo
  by_cases hle : q ≤ 2643
  · exact h1 q hlo hle
  · exact h2 q (by omega)

end OMA.R_SternPrime_isSternPrime_iff_R1_H1_R2_H2_R1_H2_R1
