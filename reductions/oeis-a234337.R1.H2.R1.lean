import OMAReductions.R_oeis_a234337_R1

/-!
Split H2 at b = 300.
-/

namespace OMA.R_oeis_a234337_R1_H2_R1

def H1 : Prop :=
  ∀ b : ℕ, b ≤ 300 → b = 2 ∨ b = 3 ∨ b = 4 → ∀ n : ℕ, 40 < n →
    ∃ k, 0 < k ∧ k < n - 2 ∧ (b ^ k + b ^ (Nat.totient (n - k) / 2) - 1).Prime

def H2 : Prop :=
  ∀ b : ℕ, 300 < b → b = 2 ∨ b = 3 ∨ b = 4 → ∀ n : ℕ, 40 < n →
    ∃ k, 0 < k ∧ k < n - 2 ∧ (b ^ k + b ^ (Nat.totient (n - k) / 2) - 1).Prime

theorem main : H1 → H2 → OMA.R_oeis_a234337_R1.H2 := by
  intro h1 h2 b
  by_cases hle : b ≤ 300
  · exact h1 b hle
  · exact h2 b (by omega)

end OMA.R_oeis_a234337_R1_H2_R1
