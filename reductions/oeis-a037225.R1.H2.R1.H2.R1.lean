import OMAReductions.R_oeis_a037225_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a037225_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ¬ (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 * n + 1) →
    (∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) → 4 ≤ (2 * n + 1).primeFactors.card →
    ¬ (2 * n + 1).totient ∣ 2 * n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ¬ (∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ 2 * n + 1) →
    (∃ d : ℕ, d ∣ 2 * n + 1 ∧ 1 < d ∧ d < 2 * n + 1) → 4 ≤ (2 * n + 1).primeFactors.card →
    ¬ (2 * n + 1).totient ∣ 2 * n

theorem main : H1 → H2 → OMA.R_oeis_a037225_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a037225_R1_H2_R1_H2_R1
