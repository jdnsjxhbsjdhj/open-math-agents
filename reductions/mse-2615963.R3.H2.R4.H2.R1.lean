import OMAReductions.R_mse_2615963_R3_H2_R4

/-!
Split tail 1 < n at n = 301.
-/

namespace OMA.R_mse_2615963_R3_H2_R4_H2_R1

open OMA.R_mse_2615963_R3

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    n % 4 = 3 →
    (∀ p ∈ n.primeFactors,
      (p % 4 = 3 ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ (2 * (p - 1) * p) ∣ (n / p - 1)) ∨
      (p % 4 = 1 ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ (2 * (p + 1) * p) ∣ (n / p + 1))) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    n % 4 = 3 →
    (∀ p ∈ n.primeFactors,
      (p % 4 = 3 ∧ ¬ ((p + 1) ∣ (n - 1)) ∧ (2 * (p - 1) * p) ∣ (n / p - 1)) ∨
      (p % 4 = 1 ∧ ¬ ((p - 1) ∣ (n - 1)) ∧ (2 * (p + 1) * p) ∣ (n / p + 1))) →
    False

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R4.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mse_2615963_R3_H2_R4_H2_R1
