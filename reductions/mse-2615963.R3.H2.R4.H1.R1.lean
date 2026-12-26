import OMAReductions.R_mse_2615963_R3_H2_R4

/-!
Split H1 interval 1 < n at n = 301.
-/

namespace OMA.R_mse_2615963_R3_H2_R4_H1_R1

open OMA.R_mse_2615963_R3

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    n % 4 = 1 → ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors,
      ((p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧
        Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      ((p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧
        Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))) →
    (∀ p ∈ n.primeFactors, (p - 1).Coprime n ∨ (p + 1).Coprime n) → False

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ¬ n.Prime → Squarefree n → Odd n → 5 ≤ n.primeFactors.card →
    n % 4 = 1 → ¬ 3 ∣ n →
    (∀ p ∈ n.primeFactors,
      ((p - 1) ∣ (n - 1) ∧ ¬ ((p + 1) ∣ (n - 1)) ∧
        Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) 1) ∨
      ((p + 1) ∣ (n - 1) ∧ ¬ ((p - 1) ∣ (n - 1)) ∧
        Int.ModEq (p : ℤ) ((n / p : ℕ) : ℤ) (-1))) →
    (∀ p ∈ n.primeFactors, (p - 1).Coprime n ∨ (p + 1).Coprime n) → False

theorem main : H1 → H2 → OMA.R_mse_2615963_R3_H2_R4.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mse_2615963_R3_H2_R4_H1_R1
