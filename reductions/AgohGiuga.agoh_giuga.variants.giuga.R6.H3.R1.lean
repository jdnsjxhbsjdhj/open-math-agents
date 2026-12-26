import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R6

/-!
Split H3 at n = 300.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R6_H3_R1

open AgohGiuga
open scoped Nat

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    Nat.Coprime n n.totient → 2 ^ n.primeFactors.card ∣ n.totient →
    (∃ k Λ : ℕ,
      1 ≤ k ∧ ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      Λ = n.primeFactors.lcm (fun p => p - 1) ∧
      Λ ∣ n - 1 ∧ Λ ∣ n.totient ∧ 2 ∣ Λ ∧ Nat.Coprime n Λ ∧
      ¬ (7 ∣ n) ∧ ¬ (7 ∣ Λ) ∧ ¬ (7 ∣ n.totient) ∧
      (∀ p ∈ n.primeFactors, p % 7 ≠ 0 ∧ p % 7 ≠ 1) ∧
      3 ∣ n ∧ n % 18 = 3 ∧ ¬ (3 ∣ n.totient) ∧ (∀ p ∈ n.primeFactors, p = 3 ∨ p % 3 = 2)) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, p ^ 2 * (p - 1) ∣ n - p) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    Nat.Coprime n n.totient → 2 ^ n.primeFactors.card ∣ n.totient →
    (∃ k Λ : ℕ,
      1 ≤ k ∧ ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      Λ = n.primeFactors.lcm (fun p => p - 1) ∧
      Λ ∣ n - 1 ∧ Λ ∣ n.totient ∧ 2 ∣ Λ ∧ Nat.Coprime n Λ ∧
      ¬ (7 ∣ n) ∧ ¬ (7 ∣ Λ) ∧ ¬ (7 ∣ n.totient) ∧
      (∀ p ∈ n.primeFactors, p % 7 ≠ 0 ∧ p % 7 ≠ 1) ∧
      3 ∣ n ∧ n % 18 = 3 ∧ ¬ (3 ∣ n.totient) ∧ (∀ p ∈ n.primeFactors, p = 3 ∨ p % 3 = 2)) →
    False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R6.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R6_H3_R1
