import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R5

/-!
Split H3 at n = 300.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R5_H3_R1

open AgohGiuga
open scoped Nat

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k Λ : ℕ,
      1 ≤ k ∧ ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      Λ = n.primeFactors.lcm (fun p => p - 1) ∧
      Λ ∣ n - 1 ∧ 2 ∣ Λ ∧ Nat.Coprime n Λ ∧
      n.primeFactors.card ≤ (Λ / 2).divisors.card ∧
      (∀ p ∈ n.primeFactors, p ≤ Λ + 1) ∧
      ¬ (5 ∣ n) ∧ ¬ (5 ∣ Λ) ∧ (∀ p ∈ n.primeFactors, p % 5 ≠ 0 ∧ p % 5 ≠ 1) ∧
      4 ∣ Λ ∧ n % 4 = 1 ∧ (∃ p ∈ n.primeFactors, p % 4 = 1)) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n.Composite → Squarefree n → Odd n →
    4 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∃ k Λ : ℕ,
      1 ≤ k ∧ ∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ) ∧
      Λ = n.primeFactors.lcm (fun p => p - 1) ∧
      Λ ∣ n - 1 ∧ 2 ∣ Λ ∧ Nat.Coprime n Λ ∧
      n.primeFactors.card ≤ (Λ / 2).divisors.card ∧
      (∀ p ∈ n.primeFactors, p ≤ Λ + 1) ∧
      ¬ (5 ∣ n) ∧ ¬ (5 ∣ Λ) ∧ (∀ p ∈ n.primeFactors, p % 5 ≠ 0 ∧ p % 5 ≠ 1) ∧
      4 ∣ Λ ∧ n % 4 = 1 ∧ (∃ p ∈ n.primeFactors, p % 4 = 1)) →
    False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R5.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R5_H3_R1
