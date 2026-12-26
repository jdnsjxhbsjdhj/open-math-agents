import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2

/-!
Split H2 at n = 300.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) → 5 ∣ n → ¬ 7 ∣ n →
    n % 4 = 1 →
    n.primeFactors.card % 4 = 2 → 106 ≤ n.primeFactors.card →
    (n.primeFactors.card : ZMod 16) = 2 +
      2 * ((n.primeFactors.filter (fun p => p % 4 = 3)).card : ZMod 16) +
      8 * ((n.primeFactors.filter (fun p => p % 8 = 3)).card : ZMod 16) →
    (∃ p ∈ n.primeFactors, p % 4 = 1) →
    4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = 2 →
    (∀ p ∈ n.primeFactors, 5 ≤ p ∧ p % 5 ≠ 1) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = 1) →
    False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) → 5 ∣ n → ¬ 7 ∣ n →
    n % 4 = 1 →
    n.primeFactors.card % 4 = 2 → 106 ≤ n.primeFactors.card →
    (n.primeFactors.card : ZMod 16) = 2 +
      2 * ((n.primeFactors.filter (fun p => p % 4 = 3)).card : ZMod 16) +
      8 * ((n.primeFactors.filter (fun p => p % 8 = 3)).card : ZMod 16) →
    (∃ p ∈ n.primeFactors, p % 4 = 1) →
    4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = 2 →
    (∀ p ∈ n.primeFactors, 5 ≤ p ∧ p % 5 ≠ 1) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    (∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = 1) →
    False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H2_R1_H1_R2_H2_R1
