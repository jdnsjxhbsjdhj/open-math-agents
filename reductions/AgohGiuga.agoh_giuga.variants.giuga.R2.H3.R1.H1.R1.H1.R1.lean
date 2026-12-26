import OMAReductions.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H1_R1

open scoped BigOperators Nat
open OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 4 = 1 → 5 ∈ n.primeFactors → n % 25 = 5 →
    100000000 * k < 5000 * n.primeFactors.card + 127300000 →
    (∃ p ∈ n.primeFactors, p % 4 = 1) →
    4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    (∀ p ∈ n.primeFactors, 5 ≤ p) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    2 ≤ k → n.primeFactors.card % 4 = (k + 1) % 4 →
    (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = (k + 1) % 4 →
    (∑ p ∈ n.primeFactors, p ≡ k + n [MOD 24]) →
    (∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) → False

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → n.Composite → Squarefree n → Odd n → ¬ (3 ∣ n) →
    n % 4 = 1 → 5 ∈ n.primeFactors → n % 25 = 5 →
    100000000 * k < 5000 * n.primeFactors.card + 127300000 →
    (∃ p ∈ n.primeFactors, p % 4 = 1) →
    4 ∣ (n.primeFactors.filter (fun p => p % 4 = 3)).card →
    (∀ p ∈ n.primeFactors, 5 ≤ p) →
    (∀ p ∈ n.primeFactors, p * (p - 1) ∣ (n / p - 1)) →
    (∀ p ∈ n.primeFactors, ∀ q ∈ n.primeFactors, ¬ (p ∣ (q - 1))) →
    2 ≤ k → n.primeFactors.card % 4 = (k + 1) % 4 →
    (n.primeFactors.filter (fun p => p % 4 = 1)).card % 4 = (k + 1) % 4 →
    (∑ p ∈ n.primeFactors, p ≡ k + n [MOD 24]) →
    (∑ p ∈ n.primeFactors, (1 / (p : ℚ)) - 1 / (n : ℚ) = (k : ℚ)) → False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1.H1 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_AgohGiuga_agoh_giuga_variants_giuga_R2_H3_R1_H1_R1_H1_R1
