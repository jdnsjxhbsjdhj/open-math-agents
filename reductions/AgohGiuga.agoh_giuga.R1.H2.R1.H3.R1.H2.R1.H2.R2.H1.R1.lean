import OMAReductions.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2

/-!
Split H1 at n = 300.
-/

namespace OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1

open Finset
open scoped BigOperators

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → Odd n → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 4 * (p * (p - 1)) ∣ n / p - 1) →
    n % 4 = 3 → (∀ p ∈ n.primeFactors, p % 4 = 3) → n.primeFactors.card % 4 = 1 →
    0 < k → 4 ∣ k → ∑ p ∈ n.primeFactors, n / p = n * k + 1 →
    (∀ p ∈ n.primeFactors, p % 8 = 7) →
    (∃ p ∈ n.primeFactors, 10^42 < p) →
    (k : ZMod 64) + (n.primeFactors.card : ZMod 64) = 1 → False

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → Odd n → Squarefree n → 3 ≤ n.primeFactors.card →
    (∀ p ∈ n.primeFactors, 4 * (p * (p - 1)) ∣ n / p - 1) →
    n % 4 = 3 → (∀ p ∈ n.primeFactors, p % 4 = 3) → n.primeFactors.card % 4 = 1 →
    0 < k → 4 ∣ k → ∑ p ∈ n.primeFactors, n / p = n * k + 1 →
    (∀ p ∈ n.primeFactors, p % 8 = 7) →
    (∃ p ∈ n.primeFactors, 10^42 < p) →
    (k : ZMod 64) + (n.primeFactors.card : ZMod 64) = 1 → False

theorem main : H1 → H2 → OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2.H1 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_AgohGiuga_agoh_giuga_R1_H2_R1_H3_R1_H2_R1_H2_R2_H1_R1
