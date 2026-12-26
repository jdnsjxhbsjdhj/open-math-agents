import OMAReductions.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2

/-!
Split tail 512 < n at n = 812.
-/

namespace OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 512 < n → n ≤ 812 → Even n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p)) →
    (∃ m : ℕ, n = 2 * m ^ 2) →
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

def H2 : Prop :=
  ∀ n : ℕ, 812 < n → Even n →
    (∀ p ∈ n.primeFactors, p ≠ 2 → Even (n.factorization p)) →
    (∃ m : ℕ, n = 2 * m ^ 2) →
    ∃ i, ((fun m => ArithmeticFunction.sigma 1 m - 1)^[i] n).Prime

theorem main : H1 → H2 → OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 812
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_Erdos409_erdos_409_variants_sigma_prime_termination_R1_H2_R1_H2_R2_H2_R1
