import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2

/-!
Split H4 interval 3 ≤ k at k = 303.
-/

namespace OMA.R_OeisA67720_prime_add_one_of_a_R2_H4_R1

def H1 : Prop :=
  ∀ k : ℕ, 3 ≤ k → k ≤ 303 → (k ^ 2 + 1).totient = k * (k + 1).totient →
    ¬ (k + 1).Prime →
    2 ≤ (k + 1).primeFactors.card →
    Squarefree (k ^ 2 + 1) →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    (∀ q ∈ (k ^ 2 + 1).primeFactors, q = 2 ∨ q % 4 = 1) →
    16 ∣ k * (k + 1).totient →
    (Even k → 64 ∣ k * (k + 1).totient) →
    k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False

def H2 : Prop :=
  ∀ k : ℕ, 303 < k → (k ^ 2 + 1).totient = k * (k + 1).totient →
    ¬ (k + 1).Prime →
    2 ≤ (k + 1).primeFactors.card →
    Squarefree (k ^ 2 + 1) →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    (∀ q ∈ (k ^ 2 + 1).primeFactors, q = 2 ∨ q % 4 = 1) →
    16 ∣ k * (k + 1).totient →
    (Even k → 64 ∣ k * (k + 1).totient) →
    k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False

theorem main : H1 → H2 → OMA.R_OeisA67720_prime_add_one_of_a_R2.H4 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 303
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA67720_prime_add_one_of_a_R2_H4_R1
