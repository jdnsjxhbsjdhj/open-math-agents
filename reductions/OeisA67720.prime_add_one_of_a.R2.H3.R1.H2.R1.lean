import OMAReductions.R_OeisA67720_prime_add_one_of_a_R2_H3_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H2_R1

def H1 : Prop :=
  ∀ k p : ℕ, k ≤ 300 → 3 ≤ k → Even k → (k ^ 2 + 1).totient = k * (k + 1).totient →
    ¬ (k + 1).Prime →
    3 ≤ (k + 1).primeFactors.card →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    p.Prime → p % 4 = 1 → p ^ 2 ∣ k ^ 2 + 1 →
    p ∣ (k + 1).totient → p ∣ (k - (k + 1).totient) ^ 2 + 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k + 1 ∧ p ∣ q - 1) →
    (∃ s ∈ (k ^ 2 + 1).primeFactors, s % 4 = 1 ∧ (k ^ 2 + 1).factorization s = 1) →
    ((k ^ 2 + 1) / ∏ s ∈ (k ^ 2 + 1).primeFactors, s) ∣ (k + 1).totient →
    64 ∣ k * (k + 1).totient →
    k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False

def H2 : Prop :=
  ∀ k p : ℕ, 300 < k → 3 ≤ k → Even k → (k ^ 2 + 1).totient = k * (k + 1).totient →
    ¬ (k + 1).Prime →
    3 ≤ (k + 1).primeFactors.card →
    3 ≤ (k ^ 2 + 1).primeFactors.card →
    p.Prime → p % 4 = 1 → p ^ 2 ∣ k ^ 2 + 1 →
    p ∣ (k + 1).totient → p ∣ (k - (k + 1).totient) ^ 2 + 1 →
    (∃ q : ℕ, q.Prime ∧ q ∣ k + 1 ∧ p ∣ q - 1) →
    (∃ s ∈ (k ^ 2 + 1).primeFactors, s % 4 = 1 ∧ (k ^ 2 + 1).factorization s = 1) →
    ((k ^ 2 + 1) / ∏ s ∈ (k ^ 2 + 1).primeFactors, s) ∣ (k + 1).totient →
    64 ∣ k * (k + 1).totient →
    k + 1 ≤ (k + 1 - (k + 1).totient) ^ 2 → False

theorem main : H1 → H2 → OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1.H2 := by
  intro h1 h2 k p
  by_cases hle : k ≤ 300
  · exact h1 k p hle
  · exact h2 k p (by omega)

end OMA.R_OeisA67720_prime_add_one_of_a_R2_H3_R1_H2_R1
