import OMAReductions.R_OeisA67720_prime_add_one_of_a_R1

/-!
Split H1 interval 1 < k at k = 301.
-/

namespace OMA.R_OeisA67720_prime_add_one_of_a_R1_H1_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 < k → k ≤ 301 → Odd k →
    (k ^ 2 + 1).totient = k * (k + 1).totient →
    (∀ p d : ℕ, p.Prime → k = p * d → p ≤ d ^ 2) →
    ¬ (k ^ 2 + 1).Prime →
    (∀ p q : ℕ, p.Prime → q.Prime → k ^ 2 + 1 ≠ p * q) →
    16 ∣ (k + 1).totient →
    (∀ p : ℕ, p.Prime → k + 1 ≠ 2 * p ∧ k + 1 ≠ 4 * p ∧ k + 1 ≠ 8 * p) → False

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → Odd k →
    (k ^ 2 + 1).totient = k * (k + 1).totient →
    (∀ p d : ℕ, p.Prime → k = p * d → p ≤ d ^ 2) →
    ¬ (k ^ 2 + 1).Prime →
    (∀ p q : ℕ, p.Prime → q.Prime → k ^ 2 + 1 ≠ p * q) →
    16 ∣ (k + 1).totient →
    (∀ p : ℕ, p.Prime → k + 1 ≠ 2 * p ∧ k + 1 ≠ 4 * p ∧ k + 1 ≠ 8 * p) → False

theorem main : H1 → H2 → OMA.R_OeisA67720_prime_add_one_of_a_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_OeisA67720_prime_add_one_of_a_R1_H1_R1
