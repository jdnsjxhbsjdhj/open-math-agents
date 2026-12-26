import OMAReductions.R_oeis_a361301_R2

/-!
Split tail 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a361301_R2_H2_R1

open OMA.S_oeis_a361301

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
    (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
    2 * n + 1 = 2 ^ a * r + p

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∃ p a r : ℕ, p.Prime ∧ 1 ≤ a ∧ Odd r ∧ Squarefree r ∧
    (2 ≤ a → 1 < r ∧ ∀ q : ℕ, q.Prime → q ∣ r → 2 ^ a < q) ∧
    (∀ q : ℕ, q.Prime → q ∣ r →
      q ≤ (∑ d ∈ (2 ^ a * ∏ s ∈ r.primeFactors.filter (· < q), s).divisors, d) + 1) ∧
    2 * n + 1 = 2 ^ a * r + p

theorem main : H1 → H2 → OMA.R_oeis_a361301_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a361301_R2_H2_R1
