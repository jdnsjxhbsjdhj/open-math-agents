import OMAReductions.R_oeis_a248029_R1_H1_R1_H1_R1

/-!
Split H3 interval 1 < n at n = 301.
-/

namespace OMA.R_oeis_a248029_R1_H1_R1_H1_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → Odd n →
    Odd (∑ d ∈ n.divisors, d) → IsSquare n →
    (∀ k t : ℕ, 2^k ∣ (∑ d ∈ n.divisors, d) →
      (∀ p ∈ n.primeFactors, 2*t+3 ≤ p) →
      (2*t+1)*(2^(k+1))^2 < 2*(n.primeFactors.card+t)+1) →
    (∀ b t : ℕ, n = b*t → t.Coprime b → Odd t → Squarefree t → 2*b < (∑ j ∈ b.divisors, j)) ∧
    (∀ a u : ℕ, n = 2^a*u → Odd u → 2*u < (∑ j ∈ u.divisors, j)) ∧
    (∀ a u d : ℕ, n = 2^a*u → Odd u → d ∣ (∑ j ∈ u.divisors, j) → u+1 < d → 2*u < d) ∧
    (∀ d : ℕ, d ∣ 2*(∑ j ∈ n.divisors, j) → n+2 < d → 2*n < d) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ j ∈ n.divisors, j)

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → Odd n →
    Odd (∑ d ∈ n.divisors, d) → IsSquare n →
    (∀ k t : ℕ, 2^k ∣ (∑ d ∈ n.divisors, d) →
      (∀ p ∈ n.primeFactors, 2*t+3 ≤ p) →
      (2*t+1)*(2^(k+1))^2 < 2*(n.primeFactors.card+t)+1) →
    (∀ b t : ℕ, n = b*t → t.Coprime b → Odd t → Squarefree t → 2*b < (∑ j ∈ b.divisors, j)) ∧
    (∀ a u : ℕ, n = 2^a*u → Odd u → 2*u < (∑ j ∈ u.divisors, j)) ∧
    (∀ a u d : ℕ, n = 2^a*u → Odd u → d ∣ (∑ j ∈ u.divisors, j) → u+1 < d → 2*u < d) ∧
    (∀ d : ℕ, d ∣ 2*(∑ j ∈ n.divisors, j) → n+2 < d → 2*n < d) →
    ∃ m : ℕ, 0 < m ∧ m ≤ n ∧ (m+n) ∣ Nat.totient m * (∑ j ∈ n.divisors, j)

theorem main : H1 → H2 → OMA.R_oeis_a248029_R1_H1_R1_H1_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a248029_R1_H1_R1_H1_R1_H3_R1
