import OMAReductions.R_oeis_a201560_R1_H2_R1

/-!
Split H1 interval 1 < n at n = 301.
-/

namespace OMA.R_oeis_a201560_R1_H2_R1_H1_R1

open OMA.S_oeis_a201560
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → Squarefree n → a n = 0 →
    2 ∉ n.primeFactors →
    (∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∧ n/p ≡ 1 [MOD p]) →
    (∑ p ∈ n.primeFactors, n/p) = n+1 →
    (∀ m : ℕ, (∀ p ∈ n.primeFactors, p % m = 1) →
      2 ≡ n.primeFactors.card [MOD (m*m)] ∧ m*m+2 ≤ n.primeFactors.card) → n.Prime

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → Squarefree n → a n = 0 →
    2 ∉ n.primeFactors →
    (∀ p ∈ n.primeFactors, p-1 ∣ n-1 ∧ n/p ≡ 1 [MOD p]) →
    (∑ p ∈ n.primeFactors, n/p) = n+1 →
    (∀ m : ℕ, (∀ p ∈ n.primeFactors, p % m = 1) →
      2 ≡ n.primeFactors.card [MOD (m*m)] ∧ m*m+2 ≤ n.primeFactors.card) → n.Prime

theorem main : H1 → H2 → OMA.R_oeis_a201560_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a201560_R1_H2_R1_H1_R1
