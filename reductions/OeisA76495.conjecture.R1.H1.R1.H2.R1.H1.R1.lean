import OMAReductions.R_OeisA76495_conjecture_R1_H1_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H1_R1

open ArithmeticFunction Finset SigmaFive

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → ¬ IsSquare n → 9 ≤ n.primeFactors.card → 3 ∣ n →
    (n.primeFactors.card ≤ 15 → 5 ∣ n) →
    (n.primeFactors.card ≤ 11 → 7 ∣ n) →
    (n.primeFactors.card ≤ 9 → 11 ∣ n) →
    (∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧
      (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5) →
    sigma 1 n ≠ 3*n+5

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → ¬ IsSquare n → 9 ≤ n.primeFactors.card → 3 ∣ n →
    (n.primeFactors.card ≤ 15 → 5 ∣ n) →
    (n.primeFactors.card ≤ 11 → 7 ∣ n) →
    (n.primeFactors.card ≤ 9 → 11 ∣ n) →
    (∀ p ∈ n.primeFactors, (Odd (n.factorization p) → n.gcd (p+1) ∣ 5) ∧
      (n.gcd (p-1)).gcd (n.factorization p+1) ∣ 5) →
    sigma 1 n ≠ 3*n+5

theorem main : H1 → H2 → OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_OeisA76495_conjecture_R1_H1_R1_H2_R1_H1_R1
