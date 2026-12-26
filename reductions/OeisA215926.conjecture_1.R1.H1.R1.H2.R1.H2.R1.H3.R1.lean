import OMAReductions.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1

/-!
Split H3 at k = 300.
-/

namespace OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H3_R1

open ArithmeticFunction Finset
open scoped ArithmeticFunction.sigma

def H1 : Prop :=
  ∀ k n : ℕ, k ≤ 300 → 5 ≤ k → k ≤ 6 → n ≤ (8*(k+1))^(4^k) →
    Odd n → IsSquare n → n.primeFactors.card = k → 3^12 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    1 + σ 1 n ≠ 2*n

def H2 : Prop :=
  ∀ k n : ℕ, 300 < k → 5 ≤ k → k ≤ 6 → n ≤ (8*(k+1))^(4^k) →
    Odd n → IsSquare n → n.primeFactors.card = k → 3^12 ∣ n →
    (∀ p : ℕ, p.Prime → p ∣ n → (σ 1 (n / p ^ n.factorization p) + 1) % p = 0) →
    1 + σ 1 n ≠ 2*n

theorem main : H1 → H2 → OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 k n
  by_cases hle : k ≤ 300
  · exact h1 k n hle
  · exact h2 k n (by omega)

end OMA.R_OeisA215926_conjecture_1_R1_H1_R1_H2_R1_H2_R1_H3_R1
