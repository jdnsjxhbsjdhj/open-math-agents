import OMAReductions.R_oeis_a064807_R1_H3_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H1_R1

open ArithmeticFunction
open scoped Classical

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → n % 9 = 5 → ¬5 ∣ n → 2 ∣ n → ArithmeticFunction.sigma 1 n = 3*n →
    7 ≤ n.primeFactors.card → (∃ p ∈ n.primeFactors, 23 ≤ p) → 14872858 ≤ n → False

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → n % 9 = 5 → ¬5 ∣ n → 2 ∣ n → ArithmeticFunction.sigma 1 n = 3*n →
    7 ≤ n.primeFactors.card → (∃ p ∈ n.primeFactors, 23 ≤ p) → 14872858 ≤ n → False

theorem main : H1 → H2 → OMA.R_oeis_a064807_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a064807_R1_H3_R1_H2_R1_H1_R1
