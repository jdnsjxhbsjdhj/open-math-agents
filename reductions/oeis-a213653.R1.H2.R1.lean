import OMAReductions.R_oeis_a213653_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a213653_R1_H2_R1

open ArithmeticFunction
open ArithmeticFunction OMA.T66Decimal
open ArithmeticFunction
open ArithmeticFunction
open ArithmeticFunction

def H1 : Prop :=
  ∀ k c : ℕ, k ≤ 300 → 29 ≤ k → (c = 5 ∨ c = 8) →
    (((c+1) * 10^k - 3) / 3).Prime →
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k ∧
      cardFactors ((c+1) * 10^k - 1 - 10^i - 10^j) = 2

def H2 : Prop :=
  ∀ k c : ℕ, 300 < k → 29 ≤ k → (c = 5 ∨ c = 8) →
    (((c+1) * 10^k - 3) / 3).Prime →
    ∃ i j : ℕ, 1 ≤ i ∧ i ≤ k ∧ 1 ≤ j ∧ j ≤ k ∧
      cardFactors ((c+1) * 10^k - 1 - 10^i - 10^j) = 2

theorem main : H1 → H2 → OMA.R_oeis_a213653_R1.H2 := by
  intro h1 h2 k c
  by_cases hle : k ≤ 300
  · exact h1 k c hle
  · exact h2 k c (by omega)

end OMA.R_oeis_a213653_R1_H2_R1
