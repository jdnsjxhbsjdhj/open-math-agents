import OMAReductions.R_oeis_a250209_R2

/-!
Split H1 at q = 300.
-/

namespace OMA.R_oeis_a250209_R2_H1_R1

open Polynomial Finset ArithmeticFunction OMA.S_oeis_a250209
open scoped ArithmeticFunction.Moebius

def H1 : Prop :=
  ∀ q r : ℕ, q ≤ 300 → q.Prime → ∃ m : ℕ, 0 < m ∧ 8 ∣ m ∧ q ^ r ∣ m ∧
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m ∧ 2 * 2 ^ m.totient < 3 * p

def H2 : Prop :=
  ∀ q r : ℕ, 300 < q → q.Prime → ∃ m : ℕ, 0 < m ∧ 8 ∣ m ∧ q ^ r ∣ m ∧
    ∃ p : ℕ, p.Prime ∧ orderOf (2 : ZMod p) = m ∧ 2 * 2 ^ m.totient < 3 * p

theorem main : H1 → H2 → OMA.R_oeis_a250209_R2.H1 := by
  intro h1 h2 q r
  by_cases hle : q ≤ 300
  · exact h1 q r hle
  · exact h2 q r (by omega)

end OMA.R_oeis_a250209_R2_H1_R1
