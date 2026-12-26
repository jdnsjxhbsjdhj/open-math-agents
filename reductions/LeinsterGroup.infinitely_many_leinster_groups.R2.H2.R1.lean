import OMAReductions.R_LeinsterGroup_infinitely_many_leinster_groups_R2

/-!
Split H2 at N = 300.
-/

namespace OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2_H2_R1

open scoped Classical commutatorElement
open Finset ArithmeticFunction
open ArithmeticFunction

def H1 : Prop :=
  ∀ N : ℕ, N ≤ 300 → ∃ p m : ℕ,
    5 ≤ p ∧ p.Prime ∧ 1 ≤ m ∧
      N ≤ p * (p ^ 2 - 1) / 2 * m ∧
      (p * (p ^ 2 - 1) / 2 + 1) * ArithmeticFunction.sigma 1 m =
        2 * (p * (p ^ 2 - 1) / 2) * m

def H2 : Prop :=
  ∀ N : ℕ, 300 < N → ∃ p m : ℕ,
    5 ≤ p ∧ p.Prime ∧ 1 ≤ m ∧
      N ≤ p * (p ^ 2 - 1) / 2 * m ∧
      (p * (p ^ 2 - 1) / 2 + 1) * ArithmeticFunction.sigma 1 m =
        2 * (p * (p ^ 2 - 1) / 2) * m

theorem main : H1 → H2 → OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2.H2 := by
  intro h1 h2 N
  by_cases hle : N ≤ 300
  · exact h1 N hle
  · exact h2 N (by omega)

end OMA.R_LeinsterGroup_infinitely_many_leinster_groups_R2_H2_R1
