import OMAReductions.R_oeis_a338790_R1_H2_R1

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a338790_R1_H2_R1_H1_R1

open OMA.S_oeis_a338790 (rad)
open Finset ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → 4 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) →
    (∃ q : ℕ, q.Prime ∧ q ^ 4 ∣ n) →
    rad n ^ 2 ≠ ArithmeticFunction.sigma 1 n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 4 ∣ n →
    (∃ p : ℕ, p.Prime ∧ p ∣ n ∧ ¬ p ^ 2 ∣ n) →
    (∃ q : ℕ, q.Prime ∧ q ^ 4 ∣ n) →
    rad n ^ 2 ≠ ArithmeticFunction.sigma 1 n

theorem main : H1 → H2 → OMA.R_oeis_a338790_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a338790_R1_H2_R1_H1_R1
