import OMAReductions.R_oeis_a078611_R3_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_oeis_a078611_R3_H2_R1_H1_R1

open Finset ArithmeticFunction Real
open scoped BigOperators

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Even n → 6 ≤ n → n ≤ 4 * 10^18 →
    ∃ q : ℕ, q.Prime ∧ q ≤ 9781 ∧ (n-q).Prime

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → 6 ≤ n → n ≤ 4 * 10^18 →
    ∃ q : ℕ, q.Prime ∧ q ≤ 9781 ∧ (n-q).Prime

theorem main : H1 → H2 → OMA.R_oeis_a078611_R3_H2_R1.H1 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a078611_R3_H2_R1_H1_R1
