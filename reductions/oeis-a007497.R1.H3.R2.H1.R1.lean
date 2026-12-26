import OMAReductions.R_oeis_a007497_R1_H3_R2

/-!
Split H1 interval 257 ≤ n at n = 557.
-/

namespace OMA.R_oeis_a007497_R1_H3_R2_H1_R1

open OMA.S_oeis_a007497 ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 257 ≤ n → n ≤ 557 → ∀ x y : ℤ, (a n : ℤ) ≠ 9*(x^2 + 3*y^2)

def H2 : Prop :=
  ∀ n : ℕ, 557 < n → ∀ x y : ℤ, (a n : ℤ) ≠ 9*(x^2 + 3*y^2)

theorem main : H1 → H2 → OMA.R_oeis_a007497_R1_H3_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 557
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a007497_R1_H3_R2_H1_R1
