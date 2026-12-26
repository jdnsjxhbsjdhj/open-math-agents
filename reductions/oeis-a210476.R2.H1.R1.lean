import OMAReductions.R_oeis_a210476_R2

/-!
Split H1 interval 2 ≤ n at n = 302.
-/

namespace OMA.R_oeis_a210476_R2_H1_R1

open OMA.S_oeis_a210476

def H1 : Prop :=
  ∀ n : ℕ, 2 ≤ n → n ≤ 302 → ∃ q : ℕ, P3 q ∧
    ((Finset.Ioo (q * n) (nextP3 q * n)).filter P3).card = 1

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∃ q : ℕ, P3 q ∧
    ((Finset.Ioo (q * n) (nextP3 q * n)).filter P3).card = 1

theorem main : H1 → H2 → OMA.R_oeis_a210476_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a210476_R2_H1_R1
