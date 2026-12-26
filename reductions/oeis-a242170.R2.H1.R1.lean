import OMAReductions.R_oeis_a242170_R2

/-!
Split H1 interval 2 < n at n = 302.
-/

namespace OMA.R_oeis_a242170_R2_H1_R1

open OMA.S_oeis_a242170 Finset Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 302 → ∃ d : ℕ, d ∣ centralTrinomial n ∧ Squarefree d ∧
    d.Coprime (2*n).factorial ∧ 2^n < d^2

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → ∃ d : ℕ, d ∣ centralTrinomial n ∧ Squarefree d ∧
    d.Coprime (2*n).factorial ∧ 2^n < d^2

theorem main : H1 → H2 → OMA.R_oeis_a242170_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a242170_R2_H1_R1
