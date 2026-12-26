import OMAReductions.R_oeis_a189827_R1

/-!
Split H1 at e = 300.
-/

namespace OMA.R_oeis_a189827_R1_H1_R1

open Polynomial

def H1 : Prop :=
  ∀ e B : ℕ, e ≤ 300 → ∃ p : ℕ, B < p ∧ p.Prime ∧ (3 ^ e * p - 2).Prime

def H2 : Prop :=
  ∀ e B : ℕ, 300 < e → ∃ p : ℕ, B < p ∧ p.Prime ∧ (3 ^ e * p - 2).Prime

theorem main : H1 → H2 → OMA.R_oeis_a189827_R1.H1 := by
  intro h1 h2 e B
  by_cases hle : e ≤ 300
  · exact h1 e B hle
  · exact h2 e B (by omega)

end OMA.R_oeis_a189827_R1_H1_R1
