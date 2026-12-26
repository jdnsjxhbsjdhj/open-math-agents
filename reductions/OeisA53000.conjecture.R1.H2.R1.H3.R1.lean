import OMAReductions.R_OeisA53000_conjecture_R1_H2_R1

/-!
Split H3 interval 11489125293 ≤ n at n = 11489126293.
-/

namespace OMA.R_OeisA53000_conjecture_R1_H2_R1_H3_R1

open Finset

def H1 : Prop :=
  ∀ n : ℕ, 11489125293 ≤ n → n ≤ 11489126293 → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 11489126293 < n → ∃ p : ℕ, p.Prime ∧ n ^ 2 < p ∧ p < (n + 1) ^ 2

theorem main : H1 → H2 → OMA.R_OeisA53000_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 11489126293
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA53000_conjecture_R1_H2_R1_H3_R1
