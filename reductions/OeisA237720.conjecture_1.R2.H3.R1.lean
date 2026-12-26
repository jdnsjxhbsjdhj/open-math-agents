import OMAReductions.R_OeisA237720_conjecture_1_R2

/-!
Split H3 at x = 300.
-/

namespace OMA.R_OeisA237720_conjecture_1_R2_H3_R1

open Nat Finset

def H1 : Prop :=
  ∀ x : ℕ, x ≤ 300 → 10 ^ 16 ≤ x → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x - p) ^ 5 ≤ x ^ 3

def H2 : Prop :=
  ∀ x : ℕ, 300 < x → 10 ^ 16 ≤ x → ∃ p : ℕ, p.Prime ∧ p ≤ x ∧ (x - p) ^ 5 ≤ x ^ 3

theorem main : H1 → H2 → OMA.R_OeisA237720_conjecture_1_R2.H3 := by
  intro h1 h2 x
  by_cases hle : x ≤ 300
  · exact h1 x hle
  · exact h2 x (by omega)

end OMA.R_OeisA237720_conjecture_1_R2_H3_R1
