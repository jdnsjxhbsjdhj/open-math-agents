import OMAReductions.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1

/-!
Split H2 at x = 300.
-/

namespace OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1_H2_R1

open Finset

def H1 : Prop :=
  ∀ x r : ℕ, x ≤ 300 → 4000 ≤ x → (r = 1 ∨ r = 5) →
    (((range (x+1)).filter (fun n => n%6 = r ∧ n.Prime)).card : ℝ) <
      (x : ℝ) / (2 * Real.log x) * (1 + 5 / (2 * Real.log x))

def H2 : Prop :=
  ∀ x r : ℕ, 300 < x → 4000 ≤ x → (r = 1 ∨ r = 5) →
    (((range (x+1)).filter (fun n => n%6 = r ∧ n.Prime)).card : ℝ) <
      (x : ℝ) / (2 * Real.log x) * (1 + 5 / (2 * Real.log x))

theorem main : H1 → H2 → OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1.H2 := by
  intro h1 h2 x r
  by_cases hle : x ≤ 300
  · exact h1 x r hle
  · exact h2 x r (by omega)

end OMA.R_OeisA234642_conjecture_R2_H1_R1_H2_R1_H1_R1_H2_R1
