import OMAReductions.R_OeisA238568_conjecture_3_R1_H2_R1

/-!
Split H1 interval 3275 ≤ x at x = 4275.
-/

namespace OMA.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1

open Finset Real

def H1 : Prop :=
  ∀ x : ℕ, 3275 ≤ x → x ≤ 4275 → ∃ q : ℕ, q.Prime ∧ x<q ∧
    (q:ℝ)≤(x:ℝ)*(1+1/(2*Real.log (x:ℝ)^2))

def H2 : Prop :=
  ∀ x : ℕ, 4275 < x → ∃ q : ℕ, q.Prime ∧ x<q ∧
    (q:ℝ)≤(x:ℝ)*(1+1/(2*Real.log (x:ℝ)^2))

theorem main : H1 → H2 → OMA.R_OeisA238568_conjecture_3_R1_H2_R1.H1 := by
  intro h1 h2 x hlo
  by_cases hle : x ≤ 4275
  · exact h1 x hlo hle
  · exact h2 x (by omega)

end OMA.R_OeisA238568_conjecture_3_R1_H2_R1_H1_R1
