import OMAReductions.R_wp_de_polignac_s_conjecture_R2

/-!
Split H1 interval 0 < d at d = 300.
-/

namespace OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1

open Finset

def H1 : Prop :=
  ∀ d : ℕ, 0 < d → d ≤ 300 → Even d →
    ¬ Summable (fun p : ℕ => if p.Prime ∧ (p + d).Prime then
      ((Nat.log 2 p : ℝ) + 1) / p else 0)

def H2 : Prop :=
  ∀ d : ℕ, 300 < d → Even d →
    ¬ Summable (fun p : ℕ => if p.Prime ∧ (p + d).Prime then
      ((Nat.log 2 p : ℝ) + 1) / p else 0)

theorem main : H1 → H2 → OMA.R_wp_de_polignac_s_conjecture_R2.H1 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 300
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_wp_de_polignac_s_conjecture_R2_H1_R1
