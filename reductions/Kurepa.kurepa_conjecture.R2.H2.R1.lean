import OMAReductions.R_Kurepa_kurepa_conjecture_R2

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Kurepa_kurepa_conjecture_R2_H2_R1

open BigOperators Finset Kurepa

def H1 : Prop :=
  ∀ p q : ℕ, p ≤ 300 → 2 < p → p.Prime →
    ¬ ((p : ℝ) * q - 1 / p < ((p - 1).factorial : ℝ) * Real.exp (-1) ∧
      ((p - 1).factorial : ℝ) * Real.exp (-1) < (p : ℝ) * q - 1 / ((p : ℝ) + 1))

def H2 : Prop :=
  ∀ p q : ℕ, 300 < p → 2 < p → p.Prime →
    ¬ ((p : ℝ) * q - 1 / p < ((p - 1).factorial : ℝ) * Real.exp (-1) ∧
      ((p - 1).factorial : ℝ) * Real.exp (-1) < (p : ℝ) * q - 1 / ((p : ℝ) + 1))

theorem main : H1 → H2 → OMA.R_Kurepa_kurepa_conjecture_R2.H2 := by
  intro h1 h2 p q
  by_cases hle : p ≤ 300
  · exact h1 p q hle
  · exact h2 p q (by omega)

end OMA.R_Kurepa_kurepa_conjecture_R2_H2_R1
