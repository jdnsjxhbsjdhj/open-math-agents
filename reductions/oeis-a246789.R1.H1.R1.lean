import OMAReductions.R_oeis_a246789_R1

/-!
Split H1 interval 30 ≤ k at k = 330.
-/

namespace OMA.R_oeis_a246789_R1_H1_R1

open OMA.S_oeis_a246789

def H1 : Prop :=
  ∀ k : ℕ, 30 ≤ k → k ≤ 330 → (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1) ≤ (prime k : ℝ) ∧
    (prime k : ℝ) ≤
      (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1 / 2)

def H2 : Prop :=
  ∀ k : ℕ, 330 < k → (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1) ≤ (prime k : ℝ) ∧
    (prime k : ℝ) ≤
      (k : ℝ) * (Real.log (k : ℝ) + Real.log (Real.log (k : ℝ)) - 1 / 2)

theorem main : H1 → H2 → OMA.R_oeis_a246789_R1.H1 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 330
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_oeis_a246789_R1_H1_R1
