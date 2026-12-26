import OMAReductions.R_oeis_a342839_R2

/-!
Split H1 interval 12000000 ≤ n at n = 12001000.
-/

namespace OMA.R_oeis_a342839_R2_H1_R1

open scoped Nat.Prime
open MeasureTheory
open Real

def H1 : Prop :=
  ∀ n : ℕ, 12000000 ≤ n → n ≤ 12001000 → |(π n : ℝ) - ∫ t in (2:ℝ)..(n:ℝ), 1 / Real.log t| ≤
      (n:ℝ) / (100 * Real.log (2 * (n:ℝ)) ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 12001000 < n → |(π n : ℝ) - ∫ t in (2:ℝ)..(n:ℝ), 1 / Real.log t| ≤
      (n:ℝ) / (100 * Real.log (2 * (n:ℝ)) ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a342839_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 12001000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a342839_R2_H1_R1
