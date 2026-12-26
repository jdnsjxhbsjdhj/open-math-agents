import OMAReductions.R_mse_1264972_R2

/-!
Split tail 0 < m at m = 300.
-/

namespace OMA.R_mse_1264972_R2_H2_R1

open scoped Nat Polynomial
open Polynomial Finset Filter Topology MeasureTheory intervalIntegral

def H1 : Prop :=
  ∀ m : ℕ, 0 < m → m ≤ 300 → ¬ IsSquare m →
    Irrational (∫ t in (0 : ℝ)..1,
      (t ^ ((m.sqrt : ℝ) + 2 - Real.sqrt m) - t ^ ((m.sqrt : ℝ) + 2 + Real.sqrt m)) /
        (2 * Real.sqrt m * (1 - t)))

def H2 : Prop :=
  ∀ m : ℕ, 300 < m → ¬ IsSquare m →
    Irrational (∫ t in (0 : ℝ)..1,
      (t ^ ((m.sqrt : ℝ) + 2 - Real.sqrt m) - t ^ ((m.sqrt : ℝ) + 2 + Real.sqrt m)) /
        (2 * Real.sqrt m * (1 - t)))

theorem main : H1 → H2 → OMA.R_mse_1264972_R2.H2 := by
  intro h1 h2 m hlo
  by_cases hle : m ≤ 300
  · exact h1 m hlo hle
  · exact h2 m (by omega)

end OMA.R_mse_1264972_R2_H2_R1
