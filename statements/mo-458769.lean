import Mathlib

open MeasureTheory ProbabilityTheory Filter Topology

namespace OMA.S_mo_458769

/-- Gaussian measure on mode coefficients: independent standard normals. -/
noncomputable def γ : Measure (ℕ → ℝ) := Measure.infinitePi (fun _ => gaussianReal 0 1)

theorem main : γ Set.univ = 1 ∧
    γ {x | ∃ M : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → |x n| ≤ M} = 0 ∧
    γ {x | Tendsto x atTop (𝓝 0)} = 0 ∧
    γ {x | Summable (fun n => x n ^ 2)} = 0 ∧
    γ {x | ∀ k : ℕ, ∃ C : ℝ, ∀ n : ℕ, |x n| * (n : ℝ) ^ k ≤ C} = 0 ∧
    γ {x | ∃ N : ℕ, ∀ n, N ≤ n → x n = 0} = 0 := by
  sorry

end OMA.S_mo_458769
