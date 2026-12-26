import OMAStatements.S_wp_rational_dense_problem

/-!
# Complete Rational-Coordinate Algebraization of the Unit-Square Distance Problem (wp-rational-dense-problem)

Any real point `(x, y)` at rational distance from `(0, 0)`, `(1, 0)`, `(0, 1)`, `(1, 1)` satisfies
`2x = 1 + d₀₀^2 - d₁₀^2` and `2y = 1 + d₀₀^2 - d₀₁^2`, hence `x, y ∈ ℚ`, and conversely every
nonnegative rational distance tuple `(xr, yr, d₀₀, d₁₀, d₀₁, d₁₁)` over `ℚ` yields a real witness,
eliminating `ℝ` and `Real.sqrt` completely.
-/

namespace OMA.R_wp_rational_dense_problem_R1

open OMA.S_wp_rational_dense_problem

/-- Equivalence between real square-root witnesses and rational quadratic equations over `ℚ`. -/
def H1 : Prop :=
  (∀ xr yr d₀₀ d₁₀ d₀₁ d₁₁ : ℚ,
    0 ≤ d₀₀ → 0 ≤ d₁₀ → 0 ≤ d₀₁ → 0 ≤ d₁₁ →
    xr ^ 2 + yr ^ 2 = d₀₀ ^ 2 →
    (xr - 1) ^ 2 + yr ^ 2 = d₁₀ ^ 2 →
    xr ^ 2 + (yr - 1) ^ 2 = d₀₁ ^ 2 →
    (xr - 1) ^ 2 + (yr - 1) ^ 2 = d₁₁ ^ 2 →
    HasRationalDistance (xr : ℝ) (yr : ℝ) 0 0 ∧
      HasRationalDistance (xr : ℝ) (yr : ℝ) 1 0 ∧
      HasRationalDistance (xr : ℝ) (yr : ℝ) 0 1 ∧
      HasRationalDistance (xr : ℝ) (yr : ℝ) 1 1) ∧
  ∀ x y : ℝ,
    HasRationalDistance x y 0 0 → HasRationalDistance x y 1 0 → HasRationalDistance x y 0 1 →
    ∃ xr yr : ℚ, x = (xr : ℝ) ∧ y = (yr : ℝ)

/-- Purely rational Diophantine formulation of the unit-square rational-distance problem over `ℚ`. -/
def H2 : Prop :=
  ∃ xr yr d₀₀ d₁₀ d₀₁ d₁₁ : ℚ,
    0 ≤ d₀₀ ∧ 0 ≤ d₁₀ ∧ 0 ≤ d₀₁ ∧ 0 ≤ d₁₁ ∧
    xr ^ 2 + yr ^ 2 = d₀₀ ^ 2 ∧
    (xr - 1) ^ 2 + yr ^ 2 = d₁₀ ^ 2 ∧
    xr ^ 2 + (yr - 1) ^ 2 = d₀₁ ^ 2 ∧
    (xr - 1) ^ 2 + (yr - 1) ^ 2 = d₁₁ ^ 2

theorem main : H1 → H2 → type_of% @OMA.S_wp_rational_dense_problem.main := by
  rintro ⟨hback, _⟩ ⟨xr, yr, d₀₀, d₁₀, d₀₁, d₁₁, h0, h1, h2, h3, e0, e1, e2, e3⟩
  exact ⟨(xr : ℝ), (yr : ℝ), hback xr yr d₀₀ d₁₀ d₀₁ d₁₁ h0 h1 h2 h3 e0 e1 e2 e3⟩

end OMA.R_wp_rational_dense_problem_R1
