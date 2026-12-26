import Mathlib

/-!
# Linear Ito equations through the S-transform of white noise analysis

Source: https://mathoverflow.net/questions/267643

The question is whether solvability of stochastic Ito differential equations can be proved with
Hida distributions. In white noise analysis `dX = A X dt + B X dW` becomes `X' = A X + B X ⋄ Ẇ`
with the Wick product, and the S-transform turns it into an ordinary differential equation for
every test function `ξ`, namely `u' = A u + ξ(t) B u`. By the Potthoff-Streit theorem a function of
`ξ` is the S-transform of a Hida distribution when it is entire along complex lines and satisfies
`|F(ζ)| ≤ K exp (c |ζ|²)`. The theorem solves the transformed equation for linear systems in any
complex Banach space, checks both conditions, and checks on a Brownian motion that the classical
Ito solution of the scalar equation has the S-transform found in this way. The last part shows that
the S-transform is not multiplicative, so a nonlinear equation is not transformed into an ordinary
differential equation in the same way.
-/

namespace OMA.S_mo_267643

open MeasureTheory ProbabilityTheory
open scoped NNReal

/-- `u` solves the S-transform at `ζ` of `dX = A X dt + B X dW`, `X 0 = x₀`. -/
def IsSSolution {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E]
    (A B : ℝ → E →L[ℂ] E) (ζ : ℝ → ℂ) (x₀ : E) (u : ℝ → E) : Prop :=
  u 0 = x₀ ∧ ∀ t, HasDerivAt u (A t (u t) + ζ t • B t (u t)) t

/-- The step function `∑ c i * 1_{(0, r i]}`. -/
noncomputable def stepFn {n : ℕ} (c : Fin n → ℝ) (r : Fin n → ℝ≥0) (s : ℝ) : ℝ :=
  ∑ i, if s ≤ r i then c i else 0

/-- The S-transform of the random variable `X` at the step function `ξ = stepFn c r`: the
expectation of `X` times the normalised exponential of the Wiener integral of `ξ`, which is
`∑ c i * W (r i)`, with variance `∑ c i * c j * min (r i) (r j)`, the square of the norm of `ξ`. -/
noncomputable def sTransform {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ)
    (X : Ω → ℝ) {n : ℕ} (c : Fin n → ℝ) (r : Fin n → ℝ≥0) : ℝ :=
  ∫ ω, X ω * Real.exp (∑ i, c i * W (r i) ω -
    (∑ i, ∑ j, c i * c j * (min (r i) (r j) : ℝ≥0)) / 2) ∂P

/-- Geometric Brownian motion, the classical solution of `dX = a X dt + b X dW`. -/
noncomputable def gbm {Ω : Type} (W : ℝ≥0 → Ω → ℝ) (x₀ a b : ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  x₀ * Real.exp ((a - b ^ 2 / 2) * t + b * W t ω)

theorem main :
    (∀ (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
      (A B : ℝ → E →L[ℂ] E), Continuous A → Continuous B → ∀ x₀ : E,
      -- unique global solution of the transformed equation
      (∀ ζ : ℝ → ℂ, Continuous ζ → ∃! u, IsSSolution A B ζ x₀ u) ∧
      -- first condition: entire along every complex line of test functions
      (∀ ζ η : ℝ → ℂ, Continuous ζ → Continuous η → ∀ U : ℂ → ℝ → E,
        (∀ z, IsSSolution A B (fun s => ζ s + z * η s) x₀ (U z)) →
          ∀ t, Differentiable ℂ fun z => U z t) ∧
      -- second condition: growth of order two, controlled by the norm of `L²(0,t)`
      (∀ ζ : ℝ → ℂ, Continuous ζ → ∀ u, IsSSolution A B ζ x₀ u → ∀ t, 0 ≤ t → ∀ a b : ℝ,
        (∀ s ∈ Set.Icc 0 t, ‖A s‖ ≤ a ∧ ‖B s‖ ≤ b) →
          ‖u t‖ ≤ ‖x₀‖ * Real.exp ((a + b ^ 2 / 2) * t) *
            Real.exp ((∫ s in (0 : ℝ)..t, ‖ζ s‖ ^ 2) / 2))) ∧
    -- the scalar equation with constant coefficients
    (∀ (a b x₀ : ℂ) (ζ : ℝ → ℂ), Continuous ζ → ∀ u : ℝ → ℂ,
      IsSSolution (fun _ => a • ContinuousLinearMap.id ℂ ℂ) (fun _ => b • ContinuousLinearMap.id ℂ ℂ)
        ζ x₀ u → ∀ t, u t = x₀ * Complex.exp (∫ s in (0 : ℝ)..t, (a + b * ζ s))) ∧
    (∀ (Ω : Type) [MeasurableSpace Ω] (P : Measure Ω) (W : ℝ≥0 → Ω → ℝ),
      IsPreBrownianReal W P → ∀ (x₀ a b : ℝ) (n : ℕ) (c : Fin n → ℝ) (r : Fin n → ℝ≥0),
      -- the classical solution has the S-transform given by the same formula
      (∀ t : ℝ≥0, sTransform P W (gbm W x₀ a b t) c r =
        x₀ * Real.exp (∫ s in (0 : ℝ)..t, (a + b * stepFn c r s))) ∧
      -- so its S-transform solves the transformed equation
      (∀ t : ℝ≥0, sTransform P W (gbm W x₀ a b t) c r =
        x₀ + ∫ s in (0 : ℝ)..t,
          (a + b * stepFn c r s) * sTransform P W (gbm W x₀ a b s.toNNReal) c r) ∧
      -- the S-transform is not multiplicative
      (∀ t : ℝ≥0, sTransform P W (fun ω => gbm W x₀ a b t ω ^ 2) c r =
        Real.exp (b ^ 2 * t) * sTransform P W (gbm W x₀ a b t) c r ^ 2)) := by
  sorry

end OMA.S_mo_267643
