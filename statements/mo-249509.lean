import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.Deriv.Support
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.LinearCombination

/-!
# Power functions lie in a cone defined by a differential inequality

Source: https://mathoverflow.net/questions/249509
Formalization: AI-generated with Claude Code (model claude-sonnet-5-5), submitted by @Genbox.

The question considers the cone of `C²` functions `f : (0, ∞) → (0, ∞)` satisfying
`f(x) ≥ 0` and `f(x) - x f'(x) - x² f''(x) ≥ 0` for all `x > 0`, and observes that every power
function `f(x) = x^p` with `p ∈ [-1, 1]` is in this cone.

Formalized here: exactly this observation. For every real `p` with `-1 ≤ p ≤ 1`, the function
`x ↦ x^p` is `C²` on `(0, ∞)`, takes positive values there, and satisfies the differential inequality
at every `x > 0` (derivatives are `deriv` / `deriv (deriv ·)`).
The companion results in the proof classify the extreme rays, separate the cone
from power mixtures, and give the integral representation and solvability criterion.
-/

namespace OMA.S_mo_249509

namespace Rays

noncomputable def D (f : ℝ → ℝ) (x : ℝ) :=
  f x - x * deriv f x - x^2 * deriv (deriv f) x

/-- Positive-valued functions as in the question. Values outside the open
half-line are immaterial. -/
def Member (f : ℝ → ℝ) : Prop :=
  ContDiffOn ℝ 2 f (Set.Ioi 0) ∧ ∀ x : ℝ, 0 < x → 0 < f x ∧ 0 ≤ D f x

/-- The midpoint formulation of extremality of a ray. The condition on
the second endpoint follows by exchanging the two functions. -/
def Extreme (f : ℝ → ℝ) : Prop :=
  ∀ g h : ℝ → ℝ, Member g → Member h →
    (∀ x : ℝ, 0 < x → g x + h x = 2 * f x) →
    ∃ c : ℝ, 0 < c ∧ ∀ x : ℝ, 0 < x → g x = c * f x

end Rays

theorem main : ∀ p : ℝ, -1 ≤ p → p ≤ 1 →
    ContDiffOn ℝ 2 (fun x : ℝ => x ^ p) (Set.Ioi 0) ∧
    ∀ x : ℝ, 0 < x →
      0 < x ^ p ∧
      0 ≤ x ^ p - x * deriv (fun y : ℝ => y ^ p) x
            - x ^ 2 * deriv (deriv (fun y : ℝ => y ^ p)) x := by sorry

end OMA.S_mo_249509
