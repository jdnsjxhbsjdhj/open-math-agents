import Mathlib.Probability.Martingale.Basic
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Basic
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
/-!
# An equivalent martingale measure from a one-sided moment bound

Source: https://mathoverflow.net/questions/499634 by AB_IM.
Criterion and formalization by @siddsg7.

There are two initial-value conventions in play. A stochastic integral
from zero starts at zero. Under the literal displayed definition it is
therefore necessary that X₀ = 0 a.s., in which case all prices in the
post vanish and the zero integrand works under P itself. The first
assertion treats this obstruction under an arbitrary equivalent law.

For the usual convention S = S₀ + β·M, here is a sufficient condition
directly on discounted increments. Substitute X = Aˣ + Mˣ and
R(t) = ∫₀ᵗ (Aʳ + Mʳ) ds into price below. Assume square-integrable
discounted levels and take G to be the closed L² span of all elementary
gains 1_E (Sⱼ(t) − Sⱼ(s)), E observable by s, across all coordinates.
Any larger closed subspace also works. Check for one constant 0 ≤ c < 1

  E[g] g(ω) ≤ c E[g²] almost surely for each g in G.

Only the physical law is used in the test. One may check on finite
linear combinations: along a subsequence of any L² approximation the
values converge a.s., and the means and second moments converge too.
For example, a single jump of size +1 or −1, with trivial information
beforehand and both signs possible, satisfies the test with
c = |2P(+1) − 1|. The condition is sufficient, not asserted necessary.

Project one onto G. Positivity of the residual follows from the test.
The normalized residual gives ONE equivalent probability for which
every coordinate is a true martingale, so β = 1 suffices. This uses
the familiar L² projection approach to variance-optimal measures
(see Delbaen and Schachermayer, Bernoulli 2 (1996), 81–105).
Here the one-sided condition supplies positivity without a continuity
assumption. No diffusion or local representation theorem is used.
-/

namespace OMA.S_mo_499634
noncomputable section
open MeasureTheory Set
open scoped ENNReal NNReal RealInnerProductSpace

variable {Ω : Type} [m : MeasurableSpace Ω] {d : ℕ}

abbrev VectorProcess (Ω : Type) (d : ℕ) := Fin d → ℝ≥0 → Ω → ℝ

def price (X : VectorProcess Ω d) (R : ℝ≥0 → Ω → ℝ) : VectorProcess Ω d :=
  fun j t ω => X j 0 ω * Real.exp (X j t ω - R t ω)

def Covers (P : Measure Ω) (F : Filtration ℝ≥0 m) (S : VectorProcess Ω d)
    (G : Submodule ℝ (Lp ℝ 2 P)) : Prop :=
  ∀ (j : Fin d) (s t : ℝ≥0), s ≤ t → ∀ E : Set Ω, MeasurableSet[F s] E →
    ∃ g ∈ G, ∀ᵐ ω ∂P, g ω = E.indicator (fun x => S j t x - S j s x) ω

def Bound (P : Measure Ω) [IsProbabilityMeasure P] (G : Submodule ℝ (Lp ℝ 2 P)) : Prop :=
  ∃ c : ℝ, 0 ≤ c ∧ c < 1 ∧ ∀ g ∈ G, ∀ᵐ ω ∂P,
    ⟪g, Lp.const 2 P (1:ℝ)⟫ * g ω ≤ c * ‖g‖^2

def Claim : Prop :=
  ∀ {Ω : Type} [m : MeasurableSpace Ω] {d : ℕ} (P : Measure Ω) [IsProbabilityMeasure P]
    (X : VectorProcess Ω d) (R : ℝ≥0 → Ω → ℝ),
  (∀ Q : Measure Ω, P ≪ Q → Q ≪ P →
    ((∀ᵐ ω ∂Q, ∀ j, price X R j 0 ω = 0) ↔ (∀ᵐ ω ∂P, ∀ j, X j 0 ω = 0)) ∧
    ((∀ᵐ ω ∂P, ∀ j, X j 0 ω = 0) → ∀ᵐ ω ∂P, ∀ j t, price X R j t ω = 0)) ∧
  ∀ (F : Filtration ℝ≥0 m) (G : Submodule ℝ (Lp ℝ 2 P)) [CompleteSpace G],
    (∀ j, StronglyAdapted F (price X R j)) → (∀ j t, MemLp (price X R j t) 2 P) →
    Covers P F (price X R) G → Bound P G →
    ∃ Q : Measure Ω, IsProbabilityMeasure Q ∧ Q ≪ P ∧ P ≪ Q ∧
      ∀ j, Martingale (price X R j) F Q

theorem main : Claim := by
  sorry
end
end OMA.S_mo_499634
