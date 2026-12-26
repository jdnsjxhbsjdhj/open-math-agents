import Mathlib.NumberTheory.LSeries.Nonvanishing
import Mathlib.NumberTheory.AbelSummation
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# A sharp finite cutoff for the reciprocal of zeta on Re s = 1

Source: H. A. Helfgott, https://mathoverflow.net/questions/433150
Abel estimate and proof by @siddsg7.

We take the cutoff function to be the indicator of [0,1]. The Dirichlet
polynomial includes n^(-it) as in the question's Mellin formula. This
factor is missing in the displayed sum in the post. Without it that
Mellin formula would correspond to s=1 for every t.

The only supplied input is the classical Mertens bound in a weaker form.
Lee and Leong, https://arxiv.org/abs/2208.06141, give the stronger
O(u log u exp(-c (log u)^(3/5)/(log log u)^(1/5))) bound. Since 4/7 < 3/5,
the extra exponential saving absorbs (log u)^3. Enlarging C on an initial
compact interval gives the input MertensBound. This classical estimate
is an explicit hypothesis, not reproved here. The n=0 term in the sums
vanishes since μ(0)=0.

The exponent 7/4 is strictly below 2. This answers the request for a
direct shorter approximation, without claiming optimality. No estimate
for 1/ζ in a zero-free strip is assumed. First apply finite Abel summation
to the right of the line, then pass to the line by continuity.
-/
namespace OMA.S_mo_433150
noncomputable section
open scoped ArithmeticFunction.Moebius

def mob (n : ℕ) : ℂ := μ n

def mertensSum (u : ℝ) : ℂ := ∑ n ∈ Finset.Icc 0 ⌊u⌋₊, mob n

def MertensBound (C : ℝ) : Prop :=
  ∀ u : ℝ, Real.exp 1 ≤ u →
    ‖mertensSum u‖ ≤ C * u / (Real.log u)^2 / Real.exp ((Real.log u) ^ ((7:ℝ)/4)⁻¹)

def cutoff (t : ℝ) : ℝ := Real.exp ((4 * Real.log t) ^ ((7:ℝ)/4))

def weight (s : ℂ) (u : ℝ) : ℂ := (u : ℂ) ^ (-s)

def poly (s : ℂ) (u : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 0 ⌊u⌋₊, weight s n * mob n

def Claim : Prop :=
  ∀ C : ℝ, 0 < C → MertensBound C →
  ∀ t : ℝ, Real.exp 1 ≤ t →
    let s := 1 + (t : ℂ) * Complex.I
    ‖(riemannZeta s)⁻¹ - poly s (cutoff t)‖ ≤ 4 * C / t^3

theorem main : Claim := by
  sorry
end
end OMA.S_mo_433150
