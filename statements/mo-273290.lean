import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-!
# Which singular parts can occur in a volume splitting?

Source https://mathoverflow.net/questions/273290
Question by Tobias Diez. Argument and formalization by @siddsg7.

Subtract the central area, as is necessary for the zero set question,
and work modulo reparametrization in normal graphs. On all immersions
the tangential directions alone give an infinite-dimensional nullspace.
We answer the question about possible germs by realizing every smooth
function with zero two-jet. In particular every closed germ containing
the origin occurs as zero set. Smooth functions on the normal space
suffice to represent germs by smooth cutoff.

Use the flat unit two-torus times the open set 1 + G(z) > 0 in the
finite-dimensional Euclidean normal space E, with metric
(1 + G(z))² dx² + dy² + |dz|². The slice at z = 0 has unit area.
The square root below is the Gram determinant to the power one half
for the graph z + t v(x,y), with u = v, a = ∂x v, b = ∂y v.
Use the closed unit square Q as a fundamental region. The variation
formulas even hold without imposing periodicity on the test fields.

Variations are written as integrals of the differentiated density,
valid by smoothness on the compact parameter domain near t = 0.
The quadratic form is nonnegative with precisely constant fields in
its kernel on the torus. Along each constant slice, the first variation
annihilates the entire mean-zero complement. Hence in the splitting of
the question the complementary equation is already solved by the zero
correction. Its reduced value is exactly the parallel-slice area minus
one. This computes the singular part in those kernel coordinates.
-/

namespace OMA.S_mo_273290

open MeasureTheory Set
open scoped ContDiff RealInnerProductSpace

def Q : Set (ℝ × ℝ) := Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) 1

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def FlatJet (G : E → ℝ) : Prop :=
  ContDiff ℝ ∞ G ∧ G 0 = 0 ∧ fderiv ℝ G 0 = 0 ∧
  ∀ u : E, HasDerivAt (deriv (fun t : ℝ => G (t • u))) 0 0

noncomputable def density (G : E → ℝ) (z u a b : E) (t : ℝ) : ℝ :=
  Real.sqrt ((1 + G (z + t • u)) ^ 2 * (1 + t ^ 2 * ‖b‖ ^ 2) +
    t ^ 2 * ‖a‖ ^ 2 + t ^ 4 * (‖a‖ ^ 2 * ‖b‖ ^ 2 - inner ℝ a b ^ 2))

noncomputable def dx (v : ℝ × ℝ → E) (p : ℝ × ℝ) := fderiv ℝ v p (1, 0)
noncomputable def dy (v : ℝ × ℝ → E) (p : ℝ × ℝ) := fderiv ℝ v p (0, 1)

noncomputable def first (G : E → ℝ) (z : E) (v : ℝ × ℝ → E) : ℝ :=
  ∫ p in Q, deriv (density G z (v p) (dx v p) (dy v p)) 0

noncomputable def second (G : E → ℝ) (v : ℝ × ℝ → E) : ℝ :=
  ∫ p in Q, deriv (deriv (density G 0 (v p) (dx v p) (dy v p))) 0

noncomputable def reduced (G : E → ℝ) (z : E) : ℝ :=
  (∫ _p in Q, density G z 0 0 0 0) - 1

def Realized (G : E → ℝ) : Prop :=
  FlatJet G ∧ IsOpen {z | 0 < 1 + G z} ∧ 0 ∈ {z | 0 < 1 + G z} ∧
  (∀ z, 0 < 1 + G z → reduced G z = G z) ∧
  (∀ v : ℝ × ℝ → E, ContDiff ℝ ∞ v →
    first G 0 v = 0 ∧
    (∀ z, 0 < 1 + G z → (∫ p in Q, v p) = 0 → first G z v = 0) ∧
    second G v = (∫ p in Q, ‖dx v p‖ ^ 2 + ‖dy v p‖ ^ 2) ∧
    0 ≤ second G v ∧
    (second G v = 0 → ∀ p ∈ Q, ∀ q ∈ Q, v p = v q)) ∧
  (∀ z : E, second G (fun _ => z) = 0)

def Claim : Prop :=
  ∀ (F : Type) [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F],
    (∀ G : F → ℝ, FlatJet G → Realized G) ∧
    (∀ Z : Set F, IsClosed Z → 0 ∈ Z →
      ∃ G : F → ℝ, Realized G ∧ (∀ z, 0 < 1 + G z) ∧ {z | reduced G z = 0} = Z)

theorem main : Claim := by
  sorry

end OMA.S_mo_273290
