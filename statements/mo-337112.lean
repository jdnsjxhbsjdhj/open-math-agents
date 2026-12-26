import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Topology.Order.Monotone
import Mathlib.Topology.MetricSpace.ProperSpace.Real
import Mathlib.Tactic.Linarith
import Mathlib.Topology.Sequences

/-!
# Continuous fields of extremals minimize without transverse differentiability

Source https://mathoverflow.net/questions/337112 by Peter Morfe.
Argument and formalization by @siddsg7. Context: J. Moser, A stability
theorem for minimal foliations on a torus, pp. 251–281 (1988).

Yes in the smooth uniformly elliptic setting of the question. Here is
a clipping proof which does not need even continuity of the gradients
between leaves. Work on any fixed ball. Orient the leaves increasingly
(the orientation is constant by connectedness). A competitor with trace
u_t is first trapped between u_(t-M) and u_(t+M) for some M > 0. Every
bounded competitor admits such bounds by compactness, monotonicity and
the onto property. For H¹ competitors truncate the difference from u_t
and pass to the limit by quadratic growth. Here uniform ellipticity
means positive lower and finite upper bounds on the gradient Hessian.

The formal theorem uses the following analytic inputs. X is the ball
with volume μ, D consists of H¹ classes, U chooses representatives,
E is the integral of F, and admissible encodes trace and the two obstacles.
On each such class a minimum exists by the direct method (coercivity,
weak closure, compact L² convergence and convexity in the gradient).
There is no regularity hypothesis on the minimizer. The other input,
Barriers, is a one-leaf Taylor estimate, obtained as follows.

In signed coordinates z = σu for σ = ±1 use the reflected integrand
F(x,σz,σp). At the smooth leaf v = σu_(t+σr), r > 0, perturb down to
b = v - εβ with β = exp(A x₁). The Euler residual P = F_z - div F_p
vanishes at v. Its linearization on -β divided by β is
A² F_{p₁p₁} + O(A+1) uniformly on the closed ball. Thus for any C
chosen below, first take A large and then ε small so that the residual
p = P(b) exceeds (C+1)(v-b) everywhere. By strict ordering and compactness
b lies above the base leaf and below a slightly earlier leaf on this ray.
This last step needs only continuity, not a transverse derivative.

Clip the signed competitor down to b, i.e. subtract d = (σU(w)-b)₊.
This preserves trace and obstacles. On the clipped region compare with
the tangent plane to F at (b,Db). The error is bounded below by -C d².
Indeed expand in z at fixed Db, use uniform convexity in the gradient
and absorb the mixed term O(d)|Dd| by Young's inequality. Here C can be
fixed before A and ε since b stays in a fixed C¹ neighborhood of v and
competitors lie between fixed bounded obstacles. Integration by parts on
the linear term gives ∫ p d since d has zero trace. This proves the stated
clipping estimate even when the competitor crosses the unperturbed leaf.
In particular Barriers does not assume comparison or minimality.

Lean proves that the clipping density forces strict improvement unless
the minimizer is already below b, then slides using a countable a.e.
limit and identifies the minimizer on both sides. Equality is unique
in every bounded obstacle class. The torus invariance is not needed.
-/

namespace OMA.S_mo_337112
open MeasureTheory Set Filter Topology

def Barriers {X D : Type} [MeasurableSpace X] (μ : Measure X)
    (E : D → ℝ) (good : D → Prop) (z : D → X → ℝ) (v : ℝ → X → ℝ) : Prop :=
  ∀ r : ℝ, 0 < r → ∃ (a C : ℝ) (b p : X → ℝ),
    0 ≤ a ∧ a < r ∧ 0 ≤ C ∧
    (∀ x, b x ≤ v a x ∧ b x < v r x ∧ (C + 1) * (v r x - b x) ≤ p x) ∧
    ∀ w, good w →
      let d := fun x => max (z w x - b x) 0
      let loss := fun x => (p x - C * d x) * d x
      Integrable loss μ ∧ ∃ w', good w' ∧ E w' + (∫ x, loss x ∂μ) ≤ E w

def Claim : Prop :=
  ∀ {X D : Type} [MeasurableSpace X] (μ : Measure X)
    (U : D → X → ℝ) (E : D → ℝ) (leaf : ℝ → D),
    (∀ f g, U f =ᵐ[μ] U g → f = g) →
    (∀ x, Continuous (fun t => U (leaf t) x)) →
    ∀ (t : ℝ) (good : D → Prop),
    (∃ m, good m ∧ ∀ w, good w → E m ≤ E w) →
    (∀ σ : ℝ, σ = 1 ∨ σ = -1 →
      (∀ w, good w → ∃ r : ℝ, 0 ≤ r ∧
        ∀ᵐ x ∂μ, σ * U w x ≤ σ * U (leaf (t + σ * r)) x) ∧
      Barriers μ E good (fun w x => σ * U w x)
        (fun r x => σ * U (leaf (t + σ * r)) x)) →
    ∀ w, good w → E (leaf t) ≤ E w ∧ (E (leaf t) = E w ↔ w = leaf t)

theorem main : Claim := by
  sorry

end OMA.S_mo_337112
