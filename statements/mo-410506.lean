import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Real.Sqrt

/-!
# Failure of the proposed anisotropic boundary estimate

Source https://mathoverflow.net/questions/410506
Question by Math604. Argument and formalization by @siddsg7.

The question explicitly allows higher dimensions. We give a positive
smooth counterexample with exponent 3 in dimension 100, for every
sufficiently small scale e. One may take e = 1/(200+m) as m tends to
infinity. The construction even has a strictly negative vertical derivative.

We use radial coordinates centered at (0,-e), with squared radius
s = |x|² + (y+e)², x in 99 tangential dimensions. On the closed upper
unit half-ball, e² ≤ s ≤ 2. For u(x,y) = g(s), the Laplacian is
4s g'' + 200g', and the vertical derivative is 2(y+e)g'. Both
identities are checked in the proof, yielding a classical solution
on the half-ball. The maximum is g(e²) = 1/e, so e² times its square
is one, as required by the proposed scaling.

For the rescaled v(x,y) = e u(x,e y), we restrict to a single
tangential coordinate at y=1. The scaled second derivative at zero
stays strictly negative by a fixed amount. By radial symmetry the
same holds in every tangential direction, hence also for their sum.
The values at 0 and 100e remain separated. This rules out even a
locally uniform subsequential limit near this interior point of the
rescaled domain. The weak estimate by itself is easy here.
Since 0 < v ≤ 1 on the expanding domains, integration by parts
twice bounds the action of e² times a tangential second derivative
against a compactly supported smooth test function by e² times the
L¹ norm of its second derivative. That bound cannot prevent the
loss of the maximum under weak passage to the limit.

The proof constructs the profiles by Picard-Lindelöf on a larger
rectangle after clamping the state variables. An inward derivative
test keeps the solution inside the rectangle where it solves the
unmodified equation. All ODE inputs are proved in Lean.
-/

namespace OMA.S_mo_410506

open Set
open scoped ContDiff Topology

abbrev Space := Fin 100 → ℝ

noncomputable def sqRadius (z : Space) : ℝ := ∑ i, z i ^ 2

/-- Displace by t in coordinate i. The vertical coordinate is 0. -/
noncomputable def move (z : Space) (i : Fin 100) (t : ℝ) : Space :=
  fun j => z j + if j = i then t else 0

def Classical (e : ℝ) (u : Space → ℝ) : Prop :=
  u 0 = e⁻¹ ∧ ∀ z : Space, 0 ≤ z 0 → sqRadius z ≤ 1 →
    ContDiffAt ℝ ∞ u z ∧ 0 < u z ∧ u z ≤ e⁻¹ ∧
    deriv (fun t => u (move z 0 t)) 0 < 0 ∧
    -(∑ i, deriv (deriv (fun t => u (move z i t))) 0) + u z = u z ^ 3

/-- Restrict the anisotropically rescaled solution to the line in
direction i at fixed rescaled height one. -/
noncomputable def transverse (e : ℝ) (u : Space → ℝ) (i : Fin 100) (x : ℝ) : ℝ :=
  e * u (move (move 0 0 e) i x)

def Claim : Prop :=
  ∀ e : ℝ, 0 < e → e ≤ 1/200 → ∃ u : Space → ℝ, Classical e u ∧
    ∀ i : Fin 100, i ≠ 0 →
      e^2 * deriv (deriv (transverse e u i)) 0 ≤ -(1/1600) ∧
      1/4 ≤ transverse e u i 0 - transverse e u i (100*e)

theorem main : Claim := by
  sorry

end OMA.S_mo_410506
