import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.SpecialFunctions.Complex.Analytic
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.FDeriv
import Mathlib.Analysis.Analytic.Inverse
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.RingTheory.Polynomial.Cyclotomic.Basic
import Mathlib.Tactic.FinCases

/-!
# An explicit sextic on surfaces with a cyclic projection
Francesco Polizzi, https://mathoverflow.net/questions/504263
Credit: @asternberg

A sufficient condition on the polarized surface is the following
projective presentation over ℂ. Use L = O(1) and coordinates
w^d = B(x,y,z) in projective three-space, d ≥ 3. Thus L² = d.
Require that the complete |2L| is given by the ambient quadrics.
The branch curve B=0 should be smooth and transverse to the explicit
sextic F below, missing its six specified cusp locations.

The curve is the restriction of the homogeneous sextic F. We work
in projective coordinates, normalizing the first nonzero plane
coordinate to one. The point (0,0,0,1) cannot be on the surface.
A point of the curve is regular precisely when the differential
of F on the tangent plane is nonzero. At the exceptional fibres
the local power map has a holomorphic inverse and we give analytic
plane coordinates with invertible differential in which the equation
is a square plus a cube. The last test treats the whole ten-dimensional
space of quadrics, including all terms involving w.
-/
namespace OMA.S_mo_504263
noncomputable section
open Complex Set Filter Topology
abbrev V := ℂ × ℂ × ℂ
abbrev Plane := ℂ × ℂ
abbrev Point := V × ℂ
def normal (p : V) := p.1=1 ∨ (p.1=0 ∧ p.2.1=1) ∨ (p.1=0 ∧ p.2.1=0 ∧ p.2.2=1)
def patch (i : Fin 3) (r : ℂ) (z : Plane) : V :=
  if i=0 then (z.1,1,r+z.2) else if i=1 then (1,z.1,r+z.2) else (1,r+z.2,z.1)

def sextic (u : ℂ) (p : V) : ℂ :=
  let a := p.1
  let b := p.2.1
  let c := p.2.2
  (a^2+b^2+c^2)^3 + 3*(u-1)*a^2*c^4 + 3*(u^2-1)*a^4*c^2

def derivLine (F : V → ℂ) (x h : V) := deriv (fun t : ℂ => F (x+t • h)) 0

def transverse (B F : V → ℂ) : Prop :=
  ∀ p, normal p → B p = 0 → F p = 0 →
    ∃ h, derivLine B p h = 0 ∧ derivLine F p h ≠ 0

def singular (B F : V → ℂ) (d : ℕ) (x : Point) : Prop :=
  normal x.1 ∧ x.2^d = B x.1 ∧ F x.1 = 0 ∧
  ∀ h : V, ∀ v : ℂ, (d:ℂ)*x.2^(d-1)*v = derivLine B x.1 h → derivLine F x.1 h = 0

def ordinary (F : V → ℂ) (d : ℕ) (x : Point) : Prop :=
  (∃ g : ℂ → ℂ, AnalyticAt ℂ g (x.2^d) ∧
    (∀ᶠ w in 𝓝 x.2, g (w^d) = w) ∧ ∀ᶠ t in 𝓝 (x.2^d), (g t)^d = t) ∧
  ∃ (i : Fin 3) (r : ℂ) (f : Plane → Plane), patch i r 0 = x.1 ∧
    AnalyticAt ℂ f 0 ∧ f 0 = 0 ∧ Function.Bijective (fderiv ℂ f 0) ∧
    ∀ z, F (patch i r z) = (f z).1^2 + (f z).2^3

def quad (q : Fin 10 → ℂ) (p : Point) : ℂ :=
  let x := p.1.1
  let y := p.1.2.1
  let z := p.1.2.2
  let w := p.2
  q 0*x^2 + q 1*y^2 + q 2*z^2 + q 3*x*y + q 4*x*z + q 5*y*z +
    (q 6*x+q 7*y+q 8*z)*w + q 9*w^2

theorem main :
    (∃ u : ℂ, u^3=1 ∧ u≠1) ∧
    ∀ u : ℂ, u^3=1 → u≠1 →
      (∀ (p : V) (c : ℂ), sextic u (c • p) = c^6 * sextic u p) ∧
      ∀ (d : ℕ), 3 ≤ d → ∀ B : V → ℂ,
      (∀ (p : V) (c : ℂ), B (c • p) = c^d * B p) → (∀ p, AnalyticAt ℂ B p) →
      (∀ p, normal p → B p = 0 → ∃ h, derivLine B p h ≠ 0) →
      transverse B (sextic u) →
      ∃ S : Finset Point, S.card = 6*d ∧
        (∀ x, x ∈ S ↔ singular B (sextic u) d x) ∧
        (∀ x ∈ S, ordinary (sextic u) d x) ∧
        ∀ q, (∀ x ∈ S, quad q x = 0) → q = 0 := by
  sorry
end
end OMA.S_mo_504263
