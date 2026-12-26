import Mathlib.Algebra.MvPolynomial.CommRing
import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
import Mathlib.NumberTheory.ModularForms.CongruenceSubgroups
import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

/-!
# Projections of closed geodesics under the modular lambda function

Source: https://mathoverflow.net/questions/478669

Every closed geodesic on the modular surface `ℍ / Γ(2)` is the projection of the hyperbolic axis
`γ_A ⊂ ℍ` of a hyperbolic matrix `A ∈ Γ(2)` (`|tr(A)| > 2`). Under the modular lambda function
`λ : ℍ → ℂ \ {0, 1}`, defined by `λ(τ) = (ϑ₂(τ) / ϑ₃(τ))⁴`, the image `λ(γ_A)` lies in a proper
real algebraic subset of the plane `ℂ ≃ ℝ²` defined over `ℚ`. This file asks whether the other
components of the real algebraic closure over `ℚ` of `λ(γ_A)` (away from the cusps `{0, 1}`) also
correspond to projections of closed geodesics on `ℍ / Γ(2)` under `λ`.
-/

namespace OMA.S_mo_478669

/-- The Jacobi theta constant `ϑ₂(τ) = exp(π i τ / 4) · ϑ(τ / 2, τ) = ∑_{n ∈ ℤ} q^{(n + 1/2)²}`
with `q = exp(π i τ)`. -/
noncomputable def theta2 (τ : UpperHalfPlane) : ℂ :=
  Complex.exp (Real.pi * Complex.I * (τ : ℂ) / 4) *
    jacobiTheta₂ ((τ : ℂ) / 2) (τ : ℂ)

/-- The modular lambda function `λ(τ) = ϑ₂(τ)⁴ / ϑ₃(τ)⁴` on the upper half-plane `ℍ`. -/
noncomputable def modularLambda (τ : UpperHalfPlane) : ℂ :=
  theta2 τ ^ 4 / jacobiTheta (τ : ℂ) ^ 4

/-- A matrix `A ∈ SL(2, ℤ)` is hyperbolic if `|tr(A)| > 2`. -/
def IsHyperbolic (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Prop :=
  2 < |A.1 0 0 + A.1 1 1|

/-- The hyperbolic geodesic axis in `ℍ` fixed by a hyperbolic matrix `A = [[a, b], [c, d]]`,
cut out by `c |τ|² + (d - a) Re(τ) - b = 0`. -/
def geodesicAxis (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Set UpperHalfPlane :=
  {τ : UpperHalfPlane |
    (A.1 1 0 : ℝ) * Complex.normSq (τ : ℂ) +
      ((A.1 1 1 - A.1 0 0 : ℤ) : ℝ) * (τ : ℂ).re - (A.1 0 1 : ℝ) = 0}

/-- The projection `λ(γ_A) ⊂ ℂ` of the closed geodesic determined by `A ∈ Γ(2)`. -/
def geodesicProjection (A : Matrix.SpecialLinearGroup (Fin 2) ℤ) : Set ℂ :=
  modularLambda '' geodesicAxis A

/-- Evaluation of a polynomial `P ∈ ℚ[x, y]` at a point `z = x + i y` of the plane `ℂ ≃ ℝ²`. -/
noncomputable def evalPlaneQ (P : MvPolynomial (Fin 2) ℚ) (z : ℂ) : ℝ :=
  MvPolynomial.eval ![z.re, z.im] (MvPolynomial.map (algebraMap ℚ ℝ) P)

/-- The real algebraic closure (Zariski closure over `ℚ`) of a planar subset `S ⊆ ℂ ≃ ℝ²`,
consisting of all points where every polynomial in `ℚ[x, y]` vanishing on `S` vanishes. -/
def realAlgClosureQ (S : Set ℂ) : Set ℂ :=
  {z : ℂ | ∀ P : MvPolynomial (Fin 2) ℚ, (∀ w ∈ S, evalPlaneQ P w = 0) → evalPlaneQ P z = 0}

/-- For every closed geodesic on `ℍ / Γ(2)` represented by a hyperbolic `A ∈ Γ(2)`, its projection
`λ(γ_A)` is contained in a proper planar real algebraic curve defined over `ℚ`, and the punctured
real algebraic closure of `λ(γ_A)` over `ℚ` in `ℂ \ {0, 1}` (hence every one of its components)
equals a finite union of projections of closed geodesics on `ℍ / Γ(2)` under `λ`. -/
theorem main :
    ∀ A : Matrix.SpecialLinearGroup (Fin 2) ℤ,
      A ∈ CongruenceSubgroup.Gamma 2 →
      IsHyperbolic A →
      (∃ P : MvPolynomial (Fin 2) ℚ, P ≠ 0 ∧ ∀ z ∈ geodesicProjection A, evalPlaneQ P z = 0) ∧
      (∃ F : Finset (Matrix.SpecialLinearGroup (Fin 2) ℤ),
        (∀ B ∈ F, B ∈ CongruenceSubgroup.Gamma 2 ∧ IsHyperbolic B) ∧
        realAlgClosureQ (geodesicProjection A) \ ({0, 1} : Set ℂ) =
          ⋃ B ∈ F, geodesicProjection B) := by
  sorry

end OMA.S_mo_478669
