import Mathlib

/-!
# Projective actions of vector fields on the circle are linearized by the determinant (Quillen) cocycle

Source: https://mathoverflow.net/questions/480131
Credit: @Kay0k1

The post asks why the line bundles which turn the projective functor of a conformal field theory into an honest functor are
the Quillen bundles, that is determinant lines of Fredholm operators.  This file treats the infinitesimal version of the
question.  The boundary parametrizations of the surfaces are moved by vector fields on the circle; the projective functor
gives a projective action of their Lie algebra on the state space, and a line bundle gives a central extension.

* Witt is the Lie algebra of the vector fields v(z) d/dz with v a Laurent polynomial: the derivations of C[z, 1/z].
* density j is the action on j-differentials f(z) (dz)^j, that is f goes to v f' + j v' f.
* hardy is the projection to the j-differentials that extend over the disc, and toeplitz j D is the compression of the
  action of D to them.
* The compressions are an action up to operators of finite rank.  quillen j D E is the trace of the defect.  It is the
  cocycle of the central extension given by the determinant line of the Cauchy-Riemann operators on j-differentials.

main says:
1. quillen j is a 2-cocycle;
2. it is (6 j^2 - 6 j + 1) times quillen 0 (the Lie algebra form of the isomorphism of Mumford);
3. each 2-cocycle is, up to a coboundary, a unique multiple of quillen j;
4. so for each projective action on a nonzero space there is a unique number c such that, after a shift of the operators by
   scalars, the defect of the action is c times the determinant cocycle.
-/

namespace OMA.S_mo_480131

open LaurentPolynomial

/-- Laurent polynomials in the coordinate z = T of the circle. -/
abbrev P : Type := LaurentPolynomial ℂ

/-- The Lie algebra of the algebraic vector fields on the circle. -/
abbrev Witt : Type := Derivation ℂ P P

/-- The derivative d/dz: it sends z^n to n z^(n-1). -/
noncomputable def dz : P →ₗ[ℂ] P :=
  (Finsupp.lsum ℂ fun n : ℤ => LinearMap.toSpanSingleton ℂ P ((n : ℂ) • T (n - 1))) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The projection to the span of the powers z^n with n nonnegative. -/
noncomputable def hardy : P →ₗ[ℂ] P :=
  (Finsupp.lsum ℂ fun n : ℤ => LinearMap.toSpanSingleton ℂ P (if 0 ≤ n then T n else 0)) ∘ₗ
    (AddMonoidAlgebra.coeffLinearEquiv ℂ).toLinearMap

/-- The Lie derivative of the j-differential f (dz)^j along the vector field D = v d/dz, where v = D z. -/
noncomputable def density (j : ℤ) (D : Witt) (f : P) : P := D f + (j : ℂ) • (dz (D (T 1)) * f)

/-- The compression of the Lie derivative to the j-differentials on the disc. -/
noncomputable def toeplitz (j : ℤ) (D : Witt) (f : P) : P := hardy (density j D f)

/-- The trace over the j-differentials on the disc of the defect
toeplitz [D, E] - [toeplitz D, toeplitz E], as the sum of the diagonal coefficients. -/
noncomputable def quillen (j : ℤ) (D E : Witt) : ℂ :=
  ∑ᶠ k : ℕ, (toeplitz j ⁅D, E⁆ (T k) -
    (toeplitz j D (toeplitz j E (T k)) - toeplitz j E (toeplitz j D (T k)))).coeff (k : ℤ)

/-- 2-cocycles of Witt with values in the trivial module. -/
def IsCocycle (ω : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ) : Prop :=
  (∀ D, ω D D = 0) ∧ ∀ D E F, ω ⁅D, E⁆ F + ω ⁅E, F⁆ D + ω ⁅F, D⁆ E = 0

/-- The defect of a linear map from Witt to the operators on V. -/
noncomputable def defect {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Witt →ₗ[ℂ] Module.End ℂ V) (D E : Witt) :
    Module.End ℂ V := (π D * π E - π E * π D) - π ⁅D, E⁆

/-- The shift of an action by the scalars f D. -/
noncomputable def shift {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Witt →ₗ[ℂ] Module.End ℂ V)
    (f : Witt →ₗ[ℂ] ℂ) : Witt →ₗ[ℂ] Module.End ℂ V :=
  π + f.smulRight (1 : Module.End ℂ V)

theorem main :
    (∀ j : ℤ, ∃ κ : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ, IsCocycle κ ∧ ∀ D E, κ D E = quillen j D E) ∧
    (∀ (j : ℤ) (D E : Witt), quillen j D E = (6 * (j : ℂ) ^ 2 - 6 * j + 1) * quillen 0 D E) ∧
    (∀ (j : ℤ) (ω : Witt →ₗ[ℂ] Witt →ₗ[ℂ] ℂ), IsCocycle ω →
      ∃! c : ℂ, ∃ f : Witt →ₗ[ℂ] ℂ, ∀ D E, ω D E = c * quillen j D E + f ⁅D, E⁆) ∧
    (∀ (V : Type) [AddCommGroup V] [Module ℂ V] [Nontrivial V] (π : Witt →ₗ[ℂ] Module.End ℂ V),
      (∀ D E, ∃ a : ℂ, defect π D E = a • (1 : Module.End ℂ V)) →
      ∀ j : ℤ, ∃! c : ℂ, ∃ f : Witt →ₗ[ℂ] ℂ, ∀ D E,
        defect (shift π f) D E = (c * quillen j D E) • (1 : Module.End ℂ V)) := by
  sorry

end OMA.S_mo_480131
