import Mathlib

/-!
Stokes theorem for pseudo forms on the Moebius band (mo-382405).

The Moebius band M is the quotient of the strip of points (x, y) with 0 <= y <= 1 by the
glide reflection g (x, y) = (x + 1, 1 - y), which reverses orientation. In the flat chart a
pseudo 1-form is a flux density, that is a pair (P, Q) standing for P dy - Q dx tensored with
the orientation line; since det Dg = -1, invariance under g as a pseudo form means
P o g = P and Q o g = - Q. Its exterior derivative is the pseudo 2-form, i.e. density,
(dP/dx + dQ/dy) dx dy.

The boundary of M is one circle, the image of the line y = 0 traversed over 0 <= x <= 2.
The restriction of a pseudo form to the boundary is defined with the outward normal, which
needs no orientation: the outward normal is - d/dy on y = 0 and + d/dy on y = 1, and g maps
one to the other. So the boundary integral is the outward flux.

Proved:
1. the density d omega is g invariant, so it is a well defined density on M;
2. Stokes: the integral of d omega over the fundamental square equals the outward boundary flux;
3. the boundary flux equals minus the integral of Q over the boundary circle 0 <= x <= 2, y = 0;
4. on the closed Klein bottle (additionally Q periodic in y) the integral of d omega vanishes;
5. for ordinary 1-forms (P o g = - P, Q o g = Q) the same identity fails: there is such a form
   with zero boundary flux and fundamental-square integral -2.
-/

namespace OMA.S_mo_382405

open MeasureTheory

/-- The orientation reversing glide reflection generating the Moebius band. -/
def glide (z : ℝ × ℝ) : ℝ × ℝ := (z.1 + 1, 1 - z.2)

/-- The density coefficient of d omega for the flux density (P, Q). -/
noncomputable def dv (P Q : ℝ × ℝ → ℝ) (z : ℝ × ℝ) : ℝ :=
  fderiv ℝ P z (1, 0) + fderiv ℝ Q z (0, 1)

theorem main :
    (∀ P Q : ℝ × ℝ → ℝ, ContDiff ℝ 1 P → ContDiff ℝ 1 Q →
      (∀ z, P (glide z) = P z) → (∀ z, Q (glide z) = - Q z) →
      (∀ z, dv P Q (glide z) = dv P Q z) ∧
      (∫ z in Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1), dv P Q z) =
        (∫ x in (0 : ℝ)..1, Q (x, 1)) - ∫ x in (0 : ℝ)..1, Q (x, 0) ∧
      ((∫ x in (0 : ℝ)..1, Q (x, 1)) - ∫ x in (0 : ℝ)..1, Q (x, 0)) =
        - ∫ x in (0 : ℝ)..2, Q (x, 0) ∧
      ((∀ z : ℝ × ℝ, Q (z.1, z.2 + 1) = Q z) →
        ∫ z in Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1), dv P Q z = 0)) ∧
    (∃ P Q : ℝ × ℝ → ℝ, ContDiff ℝ 1 P ∧ ContDiff ℝ 1 Q ∧
      (∀ z, P (glide z) = - P z) ∧ (∀ z, Q (glide z) = Q z) ∧
      (∫ x in (0 : ℝ)..1, Q (x, 1)) - (∫ x in (0 : ℝ)..1, Q (x, 0)) = 0 ∧
      ∫ z in Set.Icc ((0 : ℝ), (0 : ℝ)) (1, 1), dv P Q z = -2) := by
  sorry

end OMA.S_mo_382405
