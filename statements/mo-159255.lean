import Mathlib

/-!
# Blowing up an isolated singularity whose tangent cone is the cone over a smooth projective hypersurface

Source: https://mathoverflow.net/questions/159255
Credit: @Kay0k1

Question 2 of the post: let V' have an isolated singularity whose tangent cone is the affine cone over a smooth projective
hypersurface Q.  Is there a resolution whose exceptional divisor is Q, with very ample conormal bundle?  main proves that the
blow-up of the singular point has these properties, for a hypersurface singularity F = 0 at the origin of affine n-space.

* The lowest homogeneous component of F has degree d.  It defines the tangent cone, and Q in the projective space.
* chart i is the i-th affine chart of the blow-up of affine space at the origin: x_i ↦ x_i, x_j ↦ x_i x_j for j ≠ i.  In this
  chart the exceptional divisor is x_i = 0, with the affine coordinates x_j, j ≠ i, of the projective space.
* The total transform of F is x_i ^ d G, and G is the equation of the blow-up of V'.
* dehom i Q is the restriction of the form Q to the i-th affine chart of the projective space, x_i = 1.
-/

namespace OMA.S_mo_159255

open MvPolynomial

variable {K : Type} [Field K] {n : ℕ}

/-- The i-th chart of the blow-up of the origin. -/
noncomputable def chart (i : Fin n) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun j => if j = i then X i else X i * X j

/-- Setting the i-th coordinate equal to 1. -/
noncomputable def dehom (i : Fin n) : MvPolynomial (Fin n) K →ₐ[K] MvPolynomial (Fin n) K :=
  aeval fun j => if j = i then 1 else X j

/-- The cone Q = 0 is nonsingular away from the origin, that is the projective hypersurface Q = 0 is nonsingular. -/
def SmoothCone (Q : MvPolynomial (Fin n) K) : Prop :=
  ∀ x : Fin n → K, x ≠ 0 → eval x Q = 0 → ∃ j, eval x (pderiv j Q) ≠ 0

theorem main :
    -- forms: the pullback of a form of degree m is its m-th multiple of the exceptional divisor times its restriction.  For m = 1:
    -- the linear forms on the projective space are the sections L / x_i of the conormal bundle of the exceptional divisor
    (∀ (K : Type) [Field K] (n m : ℕ) (Q : MvPolynomial (Fin n) K), Q.IsHomogeneous m →
      ∀ i, chart i Q = X i ^ m * dehom i Q) ∧
    ∀ (K : Type) [Field K] (n d : ℕ) (F : MvPolynomial (Fin n) K), (∀ k < d, homogeneousComponent k F = 0) →
      ∀ i : Fin n, ∃ G : MvPolynomial (Fin n) K,
        -- G is the equation of the blow-up in the chart i
        chart i F = X i ^ d * G ∧
        -- outside the exceptional divisor the blow-up is isomorphic to V' outside the origin
        (∀ x : Fin n → K, x i ≠ 0 → (eval x F = 0 ↔ eval (fun j => if j = i then x i else x j / x i) G = 0)) ∧
        -- the exceptional divisor of the blow-up is the projective hypersurface Q
        (∀ y : Fin n → K, y i = 0 → eval y G = eval y (dehom i (homogeneousComponent d F))) ∧
        -- if Q is nonsingular, then at each point of the exceptional divisor some derivative of G along the divisor is not 0:
        -- the blow-up and its exceptional divisor are nonsingular, and the blow-up meets x_i = 0 transversally
        (SmoothCone (homogeneousComponent d F) →
          ∀ y : Fin n → K, y i = 0 → eval y G = 0 → ∃ j, j ≠ i ∧ eval y (pderiv j G) ≠ 0) := by
  sorry

end OMA.S_mo_159255
