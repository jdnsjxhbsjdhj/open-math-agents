import Mathlib

/- Smoothability of hypersurface singularities, for the question when an isolated surface singularity can be smoothed.
The family attached to a polynomial f in n variables over the complex numbers is the ring map from the polynomial ring
in one variable t to the coordinate ring of affine space sending t to f. Its fibre over a point t is the hypersurface
f = t, whose coordinate ring is the quotient by f minus t.
For every nonconstant f the family is flat, all but finitely many fibres are smooth over the complex numbers in the
sense of smooth algebras, and hence every fibre close to the special fibre f = 0 and different from it is smooth.
For n = 3 this smooths every hypersurface surface singularity, isolated or not, in particular all log canonical ones
that are hypersurfaces, for example xyz + x^p + y^q + z^r. Singularities which are not hypersurfaces, such as cones over
elliptic curves of large degree, are not treated. -/
namespace OMA.S_mo_270871

open MvPolynomial

/-- Coordinate ring of the fibre of the family over the point t. -/
abbrev Fibre {n : ℕ} (f : MvPolynomial (Fin n) ℂ) (t : ℂ) : Type :=
  MvPolynomial (Fin n) ℂ ⧸ Ideal.span {f - C t}

theorem main :
    ∀ (n : ℕ) (f : MvPolynomial (Fin n) ℂ), (∀ c : ℂ, f ≠ C c) →
      (Polynomial.aeval f : Polynomial ℂ →ₐ[ℂ] MvPolynomial (Fin n) ℂ).toRingHom.Flat ∧
      {t : ℂ | ¬ Algebra.Smooth ℂ (Fibre f t)}.Finite ∧
      ∃ ε : ℝ, 0 < ε ∧ ∀ t : ℂ, t ≠ 0 → ‖t‖ < ε → Algebra.Smooth ℂ (Fibre f t) := by
  sorry

end OMA.S_mo_270871
