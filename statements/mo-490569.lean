import Mathlib

/-!
Source: https://mathoverflow.net/questions/490569
Credit: @Kay0k1

A quadratic lower bound for the embedding dimension of the coarse moduli space of curves,
coming from the hyperelliptic locus.

At a general hyperelliptic curve of genus g the deformation space has dimension 3g - 3,
and the hyperelliptic involution fixes 2g - 1 coordinates y and negates the other g - 2
coordinates z. The local ring of M_g is the invariant ring. The theorem shows that the
least number of algebra generators of the invariant polynomial ring, with p = 2g - 1 and
r = g - 2, is p + r (r + 1) / 2. Since this ring is graded, that number is its embedding
dimension at the origin. Hence the maximum asked about is at least
2g - 1 + (g - 2)(g - 1) / 2. The local description of M_g is standard deformation theory
and is not formalised. No upper bound and no claim that this is the maximum is made.
-/

namespace OMA.S_mo_490569

open MvPolynomial

/-- The involution negating the second block of variables. -/
noncomputable def invol (p r : ℕ) :
    MvPolynomial (Fin p ⊕ Fin r) ℂ →ₐ[ℂ] MvPolynomial (Fin p ⊕ Fin r) ℂ :=
  aeval (Sum.elim (fun i => X (Sum.inl i)) (fun j => -X (Sum.inr j)))

/-- The invariant ring. -/
noncomputable def invariants (p r : ℕ) : Subalgebra ℂ (MvPolynomial (Fin p ⊕ Fin r) ℂ) :=
  AlgHom.equalizer (invol p r) (AlgHom.id ℂ _)

theorem main :
    ∀ p r : ℕ,
      IsLeast {N : ℕ | ∃ s : Finset (MvPolynomial (Fin p ⊕ Fin r) ℂ),
          s.card = N ∧ Algebra.adjoin ℂ (s : Set (MvPolynomial (Fin p ⊕ Fin r) ℂ))
            = invariants p r}
        (p + r * (r + 1) / 2) := by
  sorry

end OMA.S_mo_490569
