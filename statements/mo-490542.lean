import Mathlib

/-!
# The smallest projective space containing the moduli space of curves of genus two

Source: https://mathoverflow.net/questions/490542

The question asks for the smallest `n` such that the coarse moduli space `M_g` of smooth complex curves
of genus `g ≥ 2` embeds in projective space of dimension `n`. `main` gives the exact answer for
`g = 2`: it is `n = 8`.

The input is Igusa's description of `M_2` (Arithmetic variety of moduli for genus two, 1960):
over the complex numbers `M_2` is the quotient of affine three space by the group of fifth roots of
unity acting by `(x, y, z) ↦ (ζ x, ζ² y, ζ³ z)`. We take this quotient, the spectrum of the ring of
invariants, as the definition of `M_2`; the identification with isomorphism classes of curves is not
formalized. An embedding is an immersion of schemes over `ℂ` (a locally closed subscheme).
The genera `g ≥ 3` are not treated.
-/

namespace OMA.S_mo_490542

open CategoryTheory AlgebraicGeometry

/-- Polynomials in `n + 1` variables, graded by total degree. -/
noncomputable instance grading (K : Type) [CommRing K] (n : ℕ) :
    GradedAlgebra (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K) :=
  MvPolynomial.gradedAlgebra

/-- Projective space of dimension `n` over `K`, as `Proj` of the polynomial ring. -/
noncomputable abbrev projSpace (K : Type) [CommRing K] (n : ℕ) : Scheme.{0} :=
  Proj (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K)

/-- The structure morphism of projective space. -/
noncomputable def projSpaceStr (K : Type) [CommRing K] (n : ℕ) :
    projSpace K n ⟶ Spec (CommRingCat.of K) :=
  Proj.toSpecZero _ ≫ Spec.map (CommRingCat.ofHom
    (algebraMap K (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) K 0)))

/-- The polynomials in three variables invariant under `(x, y, z) ↦ (ζ x, ζ² y, ζ³ z)` for every
fifth root of unity `ζ`. -/
noncomputable def invariants : Subalgebra ℂ (MvPolynomial (Fin 3) ℂ) :=
  ⨅ (ζ : ℂ) (_ : ζ ^ 5 = 1), AlgHom.equalizer
    (MvPolynomial.aeval fun i : Fin 3 =>
      (MvPolynomial.C (ζ ^ ((i : ℕ) + 1)) * MvPolynomial.X i : MvPolynomial (Fin 3) ℂ))
    (AlgHom.id ℂ (MvPolynomial (Fin 3) ℂ))

/-- The coarse moduli space of smooth curves of genus two over `ℂ`, in Igusa's description as the
quotient of affine three space by the fifth roots of unity. -/
noncomputable def moduliTwo : Scheme.{0} := Spec (CommRingCat.of invariants)

/-- The structure morphism of `moduliTwo`. -/
noncomputable def moduliTwoStr : moduliTwo ⟶ Spec (CommRingCat.of ℂ) :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ invariants))

/-- The smallest dimension of a projective space in which the moduli space of curves of genus two
embeds is `8`. -/
theorem main : IsLeast {n : ℕ | ∃ f : moduliTwo ⟶ projSpace ℂ n,
    IsImmersion f ∧ f ≫ projSpaceStr ℂ n = moduliTwoStr} 8 := by
  sorry

end OMA.S_mo_490542
