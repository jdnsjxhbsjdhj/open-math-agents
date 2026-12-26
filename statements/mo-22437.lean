import Mathlib

/-!
# Compactifications of algebraic varieties

Source: https://mathoverflow.net/questions/22437

The question asks for an easy proof that every algebraic variety `X` over a field admits an open
embedding into a proper variety (Nagata's theorem for varieties).

`main` gives what the elementary method (closures of images and of graphs) proves.

1. If `X` is affine or quasi-projective, then `X` has a compactification: a dense open immersion into
   a proper variety.
2. For every variety `X`, without any projectivity assumption, there is a proper surjective birational
   morphism `X' → X` from a variety `X'` which has a compactification (Chow's lemma in the form
   relevant here).

A variety is an integral scheme, separated and of finite type over the field. The compactification of
`X` itself, for `X` not quasi-projective, is Nagata's theorem and is not proved here.
-/

namespace OMA.S_mo_22437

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

/-- `s : X ⟶ Spec k` makes `X` a variety: integral, separated and of finite type over `k`. -/
def IsVariety {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  IsIntegral X ∧ IsSeparated s ∧ LocallyOfFiniteType s ∧ QuasiCompact s

/-- `X` is a dense open subscheme of a variety which is proper over `k`. -/
def HasCompactification {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of k)) :
    Prop :=
  ∃ (Y : Scheme.{0}) (j : X ⟶ Y) (t : Y ⟶ Spec (CommRingCat.of k)),
    IsVariety t ∧ IsProper t ∧ IsOpenImmersion j ∧ IsDominant j ∧ j ≫ t = s

/-- `X` is a locally closed subscheme of some projective space over `k`. -/
def IsQuasiProjective {k : Type} [Field k] {X : Scheme.{0}} (s : X ⟶ Spec (CommRingCat.of k)) :
    Prop :=
  ∃ (n : ℕ) (i : X ⟶ projSpace k n), IsImmersion i ∧ i ≫ projSpaceStr k n = s

theorem main : ∀ (k : Type) [Field k] (X : Scheme.{0}) (s : X ⟶ Spec (CommRingCat.of k)),
    IsVariety s →
      ((IsAffine X ∨ IsQuasiProjective s) → HasCompactification s) ∧
      ∃ (X' : Scheme.{0}) (π : X' ⟶ X), IsVariety (π ≫ s) ∧ IsProper π ∧ Surjective π ∧
        (∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (π ∣_ U)) ∧ HasCompactification (π ≫ s) := by
  sorry

end OMA.S_mo_22437
