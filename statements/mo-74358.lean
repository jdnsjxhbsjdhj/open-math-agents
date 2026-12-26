import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.AdicCompletion.Algebra
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.KrullDimension.Basic
import Mathlib.RingTheory.LocalRing.ResidueField.Basic
import Mathlib.RingTheory.Localization.AtPrime.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.RingTheory.Regular.RegularSequence
import Mathlib.RingTheory.RegularLocalRing.Defs

/-!
# Multiplicity-preserving deformations of the associated graded ring

Source: https://mathoverflow.net/questions/74358

Dmitry Kerner asks whether, given a non-regular local ring `(R, m)` and its associated graded ring
`gr_m R = ⨁_{d ≥ 0} m^d / m^{d+1}`, every flat deformation of `gr_m R` that preserves the
Hilbert-Samuel multiplicity is induced from a deformation of `R`, in particular when `(R, m)` is
the formal germ of an isolated Cohen-Macaulay singularity over `ℂ`.

We formalize this question for complete Noetherian Cohen-Macaulay local `ℂ`-algebra domains
`(R, m)` with residue field `ℂ` and isolated non-regular singularity, and flat standard-graded
one-parameter deformations `ℂ[s][X_0, ..., X_{n-1}] ⧸ J` of `gr_m R` over `ℂ[s]` whose fibers all
have the same Hilbert-Samuel multiplicity, allowing induction either by a normally flat filtered
local deformation over an arbitrary Noetherian local `ℂ`-algebra base (including first-order,
formal, analytic, and ramified local base changes) or by the fiber local rings along a section of a
flat Noetherian family over `ℂ[s]` (allowing arbitrary nonconstant polynomial base change).
-/

namespace OMA.S_mo_74358

/-- A local ring `R` is Cohen-Macaulay if it is Noetherian and admits a regular sequence in its
maximal ideal whose length equals its Krull dimension. -/
def IsCohenMacaulayLocalRing (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  IsNoetherianRing R ∧
    ∃ rs : List R, (∀ r ∈ rs, r ∈ IsLocalRing.maximalIdeal R) ∧
      RingTheory.Sequence.IsRegular R rs ∧
      (rs.length : WithBot ℕ∞) = ringKrullDim R

/-- A local ring `R` has an isolated singularity if it is not regular, while its localization at
every non-maximal prime ideal is a regular local ring. -/
def HasIsolatedSingularity (R : Type) [CommRing R] [IsLocalRing R] : Prop :=
  ¬ IsRegularLocalRing R ∧
    ∀ (P : Ideal R) (_ : P.IsPrime), P ≠ IsLocalRing.maximalIdeal R →
      IsRegularLocalRing (Localization.AtPrime P)

/-- An ideal `J` of `B[X_0, ..., X_{n-1}]` is homogeneous for the standard grading if it contains
every homogeneous component of each of its elements. -/
def IsHomogeneousIdeal {B : Type} [CommRing B] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) B)) : Prop :=
  ∀ F ∈ J, ∀ d : ℕ, MvPolynomial.homogeneousComponent d F ∈ J

/-- A homogeneous ideal `J` of `B[X_0, ..., X_{n-1}]` presents the associated graded `B`-algebra
`gr_I(A) = ⨁_{d ≥ 0} I^d / I^{d+1}` of an ideal `I` in a `B`-algebra `A` (i.e. there is a
degree-preserving `B`-algebra isomorphism `B[X_0, ..., X_{n-1}] ⧸ J ≃ ⨁_{d ≥ 0} I^d / I^{d+1}`). -/
def IsAssocGradedPresentation (B : Type) [CommRing B] (A : Type) [CommRing A] [Algebra B A]
    (I : Ideal A) (n : ℕ) (J : Ideal (MvPolynomial (Fin n) B)) : Prop :=
  IsHomogeneousIdeal n J ∧
    ∃ a : Fin n → A, (∀ i, a i ∈ I) ∧
      (∀ d (F : MvPolynomial (Fin n) B),
        F ∈ MvPolynomial.homogeneousSubmodule (Fin n) B d →
          (MvPolynomial.aeval a F ∈ I ^ (d + 1) ↔ F ∈ J)) ∧
      (∀ d (x : A), x ∈ I ^ d →
        ∃ F ∈ MvPolynomial.homogeneousSubmodule (Fin n) B d,
          x - MvPolynomial.aeval a F ∈ I ^ (d + 1))

/-- Specialization of a family of ideals `J ⊆ ℂ[s][X_0, ..., X_{n-1}]` at `s = b` in a
`ℂ`-algebra `B`. -/
noncomputable def fiberIdeal {B : Type} [CommRing B] [Algebra ℂ B] (n : ℕ)
    (J : Ideal (MvPolynomial (Fin n) (Polynomial ℂ))) (b : B) :
    Ideal (MvPolynomial (Fin n) B) :=
  Ideal.map (MvPolynomial.map (Polynomial.aeval b).toRingHom) J

/-- A standard-graded quotient `G = ℂ[X_0, ..., X_{n-1}] ⧸ I` has Hilbert-Samuel multiplicity `e`
if `e ≥ 1` and its cumulative Hilbert function `N ↦ ∑_{d ≤ N} dim_ℂ G_d` agrees for large `N` with
a polynomial of degree `k = ringKrullDim G` and leading coefficient `e / k!`. -/
def HasGradedMultiplicity (n : ℕ) (I : Ideal (MvPolynomial (Fin n) ℂ)) (e : ℕ) : Prop :=
  1 ≤ e ∧ ∃ (k : ℕ) (P : Polynomial ℚ) (N₀ : ℕ),
    (k : WithBot ℕ∞) = ringKrullDim (MvPolynomial (Fin n) ℂ ⧸ I) ∧
    P.degree = (k : WithBot ℕ) ∧
    P.leadingCoeff = (e : ℚ) / (Nat.factorial k : ℚ) ∧
    ∀ N, N₀ ≤ N →
      P.eval (N : ℚ) =
        ((Finset.sum (Finset.range (N + 1)) fun d =>
          Module.finrank ℂ
            (↥(MvPolynomial.homogeneousSubmodule (Fin n) ℂ d) ⧸
              Submodule.comap (MvPolynomial.homogeneousSubmodule (Fin n) ℂ d).subtype
                (I.restrictScalars ℂ))) : ℚ)

/-- A homogeneous ideal `J` of `ℂ[s][X_0, ..., X_{n-1}]` defines a flat multiplicity-preserving
one-parameter graded deformation of `gr_m R` over `ℂ[s]`. -/
def IsMultiplicityPreservingGradedDeformation (R : Type) [CommRing R] [IsLocalRing R]
    [Algebra ℂ R] (n : ℕ) (J : Ideal (MvPolynomial (Fin n) (Polynomial ℂ))) : Prop :=
  IsHomogeneousIdeal n J ∧
    Module.Flat (Polynomial ℂ) (MvPolynomial (Fin n) (Polynomial ℂ) ⧸ J) ∧
    IsAssocGradedPresentation ℂ R (IsLocalRing.maximalIdeal R) n (fiberIdeal n J (0 : ℂ)) ∧
    ∃ e : ℕ, ∀ c : ℂ, HasGradedMultiplicity n (fiberIdeal n J c) e

/-- The graded deformation `J` is induced by a normally flat filtered local deformation `(A, I)` of
`(R, m)` over some Noetherian local `ℂ`-algebra `(B, m_B)` along a nonzero parameter `b ∈ m_B`. -/
def IsInducedByFilteredDeformation (R : Type) [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    (n : ℕ) (J : Ideal (MvPolynomial (Fin n) (Polynomial ℂ))) : Prop :=
  ∃ (B : Type) (_ : CommRing B) (_ : IsLocalRing B) (_ : IsNoetherianRing B) (_ : Algebra ℂ B)
    (b : B),
    b ∈ IsLocalRing.maximalIdeal B ∧ b ≠ 0 ∧
    ∃ (A : Type) (_ : CommRing A) (_ : IsLocalRing A) (_ : IsNoetherianRing A)
      (_ : Algebra ℂ A) (_ : Algebra B A) (_ : IsScalarTower ℂ B A) (_ : Module.Flat B A)
      (I : Ideal A) (π : A →ₐ[ℂ] R),
      I ≠ ⊤ ∧ Function.Surjective π ∧
      RingHom.ker π.toRingHom = Ideal.map (algebraMap B A) (IsLocalRing.maximalIdeal B) ∧
      Ideal.map π.toRingHom I = IsLocalRing.maximalIdeal R ∧
      IsAssocGradedPresentation B A I n (fiberIdeal n J b)

/-- The ideal of the fiber `T ⧸ (s - c) T` along a section `σ : T →ₐ[ℂ[s]] ℂ[s]`. -/
noncomputable def sectionFiberIdeal (T : Type) [CommRing T] [Algebra (Polynomial ℂ) T]
    (σ : T →ₐ[Polynomial ℂ] Polynomial ℂ) (c : ℂ) :
    Ideal (T ⧸ Ideal.span {algebraMap (Polynomial ℂ) T (Polynomial.X - Polynomial.C c)}) :=
  Ideal.map
    (Ideal.Quotient.mk
      (Ideal.span {algebraMap (Polynomial ℂ) T (Polynomial.X - Polynomial.C c)}))
    (RingHom.ker ((Polynomial.evalRingHom c).comp σ.toRingHom))

/-- The graded deformation `J` is induced along the nearby fibers of a flat Noetherian family `T`
over `ℂ[s]` with section `σ` whose central-fiber completion is `R` (up to any nonconstant
polynomial base change `p` with `p(0) = 0`). -/
def IsInducedByFiberDeformation (R : Type) [CommRing R] [IsLocalRing R] [Algebra ℂ R]
    (n : ℕ) (J : Ideal (MvPolynomial (Fin n) (Polynomial ℂ))) : Prop :=
  ∃ (T : Type) (_ : CommRing T) (_ : IsNoetherianRing T) (_ : Algebra ℂ T)
    (_ : Algebra (Polynomial ℂ) T) (_ : IsScalarTower ℂ (Polynomial ℂ) T)
    (_ : Module.Flat (Polynomial ℂ) T) (σ : T →ₐ[Polynomial ℂ] Polynomial ℂ)
    (p : Polynomial ℂ) (δ : ℝ) (_ : (sectionFiberIdeal T σ 0).IsPrime),
    p.eval 0 = 0 ∧ p ≠ 0 ∧ 0 < δ ∧
    Nonempty
      (AdicCompletion
        (IsLocalRing.maximalIdeal (Localization.AtPrime (sectionFiberIdeal T σ 0)))
        (Localization.AtPrime (sectionFiberIdeal T σ 0)) ≃ₐ[ℂ] R) ∧
    ∀ c : ℂ, c ≠ 0 → ‖c‖ < δ →
      ∃ (_ : (sectionFiberIdeal T σ c).IsPrime),
        IsAssocGradedPresentation ℂ (Localization.AtPrime (sectionFiberIdeal T σ c))
          (IsLocalRing.maximalIdeal (Localization.AtPrime (sectionFiberIdeal T σ c)))
          n (fiberIdeal n J (p.eval c))

theorem main :
    ∀ (R : Type) [CommRing R] [IsLocalRing R] [Algebra ℂ R],
      IsDomain R →
      IsAdicComplete (IsLocalRing.maximalIdeal R) R →
      Function.Surjective (algebraMap ℂ (IsLocalRing.ResidueField R)) →
      IsCohenMacaulayLocalRing R →
      HasIsolatedSingularity R →
      ∀ (n : ℕ) (J : Ideal (MvPolynomial (Fin n) (Polynomial ℂ))),
        IsMultiplicityPreservingGradedDeformation R n J →
        IsInducedByFilteredDeformation R n J ∨ IsInducedByFiberDeformation R n J := by
  sorry

end OMA.S_mo_74358
