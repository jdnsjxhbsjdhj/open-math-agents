import Mathlib.AlgebraicGeometry.Fiber
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Proper
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.KrullDimension

/-!
# Factorizing morphisms birationally to remove exceptional divisors

Source: https://mathoverflow.net/questions/448252

Suppose `f : X ⟶ Y` is a surjective morphism with connected fibers between normal projective
varieties over an algebraically closed field of characteristic zero, where `X` is smooth (and in
particular `ℚ`-factorial), and suppose `E ⊆ X` is the unique `f`-exceptional prime divisor
(meaning `codim_Y(closure (f '' E)) ≥ 2`). Without assuming `f ⁻¹' (f '' E) = E`, does `f` always
have a factorization `X ⟶ Y' ⟶ Y` where `Y'` is a normal projective variety, `Y' ⟶ Y` is a
birational morphism, and `X ⟶ Y'` has no exceptional prime divisors?
-/

namespace OMA.S_mo_448252

universe u

open AlgebraicGeometry CategoryTheory

/-- Projective `n`-space `ℙ^n_k = Proj k[X_0, ..., X_n]` over a field `k`. -/
noncomputable def ProjectiveSpace (k : Type u) [Field k] (n : ℕ) : Scheme.{u} :=
  @Proj _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k) MvPolynomial.gradedAlgebra

/-- The canonical structure morphism `ℙ^n_k ⟶ Spec k`. -/
noncomputable def projectiveSpaceToSpec (k : Type u) [Field k] (n : ℕ) :
    ProjectiveSpace k n ⟶ Spec (CommRingCat.of k) :=
  @Proj.toSpecZero _ _ _ _ _ (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k)
      MvPolynomial.gradedAlgebra ≫
    Spec.map (CommRingCat.ofHom
      (algebraMap k (MvPolynomial.homogeneousSubmodule (Fin (n + 1)) k 0)))

/-- A `k`-scheme `p : X ⟶ Spec k` is projective over `k` if there is a closed immersion into
`ℙ^n_k` over `Spec k` for some `n : ℕ`. -/
def IsProjectiveOverField (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  ∃ (n : ℕ) (ι : X ⟶ ProjectiveSpace k n),
    IsClosedImmersion ι ∧ ι ≫ projectiveSpaceToSpec k n = p

/-- A scheme `X` is normal if every stalk `𝒪_{X, x}` is an integrally closed integral domain. -/
def IsNormalScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsDomain (X.presheaf.stalk x) ∧ IsIntegrallyClosed (X.presheaf.stalk x)

/-- A normal projective variety over a field `k`: an integral normal scheme projective over `k`. -/
def IsNormalProjectiveVariety (k : Type u) [Field k] {X : Scheme.{u}}
    (p : X ⟶ Spec (CommRingCat.of k)) : Prop :=
  AlgebraicGeometry.IsIntegral X ∧ IsNormalScheme X ∧ IsProjectiveOverField k p

/-- A prime divisor on `X` is an irreducible closed subset of codimension `1`. -/
def IsPrimeDivisor (X : Scheme.{u}) (D : Set X) : Prop :=
  IsClosed D ∧ IsIrreducible D ∧ topologicalKrullDim D + 1 = topologicalKrullDim X

/-- A prime divisor `D` on `X` is `f`-exceptional if `closure (f '' D)` has codimension at least
`2` in `Y`. -/
def IsExceptionalDivisor {X Y : Scheme.{u}} (f : X ⟶ Y) (D : Set X) : Prop :=
  IsPrimeDivisor X D ∧ topologicalKrullDim (closure (f '' D)) + 2 ≤ topologicalKrullDim Y

/-- A morphism `h : Y' ⟶ Y` is birational if it restricts to an isomorphism between nonempty open
subschemes of `Y'` and `Y`. -/
def IsBirational {Y' Y : Scheme.{u}} (h : Y' ⟶ Y) : Prop :=
  ∃ (V : Y'.Opens) (U : Y.Opens), (V : Set Y').Nonempty ∧ (U : Set Y).Nonempty ∧
    ∃ e : (V : Scheme.{u}) ≅ (U : Scheme.{u}), e.hom ≫ U.ι = V.ι ≫ h

theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
      (X Y : Scheme.{u})
      (pX : X ⟶ Spec (CommRingCat.of k)) (pY : Y ⟶ Spec (CommRingCat.of k))
      (f : X ⟶ Y) (E : Set X),
      IsNormalProjectiveVariety k pX →
      IsNormalProjectiveVariety k pY →
      Smooth pX →
      f ≫ pY = pX →
      Function.Surjective f →
      (∀ y : Y, ConnectedSpace (f.fiber y)) →
      IsExceptionalDivisor f E →
      (∀ D : Set X, IsExceptionalDivisor f D → D = E) →
      ∃ (Y' : Scheme.{u}) (pY' : Y' ⟶ Spec (CommRingCat.of k))
        (g : X ⟶ Y') (h : Y' ⟶ Y),
        IsNormalProjectiveVariety k pY' ∧
        g ≫ pY' = pX ∧
        h ≫ pY = pY' ∧
        g ≫ h = f ∧
        IsBirational h ∧
        ∀ D : Set X, ¬ IsExceptionalDivisor g D := by
  sorry

end OMA.S_mo_448252
