import Mathlib.AlgebraicGeometry.FunctionField
import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.QuasiCompact
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
import Mathlib.RingTheory.Kaehler.Basic

-- Problem: Is the normalization of a blowup of a LC variety again LC ?
-- Source: https://mathoverflow.net/questions/233482 (Jeremy Berquist)

open AlgebraicGeometry CategoryTheory
open scoped TensorProduct

namespace OMA.S_mo_233482

universe u

/-- A scheme is normal if all of its stalks are integrally closed. -/
def IsNormalScheme (X : Scheme.{u}) : Prop :=
  ∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)

/-- A morphism of schemes `f : Y ⟶ X` is birational if it restricts to an isomorphism between
nonempty open subschemes of `Y` and `X`. -/
def IsBirationalMorphism {X Y : Scheme.{u}} (f : Y ⟶ X) : Prop :=
  ∃ (U : X.Opens) (V : Y.Opens) (hVU : V ≤ f ⁻¹ᵁ U),
    Nonempty U ∧ Nonempty V ∧ IsIso (f.resLE U V hVU)

/-- The inverse image ideal sheaf of a closed subscheme `iZ : Z ⟶ X` along `g : T ⟶ X` is an
effective Cartier divisor (locally generated on affine opens via a single nonzerodivisor). -/
def IsEffectiveCartierPullback {X Z T : Scheme.{u}} (iZ : Z ⟶ X) (g : T ⟶ X) : Prop :=
  ∀ t : T, ∃ (U : X.affineOpens) (V : T.affineOpens) (hVU : V.1 ≤ g ⁻¹ᵁ U.1) (a : Γ(T, V.1)),
    t ∈ V.1 ∧ a ∈ nonZeroDivisors Γ(T, V.1) ∧
      Ideal.map (g.appLE U.1 V.1 hVU).hom (iZ.ker.ideal U) = Ideal.span {a}

/-- Universal property characterizing the blowup `π : B ⟶ X` of `X` along `iZ : Z ⟶ X`
(Hartshorne, Proposition II.7.14; Stacks Project, Tag 0806). -/
def IsBlowup {X Z B : Scheme.{u}} (iZ : Z ⟶ X) (π : B ⟶ X) : Prop :=
  IsEffectiveCartierPullback iZ π ∧
    ∀ (T : Scheme.{u}) (g : T ⟶ X), IsEffectiveCartierPullback iZ g →
      ∃! l : T ⟶ B, l ≫ π = g

/-- A morphism `ν : X' ⟶ B` is a normalization of an integral scheme `B` if `X'` is an integral
normal scheme and `ν` is integral and birational. -/
def IsNormalization {B X' : Scheme.{u}} (ν : X' ⟶ B) : Prop :=
  IsIntegral X' ∧ IsNormalScheme X' ∧ IsIntegralHom ν ∧ IsBirationalMorphism ν

/-- Canonical `k`-algebra map into the stalk `𝒪_{X,x}` of a `k`-scheme `(X, sX)`. -/
noncomputable def toStalk (k : Type u) [CommRing k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) (x : X) : k →+* X.presheaf.stalk x :=
  ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫ X.presheaf.germ ⊤ x trivial).hom

/-- Canonical `k`-algebra map into the function field of an integral `k`-scheme `(X, sX)`. -/
noncomputable def toFunctionField (k : Type u) [CommRing k] {X : Scheme.{u}}
    [IsIntegral X] (sX : X ⟶ Spec (.of k)) : k →+* X.functionField :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  ((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop ≫ X.germToFunctionField ⊤).hom

/-- Canonical `k`-algebra embedding of a stalk `𝒪_{X,x}` into the function field `k(X)`. -/
noncomputable def stalkToFunctionField (k : Type u) [CommRing k] {X : Scheme.{u}}
    [IsIntegral X] (sX : X ⟶ Spec (.of k)) (x : X) :
    letI : Algebra k (X.presheaf.stalk x) := (toStalk k sX x).toAlgebra
    letI : Algebra k X.functionField := (toFunctionField k sX).toAlgebra
    X.presheaf.stalk x →ₐ[k] X.functionField :=
  haveI : Nonempty (⊤ : X.Opens) := ⟨⟨genericPoint X, trivial⟩⟩
  letI : Algebra k (X.presheaf.stalk x) := (toStalk k sX x).toAlgebra
  letI : Algebra k X.functionField := (toFunctionField k sX).toAlgebra
  { toRingHom := algebraMap (X.presheaf.stalk x) X.functionField
    commutes' := fun r => X.algebraMap_germ_eq_germToFunctionField (U := ⊤) (x := x) trivial
      (((Scheme.ΓSpecIso (.of k)).inv ≫ sX.appTop).hom r) }

/-- Local `m`-pluricanonical generator `(ι_*(b_0) ∧ ⋯ ∧ ι_*(b_{d-1}))^{⊗ m}` associated to a free
`R`-basis `b` of `Ω[R⁄k]` of rank `d = finrank_K Ω[K⁄k]`. -/
noncomputable def pluriBasisForm (k : Type u) [Field k]
    {R K : Type u} [CommRing R] [Field K] [Algebra k R] [Algebra k K]
    (ι : R →ₐ[k] K) (m : ℕ)
    (b : Module.Basis (Fin (Module.finrank K Ω[K⁄k])) R Ω[R⁄k]) :
    ⨂[K]^m (⋀[K]^(Module.finrank K Ω[K⁄k]) Ω[K⁄k]) :=
  letI : Algebra R K := ι.toRingHom.toAlgebra
  haveI : IsScalarTower k R K := IsScalarTower.of_algebraMap_eq' ι.comp_algebraMap.symm
  PiTensorProduct.tprod K fun _ : Fin m =>
    exteriorPower.ιMulti K (Module.finrank K Ω[K⁄k]) fun i =>
      KaehlerDifferential.map k k R K (b i)

/-- A field element `c : K` has valuation `n : ℤ` with respect to a discrete valuation ring `R`
and ring homomorphism `f : R →+* K`. -/
def HasDVRVal {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] (f : R →+* K) (c : K) (n : ℤ) : Prop :=
  ∃ (r s : R) (a b : ℕ), r ≠ 0 ∧ s ≠ 0 ∧ c * f s = f r ∧
    IsDiscreteValuationRing.addVal R r = (a : ℕ∞) ∧
    IsDiscreteValuationRing.addVal R s = (b : ℕ∞) ∧
    (a : ℤ) - (b : ℤ) = n

/-- A rational `m`-pluricanonical form `η` has order of vanishing `n : ℤ` along a discrete
valuation ring `R` over `k` equipped with `ι : R →ₐ[k] K`. -/
def HasPluriOrder (k : Type u) [Field k]
    {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [Field K] [Algebra k R] [Algebra k K]
    (ι : R →ₐ[k] K) (m : ℕ)
    (η : ⨂[K]^m (⋀[K]^(Module.finrank K Ω[K⁄k]) Ω[K⁄k])) (n : ℤ) : Prop :=
  ∃ (b : Module.Basis (Fin (Module.finrank K Ω[K⁄k])) R Ω[R⁄k]) (c : K),
    η = c • pluriBasisForm k ι m b ∧ HasDVRVal ι.toRingHom c n

/-- A variety `(X, sX)` over `k` is log canonical (Kollar-Mori, Definitions 2.22, 2.24, 2.34):
`X` is normal, `m K_X` is Cartier for some integer `m ≥ 1` (locally generated on an open `U`
around each point `x` via a nonzero rational `m`-pluricanonical form `η` of order `0` along every
prime divisor of `X` meeting `U`), and every prime divisor `e` on every normal birational model
`f : Y ⟶ X` over `k` with `f(e) ∈ U` satisfies `ord_e(f^* η) ≥ -m` (discrepancy `a(e, X) ≥ -1`). -/
def IsLogCanonical (k : Type u) [Field k] {X : Scheme.{u}}
    (sX : X ⟶ Spec (.of k)) [IsIntegral X] : Prop :=
  letI : Algebra k X.functionField := (toFunctionField k sX).toAlgebra
  IsNormalScheme X ∧
    ∃ m : ℕ, 0 < m ∧
      ∀ x : X, ∃ (U : X.Opens)
          (η : ⨂[X.functionField]^m
            (⋀[X.functionField]^(Module.finrank X.functionField Ω[X.functionField⁄k])
              Ω[X.functionField⁄k])),
        x ∈ U ∧ η ≠ 0 ∧
        (∀ (z : X), z ∈ U → ∀ [IsDiscreteValuationRing (X.presheaf.stalk z)],
          letI : Algebra k (X.presheaf.stalk z) := (toStalk k sX z).toAlgebra
          HasPluriOrder k (stalkToFunctionField k sX z) m η 0) ∧
        (∀ (Y : Scheme.{u}) (sY : Y ⟶ Spec (.of k))
            [IsIntegral Y] [IsSeparated sY] [LocallyOfFiniteType sY] [QuasiCompact sY],
          IsNormalScheme Y →
          ∀ (f : Y ⟶ X), f ≫ sX = sY → IsBirationalMorphism f →
            ∀ (e : Y), f.base e ∈ U →
              ∀ [IsDiscreteValuationRing (Y.presheaf.stalk e)],
                letI : Algebra k (Y.presheaf.stalk e) := (toStalk k sY e).toAlgebra
                letI : Algebra k Y.functionField := (toFunctionField k sY).toAlgebra
                ∀ (φ : X.functionField ≃ₐ[k] Y.functionField),
                  (∀ a : X.presheaf.stalk (f.base e),
                    φ (algebraMap (X.presheaf.stalk (f.base e)) X.functionField a) =
                      algebraMap (Y.presheaf.stalk e) Y.functionField (f.stalkMap e a)) →
                  ∃ n : ℤ, -(m : ℤ) ≤ n ∧
                    HasPluriOrder k
                      (φ.symm.toAlgHom.comp (stalkToFunctionField k sY e)) m η n)

/-- If one blows up a proper closed subvariety `Z` in a log canonical variety `X` (over an
algebraically closed field of characteristic zero) and then normalizes, is the resulting variety
`X'` always log canonical? -/
theorem main :
    ∀ (k : Type u) [Field k] [IsAlgClosed k] [CharZero k]
      (X : Scheme.{u}) (sX : X ⟶ Spec (.of k))
      [IsIntegral X] [IsSeparated sX] [LocallyOfFiniteType sX] [QuasiCompact sX],
      IsLogCanonical k sX →
      ∀ (Z : Scheme.{u}) (iZ : Z ⟶ X) [IsIntegral Z] [IsClosedImmersion iZ],
        ¬ Function.Surjective iZ.base →
        ∀ (B : Scheme.{u}) (π : B ⟶ X),
          IsBlowup iZ π →
          ∀ (X' : Scheme.{u}) (ν : X' ⟶ B) (sX' : X' ⟶ Spec (.of k))
            [IsIntegral X'] [IsSeparated sX'] [LocallyOfFiniteType sX'] [QuasiCompact sX'],
            ν ≫ π ≫ sX = sX' →
            IsNormalization ν →
            IsLogCanonical k sX' := by
  sorry

end OMA.S_mo_233482
