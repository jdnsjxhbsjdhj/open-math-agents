import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.CategoryTheory.Subobject.Limits
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.ExteriorPower.Basic
import Mathlib.LinearAlgebra.TensorPower.Basic
import Mathlib.RingTheory.DiscreteValuationRing.Basic

/-!
# Push-pull of canonical bundle for a resolution of singularities

Source: https://mathoverflow.net/questions/496396

Let `π : Y ⟶ X` be a resolution of singularities of a normal complex algebraic variety `X`,
with canonical sheaf `ω_Y` and push-pull image sheaf `ℱ = im(π^* π_* ω_Y ⟶ ω_Y)`.
When `X` has Kawamata log terminal (klt) singularities, does one always have
`ℱ = ω_Y(⌊-∑ a_i E_i⌋)`, where `E_i` are the `π`-exceptional prime divisors and `a_i`
are their discrepancies?
-/

open AlgebraicGeometry CategoryTheory Opposite

namespace OMA.S_mo_496396

/-- The base scheme `Spec ℂ`. -/
noncomputable abbrev complexBase : Scheme.{0} :=
  Spec (CommRingCat.of ℂ)

/-- The canonical `ℂ`-algebra structure map `ℂ →+* Γ(X, U)` for `p : X ⟶ Spec ℂ`. -/
noncomputable def sectionComplexHom {X : Scheme.{0}} (p : X ⟶ complexBase)
    (U : X.Opens) : ℂ →+* Γ(X, U) :=
  ((Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv ≫ p.appTop ≫
    X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom

/-- The canonical `ℂ`-algebra structure map `ℂ →+* 𝒪_{X, x}` on a stalk. -/
noncomputable def stalkComplexHom {X : Scheme.{0}} (p : X ⟶ complexBase)
    (x : X) : ℂ →+* X.presheaf.stalk x :=
  (X.presheaf.germ ⊤ x trivial).hom.comp (sectionComplexHom p ⊤)

/-- The `A`-module `⋀[A]^d Ω[A⁄ℂ]` of algebraic Kähler `d`-forms of a `ℂ`-algebra `(A, cA)`. -/
noncomputable abbrev DForms (d : ℕ) (A : Type) [CommRing A] (cA : ℂ →+* A) : Type :=
  @Subtype (@ExteriorAlgebra A _ (@KaehlerDifferential ℂ A _ _ cA.toAlgebra) _ _)
    (fun x => x ∈ @ExteriorAlgebra.exteriorPower A _ d
      (@KaehlerDifferential ℂ A _ _ cA.toAlgebra) _ _)

/-- Functorial pullback `⋀[A]^d Ω[A⁄ℂ] →ₛₗ[φ] ⋀[B]^d Ω[B⁄ℂ]` along a `ℂ`-algebra map `φ`. -/
noncomputable def dFormsMap (d : ℕ) {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB) :
    DForms d A cA →ₛₗ[φ] DForms d B cB :=
  let _ : Algebra ℂ A := cA.toAlgebra
  let _ : Algebra ℂ B := cB.toAlgebra
  let _ : Algebra A B := φ.toAlgebra
  have _ : IsScalarTower ℂ A B := IsScalarTower.of_algebraMap_eq' hφ.symm
  have _ : SMulCommClass ℂ A B := ⟨fun r a b => mul_left_comm (cB r) (φ a) b⟩
  let kMap : Ω[A⁄ℂ] →ₗ[A] Ω[B⁄ℂ] := KaehlerDifferential.map ℂ ℂ A B
  let alt : Ω[A⁄ℂ] [⋀^Fin d]→ₗ[A] ↥(⋀[B]^d Ω[B⁄ℂ]) :=
    { toMultilinearMap :=
        ((exteriorPower.ιMulti B d).toMultilinearMap.restrictScalars A).compLinearMap
          (fun _ => kMap)
      map_eq_zero_of_eq' := fun v _ _ hv hij =>
        (exteriorPower.ιMulti B d).map_eq_zero_of_eq (kMap ∘ v) (congrArg kMap hv) hij }
  let lin : ↥(⋀[A]^d Ω[A⁄ℂ]) →ₗ[A] ↥(⋀[B]^d Ω[B⁄ℂ]) :=
    exteriorPower.alternatingMapLinearEquiv alt
  { toAddHom := lin.toAddHom
    map_smul' := lin.map_smul' }

/-- The `m`-th tensor power `(⋀[A]^d Ω[A⁄ℂ])^{⊗ m}` of algebraic `d`-forms. -/
noncomputable abbrev PluriForms (d m : ℕ) (A : Type) [CommRing A] (cA : ℂ →+* A) : Type :=
  TensorPower A m (DForms d A cA)

/-- The `m`-fold tensor power `ω^{⊗ m}` of a `d`-form `ω`. -/
noncomputable def tensorPowElem (m : ℕ) {R M : Type} [CommRing R]
    [AddCommGroup M] [Module R M] (ω : M) : TensorPower R m M :=
  PiTensorProduct.tprod R (fun _ : Fin m => ω)

/-- Functorial pullback on `m`-pluricanonical forms along a `ℂ`-algebra map `φ`. -/
noncomputable def pluriFormsMap (d m : ℕ) {A B : Type} [CommRing A] [CommRing B]
    (cA : ℂ →+* A) (cB : ℂ →+* B) (φ : A →+* B) (hφ : φ.comp cA = cB) :
    PluriForms d m A cA →ₛₗ[φ] PluriForms d m B cB :=
  let _ : Algebra A B := φ.toAlgebra
  let df : DForms d A cA →ₗ[A] DForms d B cB :=
    { toAddHom := (dFormsMap d cA cB φ hφ).toAddHom
      map_smul' := (dFormsMap d cA cB φ hφ).map_smul' }
  let mult : MultilinearMap A (fun _ : Fin m => DForms d A cA) (PluriForms d m B cB) :=
    ((PiTensorProduct.tprod B (s := fun _ : Fin m => DForms d B cB)).restrictScalars A
      ).compLinearMap (fun _ => df)
  let lin : PluriForms d m A cA →ₗ[A] PluriForms d m B cB := PiTensorProduct.lift mult
  { toAddHom := lin.toAddHom
    map_smul' := lin.map_smul' }

/-- An element `e : M` is a free rank-`1` `R`-module basis generator of `M`. -/
def IsFreeRankOneGenerator (R : Type) {M : Type} [CommRing R] [AddCommGroup M] [Module R M]
    (e : M) : Prop :=
  ∀ x : M, ∃! r : R, r • e = x

/-- A normal complex algebraic variety of dimension `d`: an integral, separated scheme of
finite type over `Spec ℂ` with integrally closed stalks and nonempty `d`-dimensional
smooth locus. -/
def IsNormalComplexVariety (d : ℕ) (X : Scheme.{0}) (pX : X ⟶ complexBase) : Prop :=
  ∃ _ : IsIntegral X, LocallyOfFiniteType pX ∧ QuasiCompact pX ∧ IsSeparated pX ∧
    (∀ x : X, IsIntegrallyClosed (X.presheaf.stalk x)) ∧
    ∃ U : X.Opens, (U : Set X).Nonempty ∧ SmoothOfRelativeDimension d (U.ι ≫ pX)

/-- A smooth complex algebraic variety of dimension `d`. -/
def IsSmoothComplexVariety (d : ℕ) (Y : Scheme.{0}) (pY : Y ⟶ complexBase) : Prop :=
  IsIntegral Y ∧ LocallyOfFiniteType pY ∧ QuasiCompact pY ∧ IsSeparated pY ∧
    SmoothOfRelativeDimension d pY

/-- A proper birational morphism `f : Z ⟶ X` of `ℂ`-varieties. -/
def IsProperBirationalOver {X Z : Scheme.{0}} (pX : X ⟶ complexBase)
    (pZ : Z ⟶ complexBase) (f : Z ⟶ X) : Prop :=
  f ≫ pX = pZ ∧ IsProper f ∧
    ∃ U : X.Opens, (U : Set X).Nonempty ∧ IsIso (f ∣_ U)

/-- A resolution of singularities `π : Y ⟶ X` of a `d`-dimensional normal complex variety `X`:
a proper birational `ℂ`-morphism from a smooth `d`-dimensional complex variety `Y` that is an
isomorphism over the `d`-dimensional smooth locus of `X`. -/
def IsResolutionOfSingularities (d : ℕ) (X : Scheme.{0}) (pX : X ⟶ complexBase)
    (Y : Scheme.{0}) (pY : Y ⟶ complexBase) (π : Y ⟶ X) : Prop :=
  IsNormalComplexVariety d X pX ∧ IsSmoothComplexVariety d Y pY ∧
    IsProperBirationalOver pX pY π ∧
    ∀ U : X.Opens, SmoothOfRelativeDimension d (U.ι ≫ pX) → IsIso (π ∣_ U)

/-- A codimension-`1` point `η` of `Z` (generic point of a prime divisor), characterized on a
normal variety by its stalk `𝒪_{Z, η}` being a discrete valuation ring. -/
def IsPrimeDivisorPoint (Z : Scheme.{0}) (η : Z) : Prop :=
  ∃ hD : IsDomain (Z.presheaf.stalk η), @IsDiscreteValuationRing (Z.presheaf.stalk η) _ hD

/-- An `f`-exceptional prime divisor point `η` of `Z`: a prime divisor point over whose image
`f` is not a local isomorphism. -/
def IsExceptionalDivisor {X Z : Scheme.{0}} (f : Z ⟶ X) (η : Z) : Prop :=
  IsPrimeDivisorPoint Z η ∧ ¬ ∃ U : X.Opens, f.base η ∈ U ∧ IsIso (f ∣_ U)

/-- A local free generator of the reflexive `m`-pluricanonical sheaf `ω_X^{[m]}` on `U ⊆ X`,
represented by compatible free generators on all smooth affine opens `W ⊆ U`. -/
structure LocalPluriCanonicalGen (d m : ℕ) (X : Scheme.{0}) (pX : X ⟶ complexBase)
    (U : X.Opens) where
  hm : 0 < m
  sec : ∀ (W : X.Opens), W ≤ U → IsAffineOpen W →
    SmoothOfRelativeDimension d (W.ι ≫ pX) →
    PluriForms d m Γ(X, W) (sectionComplexHom pX W)
  isGen : ∀ (W : X.Opens) (hWU : W ≤ U) (hWA : IsAffineOpen W)
    (hWS : SmoothOfRelativeDimension d (W.ι ≫ pX)),
    IsFreeRankOneGenerator Γ(X, W) (sec W hWU hWA hWS)
  map_sec : ∀ (W₁ W₂ : X.Opens) (h₁ : W₁ ≤ U) (h₂ : W₂ ≤ U)
    (hA₁ : IsAffineOpen W₁) (hA₂ : IsAffineOpen W₂)
    (hS₁ : SmoothOfRelativeDimension d (W₁.ι ≫ pX))
    (hS₂ : SmoothOfRelativeDimension d (W₂.ι ≫ pX)) (h₂₁ : W₂ ≤ W₁)
    (hφ : (X.presheaf.map (homOfLE h₂₁).op).hom.comp (sectionComplexHom pX W₁) =
      sectionComplexHom pX W₂),
    sec W₂ h₂ hA₂ hS₂ =
      pluriFormsMap d m (sectionComplexHom pX W₁) (sectionComplexHom pX W₂)
        (X.presheaf.map (homOfLE h₂₁).op).hom hφ (sec W₁ h₁ hA₁ hS₁)

/-- `X` is `ℚ`-Gorenstein (`K_X` is `ℚ`-Cartier): locally around every point of `X`, some
positive reflexive tensor power `ω_X^{[m]}` is freely generated of rank `1`. -/
def IsQGorenstein (d : ℕ) (X : Scheme.{0}) (pX : X ⟶ complexBase) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (m : ℕ), x ∈ U ∧ Nonempty (LocalPluriCanonicalGen d m X pX U)

/-- The discrete valuation order of a nonzero element `x : K` with respect to a DVR `R`
mapping into `K` via `iR : R →+* K` is `k : ℤ`. -/
def HasDVROrder {R K : Type} [CommRing R] [Field K] (hD : IsDomain R)
    (hR : @IsDiscreteValuationRing R _ hD) (iR : R →+* K) (x : K) (k : ℤ) : Prop :=
  ∃ (num den : R) (u v : ℕ), num ≠ 0 ∧ den ≠ 0 ∧ iR den * x = iR num ∧
    @IsDiscreteValuationRing.addVal R _ hD hR num = (u : ℕ∞) ∧
    @IsDiscreteValuationRing.addVal R _ hD hR den = (v : ℕ∞) ∧
    (u : ℤ) - (v : ℤ) = k

/-- The discrepancy `a = a(E_η, X) ∈ ℚ` of a prime divisor `E_η` on a smooth variety `Z` with
proper birational `f : Z ⟶ X`: if `σ` is a local generator of `ω_X^{[m]}` around `f(η)` and
`τ` is a local generator of `ω_Z` around `η`, writing `f^*(σ) = g • τ^{⊗ m}` gives
`m · a = ord_η(g)`. -/
def IsDiscrepancy (d : ℕ) {X Z : Scheme.{0}} (pX : X ⟶ complexBase)
    (pZ : Z ⟶ complexBase) (f : Z ⟶ X) (η : Z) (a : ℚ) : Prop :=
  ∃ (_ : IsIntegral Z) (hD : IsDomain (Z.presheaf.stalk η))
    (hR : @IsDiscreteValuationRing (Z.presheaf.stalk η) _ hD)
    (U : X.Opens) (_ : f.base η ∈ U) (m : ℕ) (σ : LocalPluriCanonicalGen d m X pX U)
    (W : X.Opens) (hWU : W ≤ U) (hWA : IsAffineOpen W)
    (hWS : SmoothOfRelativeDimension d (W.ι ≫ pX))
    (V : Z.Opens) (_ : IsAffineOpen V) (_ : η ∈ V)
    (τ : DForms d Γ(Z, V) (sectionComplexHom pZ V)) (_ : IsFreeRankOneGenerator Γ(Z, V) τ)
    (V₀ : Z.Opens) (_ : Nonempty V₀) (hV₀V : V₀ ≤ V) (hV₀W : V₀ ≤ f ⁻¹ᵁ W)
    (hφ : (f.appLE W V₀ hV₀W).hom.comp (sectionComplexHom pX W) = sectionComplexHom pZ V₀)
    (hψ : (Z.presheaf.map (homOfLE hV₀V).op).hom.comp (sectionComplexHom pZ V) =
      sectionComplexHom pZ V₀)
    (g : Γ(Z, V₀)) (k : ℤ),
    pluriFormsMap d m (sectionComplexHom pX W) (sectionComplexHom pZ V₀)
        (f.appLE W V₀ hV₀W).hom hφ (σ.sec W hWU hWA hWS) =
      g • tensorPowElem m
        (dFormsMap d (sectionComplexHom pZ V) (sectionComplexHom pZ V₀)
          (Z.presheaf.map (homOfLE hV₀V).op).hom hψ τ) ∧
    HasDVROrder hD hR (Z.presheaf.stalkSpecializes (genericPoint_specializes η)).hom
      (Z.germToFunctionField V₀ g) k ∧
    (m : ℚ) * a = (k : ℚ)

/-- Kawamata log terminal (klt) singularities: `X` is a normal `ℚ`-Gorenstein complex variety
such that for every proper birational `ℂ`-morphism `f : Z ⟶ X` from a smooth complex variety
`Z`, every `f`-exceptional prime divisor has discrepancy strictly greater than `-1`. -/
def IsKlt (d : ℕ) (X : Scheme.{0}) (pX : X ⟶ complexBase) : Prop :=
  IsNormalComplexVariety d X pX ∧ IsQGorenstein d X pX ∧
    ∀ (Z : Scheme.{0}) (pZ : Z ⟶ complexBase) (f : Z ⟶ X),
      IsSmoothComplexVariety d Z pZ → IsProperBirationalOver pX pZ f →
      ∀ η : Z, IsExceptionalDivisor f η →
        ∃ a : ℚ, IsDiscrepancy d pX pZ f η a ∧ -1 < a

/-- Witness that `ω : Y.Modules` is the canonical sheaf `ω_Y = Ω^d_{Y/ℂ}`, functorially
identified with `⋀[Γ(Y, V)]^d Ω[Γ(Y, V)⁄ℂ]` on every affine open `V ⊆ Y`. -/
structure CanonicalSheafData (d : ℕ) (Y : Scheme.{0}) (pY : Y ⟶ complexBase)
    (ω : Y.Modules) where
  affineEquiv : ∀ (V : Y.Opens), IsAffineOpen V →
    Γ(ω, V) ≃ₗ[Γ(Y, V)] DForms d Γ(Y, V) (sectionComplexHom pY V)
  affineEquiv_restrict : ∀ (V W : Y.Opens) (hV : IsAffineOpen V) (hW : IsAffineOpen W)
    (hWV : W ≤ V)
    (hφ : (Y.presheaf.map (homOfLE hWV).op).hom.comp (sectionComplexHom pY V) =
      sectionComplexHom pY W)
    (s : Γ(ω, V)),
    affineEquiv W hW ((ω.val.map (homOfLE hWV).op).hom s) =
      dFormsMap d (sectionComplexHom pY V) (sectionComplexHom pY W)
        (Y.presheaf.map (homOfLE hWV).op).hom hφ (affineEquiv V hV s)

/-- The image subobject `ℱ = im(π^* π_* ω_Y ⟶ ω_Y)` of the push-pull adjunction counit. -/
noncomputable def pushPullSubobject {X Y : Scheme.{0}} (π : Y ⟶ X)
    (ω : Y.Modules) : Subobject ω :=
  Limits.imageSubobject ((Scheme.Modules.pullbackPushforwardAdjunction π).counit.app ω)

/-- Witness that `S : Subobject ω` is the subsheaf `ω_Y(⌊-∑ a_i E_i⌋) ⊆ ω_Y` (noting that
`a_i > -1` implies `⌊-a_i⌋ ≤ 0`), consisting on every affine open `V ⊆ Y` of those canonical
sections vanishing to order at least `-⌊-a_i⌋` along each `π`-exceptional prime divisor `E_i`. -/
def IsFloorDiscrepancyTwist (d : ℕ) {X Y : Scheme.{0}} (pY : Y ⟶ complexBase)
    (π : Y ⟶ X) (ω : Y.Modules) (hω : CanonicalSheafData d Y pY ω)
    (a : Y → ℚ) (S : Subobject ω) : Prop :=
  (∀ η : Y, IsExceptionalDivisor π η → Int.floor (-a η) ≤ 0) ∧
    ∀ (V : Y.Opens) (hV : IsAffineOpen V) (s : Γ(ω, V)),
      s ∈ Set.range (S.arrow.app V).hom ↔
        ∀ (η : Y) (hη : η ∈ V)
          (hφ : (Y.presheaf.germ V η hη).hom.comp (sectionComplexHom pY V) =
            stalkComplexHom pY η),
          IsExceptionalDivisor π η →
          dFormsMap d (sectionComplexHom pY V) (stalkComplexHom pY η)
              (Y.presheaf.germ V η hη).hom hφ (hω.affineEquiv V hV s) ∈
            (IsLocalRing.maximalIdeal (Y.presheaf.stalk η) ^
                (-Int.floor (-a η)).toNat) •
              (⊤ : Submodule (Y.presheaf.stalk η)
                (DForms d (Y.presheaf.stalk η) (stalkComplexHom pY η)))

/-- Does `im(π^* π_* ω_Y ⟶ ω_Y) = ω_Y(⌊-∑ a_i E_i⌋)` hold for every resolution of
singularities `π : Y ⟶ X` of a klt complex algebraic variety `X`? -/
theorem main :
    ∀ (d : ℕ) (X : Scheme.{0}) (pX : X ⟶ complexBase)
      (Y : Scheme.{0}) (pY : Y ⟶ complexBase) (π : Y ⟶ X)
      (ω : Y.Modules) (hω : CanonicalSheafData d Y pY ω)
      (a : Y → ℚ) (S : Subobject ω),
      IsKlt d X pX →
      IsResolutionOfSingularities d X pX Y pY π →
      (∀ η : Y, IsExceptionalDivisor π η → IsDiscrepancy d pX pY π η (a η)) →
      IsFloorDiscrepancyTwist d pY π ω hω a S →
      pushPullSubobject π ω = S := by
  sorry

end OMA.S_mo_496396
