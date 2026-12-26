import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Integral
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.Data.Complex.Basic
import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic

/-!
# Embedded Normalization by Smooth Curve Blow-ups (MathOverflow 355037)

Formalizes the question of MathOverflow 355037: given an irreducible surface `S` inside a
smooth 3-dimensional variety `X` over `ℂ`, can an embedded normalization of `S` (i.e., a
strict transform `S' ⊆ X'` which is normal and finite/integral over `S`) always be obtained
by a finite composition of blow-ups of smooth curves in `X`?
-/

open CategoryTheory AlgebraicGeometry

namespace OMA.S_mo_355037

/-- The base scheme `Spec ℂ`. -/
noncomputable abbrev SpecC : Scheme.{0} := Spec (CommRingCat.of ℂ)

/-- The inverse image ideal sheaf `g⁻¹ I · 𝒪_T` of a quasi-coherent ideal sheaf `I` on `X`
along a morphism `g : T ⟶ X` is an effective Cartier divisor (locally principal, generated
by a non-zerodivisor). -/
def PullbackIsCartier {T X : Scheme.{0}} (g : T ⟶ X) (I : X.IdealSheafData) : Prop :=
  ∀ t : T, ∃ (U : X.affineOpens) (W : T.affineOpens) (_ : t ∈ W.1) (h : W.1 ≤ g ⁻¹ᵁ U.1)
    (e : Γ(T, W.1)),
    e ∈ nonZeroDivisors Γ(T, W.1) ∧ Ideal.map (g.appLE U.1 W.1 h).hom (I.ideal U) = Ideal.span {e}

/-- `π : X' ⟶ X` is the blow-up of `X` along the closed subscheme cut out by `I`: it is
proper, pulls back `I` to an effective Cartier divisor, and is terminal with this property
(universal property of blowing up). -/
structure IsBlowupAlong {X' X : Scheme.{0}} (π : X' ⟶ X) (I : X.IdealSheafData) : Prop where
  proper : IsProper π
  cartier : PullbackIsCartier π I
  universal : ∀ {T : Scheme.{0}} (g : T ⟶ X), PullbackIsCartier g I →
    ∃! h : T ⟶ X', h ≫ π = g

/-- `iS' : S' ⟶ X'` is the strict transform of the closed subscheme `iS : S ⟶ X` under the
blow-up `π : X' ⟶ X` along `I`, with induced morphism `f : S' ⟶ S`: it is a reduced closed
subscheme of `X'` whose underlying closed subset is the Zariski closure of `π⁻¹(S \ V(I))`. -/
structure IsStrictTransform {X' X S S' : Scheme.{0}} (π : X' ⟶ X) (I : X.IdealSheafData)
    (iS : S ⟶ X) (iS' : S' ⟶ X') (f : S' ⟶ S) : Prop where
  closedImmersion : IsClosedImmersion iS'
  reduced : IsReduced S'
  comm : f ≫ iS = iS' ≫ π
  range_eq : Set.range iS'.base = closure (π.base ⁻¹' (Set.range iS.base \ (I.support : Set X)))

/-- A finite sequence of blow-ups along smooth curves (closed subschemes smooth of relative
dimension `1` over `ℂ`), tracking the ambient morphism `X' ⟶ X`, the strict transform
`S' ⟶ X'`, and the induced morphism `S' ⟶ S`. -/
inductive SmoothCurveBlowupChain {X : Scheme.{0}} (sX : X ⟶ SpecC)
    {S : Scheme.{0}} (iS : S ⟶ X) :
    ∀ {X' S' : Scheme.{0}}, (X' ⟶ X) → (S' ⟶ X') → (S' ⟶ S) → Prop
  | refl : SmoothCurveBlowupChain sX iS (𝟙 X) iS (𝟙 S)
  | step {X₁ X₂ S₁ S₂ D : Scheme.{0}}
      {π_prev : X₁ ⟶ X} {iS₁ : S₁ ⟶ X₁} {f_prev : S₁ ⟶ S}
      (hprev : SmoothCurveBlowupChain sX iS π_prev iS₁ f_prev)
      (iD : D ⟶ X₁) [IsClosedImmersion iD] [SmoothOfRelativeDimension 1 (iD ≫ π_prev ≫ sX)]
      (π : X₂ ⟶ X₁) (hbl : IsBlowupAlong π iD.ker)
      (iS₂ : S₂ ⟶ X₂) (f : S₂ ⟶ S₁) (hst : IsStrictTransform π iD.ker iS₁ iS₂ f) :
      SmoothCurveBlowupChain sX iS (π ≫ π_prev) iS₂ (f ≫ f_prev)

/-- A scheme is normal if every stalk of its structure sheaf is an integrally closed domain. -/
def IsNormalScheme (S : Scheme.{0}) : Prop :=
  ∀ x : S, ∃ _ : IsDomain (S.presheaf.stalk x), IsIntegrallyClosed (S.presheaf.stalk x)

/-- Affirmative statement of MathOverflow 355037: every irreducible surface `S` in a smooth
3-dimensional variety `X` over `ℂ` has an embedded normalization obtained by a finite
composition of blow-ups of smooth curves in `X`. -/
theorem main :
    ∀ (X : Scheme.{0}) (sX : X ⟶ SpecC)
      [IsIntegral X] [IsSeparated sX] [QuasiCompact sX] [SmoothOfRelativeDimension 3 sX]
      (S : Scheme.{0}) (iS : S ⟶ X) [IsClosedImmersion iS] [IsIntegral S]
      (_hsurf : ∃ (U : S.Opens), Nonempty U ∧ SmoothOfRelativeDimension 2 (U.ι ≫ iS ≫ sX)),
      ∃ (X' S' : Scheme.{0}) (π : X' ⟶ X) (iS' : S' ⟶ X') (f : S' ⟶ S),
        SmoothCurveBlowupChain sX iS π iS' f ∧ IsIntegralHom f ∧ IsNormalScheme S' := by
  sorry

end OMA.S_mo_355037
