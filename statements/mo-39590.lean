import Mathlib.Algebra.Category.Grp.AB
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Etale
import Mathlib.AlgebraicGeometry.Morphisms.Smooth
import Mathlib.AlgebraicGeometry.OrderOfVanishing
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Basic
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.HasExt
import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
import Mathlib.Data.Complex.Basic
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.RingTheory.Kaehler.Basic
import Mathlib.RingTheory.MvPolynomial.Homogeneous
import Mathlib.Topology.Sheaves.Abelian

/-!
# Vanishing theorem for sheaves of logarithmic forms

* **Source:** https://mathoverflow.net/questions/39590 (asked by Martin Weimann)

Let `X = 𝔸² ∪ B` be a smooth complex projective completion of the affine plane `𝔸²` with boundary
`B` a simple normal crossing divisor with rational components, and let `C` be a big and nef Cartier
divisor of `X`. Does the cohomology group `H¹(X, Ω¹_X(log B) ⊗ 𝒪_X(-C))` always vanish?
-/

namespace OMA.S_mo_39590

open AlgebraicGeometry CategoryTheory TopologicalSpace Opposite

/-- The base scheme `Spec ℂ`. -/
noncomputable abbrev baseC : Scheme.{0} :=
  Spec (CommRingCat.of ℂ)

/-- The complex affine plane `𝔸²_ℂ = Spec ℂ[x₀, x₁]` with its structure morphism to `Spec ℂ`. -/
noncomputable abbrev affinePlane : Scheme.{0} :=
  Spec (CommRingCat.of (MvPolynomial (Fin 2) ℂ))

/-- Canonical structure morphism `𝔸²_ℂ ⟶ Spec ℂ`. -/
noncomputable def affinePlaneToC : affinePlane ⟶ baseC :=
  Spec.map (CommRingCat.ofHom (algebraMap ℂ (MvPolynomial (Fin 2) ℂ)))

/-- Standard homogeneous grading on `ℂ[T₀, ..., T_N]`. -/
noncomputable abbrev projGrading (N : ℕ) :
    ℕ → Submodule ℂ (MvPolynomial (Fin (N + 1)) ℂ) :=
  MvPolynomial.homogeneousSubmodule (Fin (N + 1)) ℂ

/-- Standard homogeneous `ℂ`-algebra grading instance on `ℂ[T₀, ..., T_N]`. -/
noncomputable instance instProjGradedAlgebra (N : ℕ) : GradedAlgebra (projGrading N) :=
  MvPolynomial.gradedAlgebra

/-- Complex projective `N`-space `ℙ^N_ℂ = Proj ℂ[T₀, ..., T_N]`. -/
noncomputable def projectiveSpace (N : ℕ) : Scheme.{0} :=
  Proj (projGrading N)

/-- Canonical structure morphism `ℙ^N_ℂ ⟶ Spec ℂ`. -/
noncomputable def projectiveSpaceToC (N : ℕ) : projectiveSpace N ⟶ baseC :=
  Proj.toSpecZero (projGrading N) ≫
    Spec.map (CommRingCat.ofHom (algebraMap ℂ (projGrading N 0)))

/-- The complex projective line `ℙ¹_ℂ`. -/
noncomputable abbrev projectiveLine : Scheme.{0} :=
  projectiveSpace 1

/-- Canonical structure morphism `ℙ¹_ℂ ⟶ Spec ℂ`. -/
noncomputable abbrev projectiveLineToC : projectiveLine ⟶ baseC :=
  projectiveSpaceToC 1

/-- A scheme `(X, π)` over `Spec ℂ` is projective over `ℂ` if it admits a closed immersion over
`Spec ℂ` into `ℙ^N_ℂ` for some `N : ℕ`. -/
def IsProjectiveOverC (X : Scheme.{0}) (π : X ⟶ baseC) : Prop :=
  ∃ (N : ℕ) (ι : X ⟶ projectiveSpace N),
    IsClosedImmersion ι ∧ ι ≫ projectiveSpaceToC N = π

/-- A smooth complex projective surface (connected, hence integral). -/
def IsSmoothProjectiveSurface (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ baseC) : Prop :=
  IsProjectiveOverC X π ∧ SmoothOfRelativeDimension 2 π

/-- A smooth complex projective curve (connected, hence integral). -/
def IsSmoothProjectiveCurve (Γ : Scheme.{0}) [IsIntegral Γ] (πΓ : Γ ⟶ baseC) : Prop :=
  IsProjectiveOverC Γ πΓ ∧ SmoothOfRelativeDimension 1 πΓ

/-- Structural `ℂ`-algebra homomorphism `ℂ →+* Γ(X, U)` for an open `U` of a `ℂ`-scheme `X`. -/
noncomputable def openScalarHom (X : Scheme.{0}) (π : X ⟶ baseC) (U : X.Opens) :
    ℂ →+* Γ(X, U) :=
  ((X.presheaf.map (homOfLE (le_top : U ≤ ⊤)).op).hom.comp π.appTop.hom).comp
    (Scheme.ΓSpecIso (CommRingCat.of ℂ)).inv.hom

/-- Coordinate morphism `U ⟶ 𝔸²_ℂ` determined by two regular functions `z₁, z₂ ∈ Γ(X, U)`. -/
noncomputable def coordMorphism (X : Scheme.{0}) (π : X ⟶ baseC) (U : X.Opens)
    (z₁ z₂ : Γ(X, U)) : U.toScheme ⟶ affinePlane :=
  U.toScheme.toSpecΓ ≫
    Spec.map (CommRingCat.ofHom
      (U.topIso.inv.hom.comp
        (MvPolynomial.eval₂Hom (openScalarHom X π U) (Fin.cases z₁ (fun _ => z₂)))))

/-- A closed subscheme `ι : Z ⟶ X` is disjoint from an open `U`. -/
def ComponentDisjoint {X Z : Scheme.{0}} (ι : Z ⟶ X) (U : X.Opens) : Prop :=
  Set.range ι.base ∩ (U : Set X) = ∅

/-- A closed subscheme `ι : Z ⟶ X` is scheme-theoretically cut out on an affine open `U` by a
single regular function `z ∈ Γ(X, U)`. -/
def ComponentCutOutBy {X Z : Scheme.{0}} (ι : Z ⟶ X) (U : X.Opens) (z : Γ(X, U)) : Prop :=
  RingHom.ker (ι.app U).hom = Ideal.span {z}

/-- Local branching type of a simple normal crossing divisor on an affine étale chart `(U, z₁, z₂)`
of a smooth surface: `0`, `1` (cut out by `z₁ = 0`), or `2` transverse branches (cut out by
`z₁ = 0` and `z₂ = 0`). -/
inductive SNCChartType {X : Scheme.{0}} {I : Type} {B : I → Scheme.{0}}
    (ι : ∀ i : I, B i ⟶ X) (U : X.Opens) (z₁ z₂ : Γ(X, U)) : Type
  | zero (hdisj : ∀ i : I, ComponentDisjoint (ι i) U)
  | one (i : I) (hcut : ComponentCutOutBy (ι i) U z₁)
      (hdisj : ∀ j : I, j ≠ i → ComponentDisjoint (ι j) U)
  | two (i j : I) (hne : i ≠ j)
      (hcut₁ : ComponentCutOutBy (ι i) U z₁)
      (hcut₂ : ComponentCutOutBy (ι j) U z₂)
      (hdisj : ∀ k : I, k ≠ i → k ≠ j → ComponentDisjoint (ι k) U)

/-- A reduced simple normal crossing divisor `B = ∑ᵢ Bᵢ` on a smooth complex surface `X` whose
irreducible components `Bᵢ` are smooth rational curves (`Bᵢ ≅ ℙ¹_ℂ` over `Spec ℂ`). -/
structure RationalSNCBoundary (X : Scheme.{0}) (π : X ⟶ baseC) where
  Idx : Type
  fintypeIdx : Fintype Idx
  comp : Idx → Scheme.{0}
  ι : ∀ i : Idx, comp i ⟶ X
  closedImm : ∀ i : Idx, IsClosedImmersion (ι i)
  rational : ∀ i : Idx, ∃ e : comp i ≅ projectiveLine,
    e.hom ≫ projectiveLineToC = ι i ≫ π
  distinct : ∀ i j : Idx, i ≠ j → Set.range (ι i).base ≠ Set.range (ι j).base
  snc : ∀ x : X, ∃ (U : X.Opens) (z₁ z₂ : Γ(X, U)),
    x ∈ U ∧ IsAffineOpen U ∧ Etale (coordMorphism X π U z₁ z₂) ∧
      Nonempty (SNCChartType ι U z₁ z₂)

/-- The complement `X \ B` of the support of `B` is isomorphic to `𝔸²_ℂ` over `Spec ℂ`. -/
def IsAffinePlaneComplement {X : Scheme.{0}} {π : X ⟶ baseC}
    (B : RationalSNCBoundary X π) : Prop :=
  ∃ (U : X.Opens) (e : U.toScheme ≅ affinePlane),
    (U : Set X) = (⋃ i : B.Idx, Set.range (B.ι i).base)ᶜ ∧
      e.hom ≫ affinePlaneToC = U.ι ≫ π

/-- A Cartier divisor on an integral scheme `X`, given by an open cover `{U a}` and nonzero
rational local defining equations `f a ∈ K(X)ˣ` with `f a / f b ∈ Γ(X, U a ⊓ U b)ˣ`. -/
structure CartierDivisor (X : Scheme.{0}) [IsIntegral X] where
  Idx : Type
  U : Idx → X.Opens
  nonempty : ∀ a : Idx, Nonempty (U a)
  covers : ∀ x : X, ∃ a : Idx, x ∈ U a
  f : Idx → (X.functionField)ˣ
  compat : ∀ (a b : Idx) (hab : Nonempty ↥(U a ⊓ U b)),
    ∃ u : (Γ(X, U a ⊓ U b))ˣ,
      @Scheme.germToFunctionField X _ (U a ⊓ U b) hab u.val = (f a).val / (f b).val

/-- Canonical `ℂ`-algebra structure on the function field `K(X)` of an integral `ℂ`-scheme `X`. -/
noncomputable abbrev functionFieldAlgebra (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ baseC) :
    Algebra ℂ X.functionField :=
  let htop : Nonempty ↥(⊤ : X.Opens) :=
    ⟨⟨(inferInstance : Nonempty X).some, trivial⟩⟩
  ((@Scheme.germToFunctionField X _ ⊤ htop).hom.comp (openScalarHom X π ⊤)).toAlgebra

/-- The `ℂ`-vector space `H⁰(X, 𝒪_X(m C))` of global sections of `𝒪_X(m C)` inside `K(X)`. -/
noncomputable def divisorSectionSpace (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ baseC)
    (C : CartierDivisor X) (m : ℤ) :
    @Submodule ℂ X.functionField _ _ (functionFieldAlgebra X π).toModule :=
  let _ : Algebra ℂ X.functionField := functionFieldAlgebra X π
  have htop : Nonempty ↥(⊤ : X.Opens) :=
    ⟨⟨(inferInstance : Nonempty X).some, trivial⟩⟩
  { carrier := {g : X.functionField |
      ∀ (x : X) (a : C.Idx), x ∈ C.U a →
        ∃ (V : X.Opens) (hx : x ∈ V) (r : Γ(X, V)),
          @Scheme.germToFunctionField X _ V ⟨⟨x, hx⟩⟩ r = g * ((C.f a) ^ m).val}
    zero_mem' := fun _ _ _ =>
      ⟨⊤, trivial, 0,
        (map_zero (@Scheme.germToFunctionField X _ ⊤ htop).hom).trans (zero_mul _).symm⟩
    add_mem' := fun {g₁ g₂} h₁ h₂ x a ha =>
      let ⟨V₁, hx₁, r₁, hr₁⟩ := h₁ x a ha
      let ⟨V₂, hx₂, r₂, hr₂⟩ := h₂ x a ha
      have hx : x ∈ V₁ ⊓ V₂ := ⟨hx₁, hx₂⟩
      have hne : Nonempty ↥(V₁ ⊓ V₂) := ⟨⟨x, hx⟩⟩
      ⟨V₁ ⊓ V₂, hx,
        X.presheaf.map (homOfLE inf_le_left).op r₁ +
          X.presheaf.map (homOfLE inf_le_right).op r₂,
        ((map_add (@Scheme.germToFunctionField X _ (V₁ ⊓ V₂) hne).hom _ _).trans
          (congrArg₂ (· + ·)
            ((X.presheaf.germ_res_apply (homOfLE inf_le_left)
              (genericPoint X)
              (((genericPoint_spec X).mem_open_set_iff (V₁ ⊓ V₂).isOpen).mpr
                ⟨x, trivial, hx⟩) r₁).trans hr₁)
            ((X.presheaf.germ_res_apply (homOfLE inf_le_right)
              (genericPoint X)
              (((genericPoint_spec X).mem_open_set_iff (V₁ ⊓ V₂).isOpen).mpr
                ⟨x, trivial, hx⟩) r₂).trans hr₂))).trans
          (add_mul g₁ g₂ _).symm⟩
    smul_mem' := fun c {g} hg x a ha =>
      let ⟨V, hx, r, hr⟩ := hg x a ha
      have hne : Nonempty V := ⟨⟨x, hx⟩⟩
      ⟨V, hx, X.presheaf.map (homOfLE (le_top : V ≤ ⊤)).op (openScalarHom X π ⊤ c) * r,
        ((map_mul (@Scheme.germToFunctionField X _ V hne).hom _ _).trans
          (congrArg₂ (· * ·)
            (X.presheaf.germ_res_apply (homOfLE (le_top : V ≤ ⊤))
              (genericPoint X)
              (((genericPoint_spec X).mem_open_set_iff V.isOpen).mpr ⟨x, trivial, hx⟩)
              (openScalarHom X π ⊤ c))
            hr)).trans
          (mul_assoc _ g _).symm⟩ }

/-- A Cartier divisor `C` on an integral complex surface `X` is big if `h⁰(X, 𝒪_X(m C)) ≥ c · m²`
for some constant `c > 0` and all sufficiently large `m : ℕ`. -/
def IsBig (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ baseC) (C : CartierDivisor X) : Prop :=
  let _ : Algebra ℂ X.functionField := functionFieldAlgebra X π
  ∃ c : ℝ, 0 < c ∧ ∃ m₀ : ℕ, ∀ m : ℕ, m₀ ≤ m →
    Module.Finite ℂ (divisorSectionSpace X π C (m : ℤ)) ∧
      c * (m : ℝ) ^ 2 ≤ (Module.finrank ℂ (divisorSectionSpace X π C (m : ℤ)) : ℝ)

/-- Multiplicity at a point `p ∈ Γ` of the pulled-back invertible sheaf `ν* 𝒪_X(C)` relative to a
reference chart `a₀` meeting `ν(Γ)`: choosing any chart `U a` containing `ν(p)`, pull back the
transition unit `f a / f a₀ ∈ Γ(X, U a ⊓ U a₀)ˣ` to `ν⁻¹(U a ⊓ U a₀)` and take its order of
vanishing at `p`. -/
noncomputable def pullbackMultiplicity {X Γ : Scheme.{0}} [IsIntegral X] [IsIntegral Γ]
    [IsLocallyNoetherian Γ] (C : CartierDivisor X) (ν : Γ ⟶ X) (a₀ : C.Idx)
    (ha₀ : Nonempty ↥((Opens.map ν.base).obj (C.U a₀))) (p : Γ) : ℤ :=
  let a : C.Idx := Classical.choose (C.covers (ν.base p))
  have hpa : p ∈ (Opens.map ν.base).obj (C.U a) := Classical.choose_spec (C.covers (ν.base p))
  let Va : Γ.Opens := (Opens.map ν.base).obj (C.U a)
  let V₀ : Γ.Opens := (Opens.map ν.base).obj (C.U a₀)
  have hneV : Nonempty ↥(Va ⊓ V₀) :=
    let ⟨z, _, hz⟩ := PreirreducibleSpace.isPreirreducible_univ (Va : Set Γ) (V₀ : Set Γ)
      Va.isOpen V₀.isOpen ⟨p, trivial, hpa⟩ (let ⟨q, hq⟩ := ha₀; ⟨q, trivial, hq⟩)
    ⟨⟨z, hz⟩⟩
  have hneU : Nonempty ↥(C.U a ⊓ C.U a₀) :=
    let ⟨q, hq⟩ := hneV; ⟨⟨ν.base q, hq⟩⟩
  let u : (Γ(X, C.U a ⊓ C.U a₀))ˣ := Classical.choose (C.compat a a₀ hneU)
  Scheme.ord (@Scheme.germToFunctionField Γ _ (Va ⊓ V₀) hneV ((ν.app (C.U a ⊓ C.U a₀)) u.val)) p

/-- A Cartier divisor `C` on `X` is nef if `deg_Γ(ν* 𝒪_X(C)) ≥ 0` for every smooth complex
projective curve `Γ` and every `ℂ`-morphism `ν : Γ ⟶ X`. -/
def IsNef (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ baseC) (C : CartierDivisor X) : Prop :=
  ∀ (Γ : Scheme.{0}) [IsIntegral Γ] [IsLocallyNoetherian Γ] (πΓ : Γ ⟶ baseC),
    IsSmoothProjectiveCurve Γ πΓ →
    ∀ (ν : Γ ⟶ X), ν ≫ π = πΓ →
    ∀ (a₀ : C.Idx) (ha₀ : Nonempty ↥((Opens.map ν.base).obj (C.U a₀))),
      (Function.support (pullbackMultiplicity C ν a₀ ha₀)).Finite ∧
        0 ≤ ∑ᶠ p : Γ, pullbackMultiplicity C ν a₀ ha₀ p

/-- Rational Kähler `1`-forms `Ω¹_{K(X)/ℂ}` on an integral `ℂ`-scheme `X`. -/
noncomputable abbrev RatOneForms (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ baseC) : Type :=
  @KaehlerDifferential ℂ X.functionField _ _ (functionFieldAlgebra X π)

/-- Universal `ℂ`-linear differential `d : K(X) → Ω¹_{K(X)/ℂ}`. -/
noncomputable def ratDiff (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ baseC)
    (g : X.functionField) : RatOneForms X π :=
  let _ : Algebra ℂ X.functionField := functionFieldAlgebra X π
  KaehlerDifferential.D ℂ X.functionField g

/-- A rational `1`-form `ω ∈ Ω¹_{K(X)/ℂ}` is generated on an affine SNC chart `(U, z₁, z₂)` by
the standard local basis of `Ω¹_X(log B)`: `{dz₁, dz₂}`, `{dz₁/z₁, dz₂}`, or `{dz₁/z₁, dz₂/z₂}`
according as `0`, `1`, or `2` components of `B` meet `U`. -/
def SNCChartType.GeneratesLogForm {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ baseC}
    {I : Type} {B : I → Scheme.{0}} {ι : ∀ i : I, B i ⟶ X}
    {U : X.Opens} (hU : Nonempty U) {z₁ z₂ : Γ(X, U)}
    (ct : SNCChartType ι U z₁ z₂) (ω : RatOneForms X π) : Prop :=
  let _ : Algebra ℂ X.functionField := functionFieldAlgebra X π
  let toK : Γ(X, U) → X.functionField := fun r => @Scheme.germToFunctionField X _ U hU r
  ∃ a₁ a₂ : Γ(X, U),
    match ct with
    | .zero _ =>
        ω = toK a₁ • ratDiff X π (toK z₁) + toK a₂ • ratDiff X π (toK z₂)
    | .one _ _ _ =>
        ω = (toK a₁ * (toK z₁)⁻¹) • ratDiff X π (toK z₁) + toK a₂ • ratDiff X π (toK z₂)
    | .two _ _ _ _ _ _ =>
        ω = (toK a₁ * (toK z₁)⁻¹) • ratDiff X π (toK z₁) +
            (toK a₂ * (toK z₂)⁻¹) • ratDiff X π (toK z₂)

/-- Stalk `Ω¹_X(log B)_x ⊆ Ω¹_{K(X)/ℂ}` of the sheaf of algebraic `1`-forms with logarithmic
poles along `B` at a point `x ∈ X`. -/
noncomputable def logOneFormStalk {X : Scheme.{0}} [IsIntegral X] {π : X ⟶ baseC}
    (B : RationalSNCBoundary X π) (x : X) :
    let _ : Algebra ℂ X.functionField := functionFieldAlgebra X π
    AddSubgroup (RatOneForms X π) :=
  let _ : Algebra ℂ X.functionField := functionFieldAlgebra X π
  AddSubgroup.closure
    {ω : RatOneForms X π |
      ∃ (U : X.Opens) (hx : x ∈ U) (z₁ z₂ : Γ(X, U)) (ct : SNCChartType B.ι U z₁ z₂),
        IsAffineOpen U ∧ Etale (coordMorphism X π U z₁ z₂) ∧
          ct.GeneratesLogForm ⟨⟨x, hx⟩⟩ ω}

/-- Section group `Γ(W, Ω¹_X(log B) ⊗ 𝒪_X(-C))` on a Zariski open `W ⊆ X` (zero on `⊥`, and the
subgroup of rational `1`-forms `ω ∈ Ω¹_{K(X)/ℂ}` with `(f a)⁻¹ • ω ∈ Ω¹_X(log B)_x` for all
`x ∈ W ∩ U a` when `W` is nonempty). -/
noncomputable def twistedLogOneFormSubgroup (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ baseC)
    (B : RationalSNCBoundary X π) (C : CartierDivisor X) (W : X.Opens) :
    let _ : Algebra ℂ X.functionField := functionFieldAlgebra X π
    AddSubgroup (PLift (Nonempty W) → RatOneForms X π) :=
  let _ : Algebra ℂ X.functionField := functionFieldAlgebra X π
  { carrier := {s | ∀ (hW : Nonempty W) (x : X), x ∈ W → ∀ a : C.Idx, x ∈ C.U a →
      ((C.f a).inv : X.functionField) • s ⟨hW⟩ ∈ logOneFormStalk B x}
    zero_mem' := fun _ x _ a _ =>
      (smul_zero (A := RatOneForms X π) ((C.f a).inv : X.functionField)).symm ▸
        (logOneFormStalk B x).zero_mem
    add_mem' := fun {s₁ s₂} h₁ h₂ hW x hx a ha =>
      (smul_add ((C.f a).inv : X.functionField) (s₁ ⟨hW⟩) (s₂ ⟨hW⟩)).symm ▸
        (logOneFormStalk B x).add_mem (h₁ hW x hx a ha) (h₂ hW x hx a ha)
    neg_mem' := fun {s} h hW x hx a ha =>
      (smul_neg ((C.f a).inv : X.functionField) (s ⟨hW⟩)).symm ▸
        (logOneFormStalk B x).neg_mem (h hW x hx a ha) }

/-- Presheaf of abelian groups underlying `Ω¹_X(log B) ⊗ 𝒪_X(-C)`. -/
noncomputable def twistedLogOneFormPresheaf (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ baseC)
    (B : RationalSNCBoundary X π) (C : CartierDivisor X) :
    TopCat.Presheaf AddCommGrpCat.{0} X.toTopCat :=
  let _ : Algebra ℂ X.functionField := functionFieldAlgebra X π
  { obj := fun W => AddCommGrpCat.of (twistedLogOneFormSubgroup X π B C W.unop)
    map := fun f => AddCommGrpCat.ofHom
      { toFun := fun s =>
          ⟨fun h₂ => s.val ⟨h₂.down.map (Set.inclusion (leOfHom f.unop))⟩,
            fun _ x hx a ha => s.property _ x (leOfHom f.unop hx) a ha⟩
        map_zero' := rfl
        map_add' := fun _ _ => rfl }
    map_id := fun _ => rfl
    map_comp := fun _ _ => rfl }

/-- The Zariski abelian sheaf `Ω¹_X(log B) ⊗ 𝒪_X(-C)` on `X`. -/
noncomputable def twistedLogOneFormSheaf (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ baseC)
    (B : RationalSNCBoundary X π) (C : CartierDivisor X) :
    CategoryTheory.Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0} :=
  let _ : Algebra ℂ X.functionField := functionFieldAlgebra X π
  { obj := twistedLogOneFormPresheaf X π B C
    property :=
      (TopCat.Presheaf.isSheaf_iff_isSheafUniqueGluing
        (twistedLogOneFormPresheaf X π B C)).mpr fun ι U sf hsf =>
        let sfSub : ∀ i : ι, twistedLogOneFormSubgroup X π B C (U i) := sf
        let compat : ∀ (i j : ι) (hi : Nonempty (U i)) (hj : Nonempty (U j)),
            (sfSub i).val ⟨hi⟩ = (sfSub j).val ⟨hj⟩ := fun i j hi hj =>
          have hij : Nonempty ↥(U i ⊓ U j) :=
            let ⟨xi, hxi⟩ := hi
            let ⟨xj, hxj⟩ := hj
            let ⟨z, _, hz⟩ := @PreirreducibleSpace.isPreirreducible_univ X _ _
              (U i).carrier (U j).carrier
              (U i).isOpen (U j).isOpen ⟨xi, trivial, hxi⟩ ⟨xj, trivial, hxj⟩
            ⟨⟨z, hz⟩⟩
          have heq :
              (⟨fun h => (sfSub i).val ⟨h.down.map (Set.inclusion inf_le_left)⟩,
                fun _ x hx a ha => (sfSub i).property _ x hx.1 a ha⟩ :
                twistedLogOneFormSubgroup X π B C (U i ⊓ U j)) =
              ⟨fun h => (sfSub j).val ⟨h.down.map (Set.inclusion inf_le_right)⟩,
                fun _ x hx a ha => (sfSub j).property _ x hx.2 a ha⟩ := hsf i j
          congrFun (congrArg Subtype.val heq) ⟨hij⟩
        let pickIdx : ∀ _ : Nonempty ↥(iSup U), ι := fun hW =>
          Classical.choose (Opens.mem_iSup.mp hW.some.property)
        let pickNonempty : ∀ hW : Nonempty ↥(iSup U), Nonempty (U (pickIdx hW)) := fun hW =>
          ⟨⟨hW.some.val, Classical.choose_spec (Opens.mem_iSup.mp hW.some.property)⟩⟩
        let glued : twistedLogOneFormSubgroup X π B C (iSup U) :=
          ⟨fun hW => (sfSub (pickIdx hW.down)).val ⟨pickNonempty hW.down⟩,
            fun hW x hx a ha =>
              let ⟨i, hxi⟩ := Opens.mem_iSup.mp hx
              have hval : (sfSub (pickIdx hW)).val ⟨pickNonempty hW⟩ =
                  (sfSub i).val ⟨⟨⟨x, hxi⟩⟩⟩ :=
                compat (pickIdx hW) i (pickNonempty hW) ⟨⟨x, hxi⟩⟩
              (congrArg (((C.f a).inv : X.functionField) • ·) hval).symm ▸
                (sfSub i).property ⟨⟨x, hxi⟩⟩ x hxi a ha⟩
        ⟨glued,
          fun i => Subtype.ext (funext fun hi =>
            compat (pickIdx (hi.down.map (Set.inclusion (le_iSup U i)))) i _ hi.down),
          fun _ hg => Subtype.ext (funext fun hW =>
            congrFun (congrArg Subtype.val (hg (pickIdx hW.down))) ⟨pickNonempty hW.down⟩)⟩ }

/-- Let `X = 𝔸² ∪ B` be a smooth complex projective completion of the affine plane `𝔸²` with
boundary `B` a simple normal crossing divisor with rational components, and let `C` be a big and
nef Cartier divisor of `X`. Does `H¹(X, Ω¹_X(log B) ⊗ 𝒪_X(-C)) = 0` hold? -/
theorem main :
    ∀ (X : Scheme.{0}) [IsIntegral X] (π : X ⟶ baseC),
      IsSmoothProjectiveSurface X π →
      ∀ (B : RationalSNCBoundary X π),
        IsAffinePlaneComplement B →
        ∀ (C : CartierDivisor X),
          IsBig X π C →
          IsNef X π C →
          Subsingleton (CategoryTheory.Sheaf.H (twistedLogOneFormSheaf X π B C) 1) := by
  sorry

end OMA.S_mo_39590
