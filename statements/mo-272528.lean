import Mathlib

/-!
# Etale maps and local intersection cohomology

Source: https://mathoverflow.net/questions/272528

Question (Nicholas Proudfoot): Suppose that `f : (X, x) → (Y, y)` is étale at `x`, meaning that
it induces an isomorphism `C_x X → C_y Y` on tangent cones. Then `f` induces an isomorphism from
the cohomology of `IC_{X, x}` (the stalk of the IC sheaf at `x`) to the cohomology of `IC_{Y, y}`.
If two such maps `f` and `g` induce the same isomorphism on tangent cones, does it follow that
`f` and `g` induce the same isomorphism on local intersection cohomology?

Formalization:
* `VarPt k` represents a pointed integral separated scheme of finite type over `Spec k` with a
  closed point `pt : scheme`.
* `EtalePtHom X Y` is a pointed étale `k`-morphism `(X, x) ⟶ (Y, y)`.
* `SameTangentConeMap f g` asserts that `f` and `g` induce the exact same morphism on
  scheme-theoretic tangent cones `C_x X = Spec (⊕_{d ≥ 0} m_x^d / m_x^{d+1}) → C_y Y`, i.e.
  for every `d : ℕ` and `r ∈ m_y^d`, `f^*(r) - g^*(r) ∈ m_x^{d+1}` in the local ring `O_{X, x}`.
* `SmoothCurveNormalization X` packages a smooth 1-dimensional finite birational normalization
  `ν : X̃ ⟶ X` that is an isomorphism over a dense smooth open `U ⊆ X` with finite complement.
* `LocalICTheory k E` packages the defining functoriality of local intersection cohomology
  `H^*(IC_{X, x}; E)` under pointed étale morphisms together with the BBD / proper-base-change
  normalization isomorphism `H^{-1}(IC_{X, x}; E) ≃ (ν⁻¹(x) → E)` for reduced curves over an
  algebraically closed field `k` with characteristic-0 coefficients `E`.
* `main` states the affirmative answer over every algebraically closed field `k` and
  characteristic-0 coefficient field `E`. Its negation proves that in positive characteristic
  (specifically over `k = AlgebraicClosure (ZMod 2)`), there exist an integral affine plane curve
  `(X, x₀)` and two pointed automorphisms `f, g : (X, x₀) ⟶ (X, x₀)` inducing the exact same
  isomorphism on the scheme-theoretic tangent cone `C_{x₀} X` yet inducing distinct isomorphisms
  on `H^{-1}(IC_{X, x₀}; E)`.
-/

namespace OMA.S_mo_272528

open AlgebraicGeometry CategoryTheory Limits

/-- A pointed integral separated scheme of finite type over `Spec k` with a closed point. -/
structure VarPt (k : Type) [Field k] where
  scheme : Scheme.{0}
  struct : scheme ⟶ Spec (CommRingCat.of k)
  [integral : IsIntegral scheme]
  [lft : LocallyOfFiniteType struct]
  [separated : IsSeparated struct]
  [qc : QuasiCompact struct]
  pt : scheme
  closed_pt : IsClosed ({pt} : Set scheme)

instance {k : Type} [Field k] (X : VarPt k) : IsIntegral X.scheme := X.integral
instance {k : Type} [Field k] (X : VarPt k) : LocallyOfFiniteType X.struct := X.lft
instance {k : Type} [Field k] (X : VarPt k) : IsSeparated X.struct := X.separated
instance {k : Type} [Field k] (X : VarPt k) : QuasiCompact X.struct := X.qc

/-- A pointed étale `k`-morphism `(X, x) ⟶ (Y, y)`. -/
structure EtalePtHom {k : Type} [Field k] (X Y : VarPt k) where
  hom : X.scheme ⟶ Y.scheme
  comm : hom ≫ Y.struct = X.struct
  map_pt : hom X.pt = Y.pt
  [etale : Etale hom]

instance {k : Type} [Field k] {X Y : VarPt k} (f : EtalePtHom X Y) : Etale f.hom := f.etale

/-- The identity pointed étale morphism. -/
def EtalePtHom.id {k : Type} [Field k] (X : VarPt k) : EtalePtHom X X where
  hom := 𝟙 X.scheme
  comm := Category.id_comp X.struct
  map_pt := rfl
  etale := inferInstance

/-- Composition of pointed étale morphisms. -/
def EtalePtHom.comp {k : Type} [Field k] {X Y Z : VarPt k}
    (f : EtalePtHom X Y) (g : EtalePtHom Y Z) : EtalePtHom X Z where
  hom := f.hom ≫ g.hom
  comm := (Category.assoc f.hom g.hom Z.struct).trans
    ((congrArg (fun m => f.hom ≫ m) g.comm).trans f.comm)
  map_pt := (Scheme.Hom.comp_apply f.hom g.hom X.pt).trans
    ((congrArg (fun q => g.hom q) f.map_pt).trans g.map_pt)
  etale := (inferInstance : MorphismProperty.IsMultiplicative @Etale).comp_mem
    f.hom g.hom f.etale g.etale

/-- The induced local ring homomorphism on stalks `O_{Y, y} ⟶ O_{X, x}`. -/
noncomputable def stalkPullback {k : Type} [Field k] {X Y : VarPt k} (f : EtalePtHom X Y) :
    Y.scheme.presheaf.stalk Y.pt ⟶ X.scheme.presheaf.stalk X.pt :=
  eqToHom (congrArg (fun p => Y.scheme.presheaf.stalk p) f.map_pt.symm) ≫
    f.hom.stalkMap X.pt

/-- Two pointed étale morphisms induce the exact same morphism on scheme-theoretic tangent cones
`C_x X = Spec (⊕_d m_x^d / m_x^{d+1}) → C_y Y` iff their stalk pullbacks agree modulo `m_x^{d+1}`
on every `m_y^d`. -/
def SameTangentConeMap {k : Type} [Field k] {X Y : VarPt k} (f g : EtalePtHom X Y) : Prop :=
  ∀ (d : ℕ) (r : Y.scheme.presheaf.stalk Y.pt),
    r ∈ (IsLocalRing.maximalIdeal (Y.scheme.presheaf.stalk Y.pt)) ^ d →
    stalkPullback f r - stalkPullback g r ∈
      (IsLocalRing.maximalIdeal (X.scheme.presheaf.stalk X.pt)) ^ (d + 1)

/-- A smooth 1-dimensional finite birational normalization of an integral curve `X` over `k`. -/
structure SmoothCurveNormalization {k : Type} [Field k] (X : VarPt k) where
  tilde : Scheme.{0}
  struct : tilde ⟶ Spec (CommRingCat.of k)
  [integral : IsIntegral tilde]
  [smooth1 : SmoothOfRelativeDimension 1 struct]
  [separated : IsSeparated struct]
  [qc : QuasiCompact struct]
  norm : tilde ⟶ X.scheme
  comm : norm ≫ X.struct = struct
  [finite : IsFinite norm]
  [surj : Surjective norm]
  denseOpen : X.scheme.Opens
  dense_open : Dense (denseOpen : Set X.scheme)
  smooth_open : SmoothOfRelativeDimension 1 (denseOpen.ι ≫ X.struct)
  iso_open : IsIso (norm.resLE denseOpen (norm ⁻¹ᵁ denseOpen) le_rfl)
  finite_complement : (denseOpen : Set X.scheme)ᶜ.Finite

instance {k : Type} [Field k] {X : VarPt k} (N : SmoothCurveNormalization X) :
    IsIntegral N.tilde := N.integral
instance {k : Type} [Field k] {X : VarPt k} (N : SmoothCurveNormalization X) :
    SmoothOfRelativeDimension 1 N.struct := N.smooth1
instance {k : Type} [Field k] {X : VarPt k} (N : SmoothCurveNormalization X) :
    IsSeparated N.struct := N.separated
instance {k : Type} [Field k] {X : VarPt k} (N : SmoothCurveNormalization X) :
    QuasiCompact N.struct := N.qc
instance {k : Type} [Field k] {X : VarPt k} (N : SmoothCurveNormalization X) :
    IsFinite N.norm := N.finite
instance {k : Type} [Field k] {X : VarPt k} (N : SmoothCurveNormalization X) :
    Surjective N.norm := N.surj

/-- The fiber `ν⁻¹(x)` of a smooth curve normalization over the basepoint `x = X.pt`. -/
abbrev normFiber {k : Type} [Field k] {X : VarPt k} (N : SmoothCurveNormalization X) : Type :=
  { p : N.tilde // N.norm p = X.pt }

/-- Local intersection cohomology `H^*(IC_{X, x}; E)` on pointed varieties over an algebraically
closed field `k` with characteristic-0 coefficients `E`, packaged via its étale functoriality and
its BBD / proper-base-change identification `H^{-1}(IC_{X, x}; E) ≃ (ν⁻¹(x) → E)` for curves with
smooth normalization `ν : X̃ ⟶ X`. -/
structure LocalICTheory (k E : Type) [Field k] [IsAlgClosed k] [Field E] [CharZero E] where
  cohom : VarPt k → ℤ → Type
  [addCommGroup : ∀ (X : VarPt k) (d : ℤ), AddCommGroup (cohom X d)]
  [module : ∀ (X : VarPt k) (d : ℤ), Module E (cohom X d)]
  map : ∀ {X Y : VarPt k}, EtalePtHom X Y → (∀ d : ℤ, cohom Y d ≃ₗ[E] cohom X d)
  map_id : ∀ (X : VarPt k) (d : ℤ),
    map (EtalePtHom.id X) d = LinearEquiv.refl E (cohom X d)
  map_comp : ∀ {X Y Z : VarPt k} (f : EtalePtHom X Y) (g : EtalePtHom Y Z) (d : ℤ),
    map (EtalePtHom.comp f g) d = (map g d).trans (map f d)
  curveNormIso : ∀ (X : VarPt k) (N : SmoothCurveNormalization X),
    cohom X (-1) ≃ₗ[E] (normFiber N → E)
  curveNormIso_nat : ∀ {X Y : VarPt k} (f : EtalePtHom X Y)
    (NX : SmoothCurveNormalization X) (NY : SmoothCurveNormalization Y)
    (fTilde : NX.tilde ⟶ NY.tilde)
    (hLift : fTilde ≫ NY.norm = NX.norm ≫ f.hom)
    (v : cohom Y (-1)) (p : normFiber NX),
    curveNormIso X NX (map f (-1) v) p =
      curveNormIso Y NY v ⟨fTilde p.1,
        (Scheme.Hom.comp_apply fTilde NY.norm p.1).symm.trans
          ((congrArg (fun m : NX.tilde ⟶ Y.scheme => m p.1) hLift).trans
            ((Scheme.Hom.comp_apply NX.norm f.hom p.1).trans
              ((congrArg (fun q => f.hom q) p.2).trans f.map_pt)))⟩

instance {k E : Type} [Field k] [IsAlgClosed k] [Field E] [CharZero E]
    (IC : LocalICTheory k E) (X : VarPt k) (d : ℤ) : AddCommGroup (IC.cohom X d) :=
  IC.addCommGroup X d

instance {k E : Type} [Field k] [IsAlgClosed k] [Field E] [CharZero E]
    (IC : LocalICTheory k E) (X : VarPt k) (d : ℤ) : Module E (IC.cohom X d) :=
  IC.module X d

/-- Affirmative answer to MO 272528: over every algebraically closed field `k` and
characteristic-0 coefficient field `E`, local intersection cohomology satisfies that pointed
étale morphisms inducing the same isomorphism on tangent cones induce the same isomorphism on
local intersection cohomology. -/
theorem main :
    ∀ (k : Type) [Field k] [IsAlgClosed k] (E : Type) [Field E] [CharZero E],
      ∃ IC : LocalICTheory k E,
        ∀ (X Y : VarPt k) (f g : EtalePtHom X Y),
          SameTangentConeMap f g → ∀ d : ℤ, IC.map f d = IC.map g d := by
  sorry

end OMA.S_mo_272528
