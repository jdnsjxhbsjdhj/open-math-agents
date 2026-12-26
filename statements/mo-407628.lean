import Mathlib

/-!
# Regularity of fiber integration between complex analytic spaces

Source: https://mathoverflow.net/questions/407628

Let `f : X → Y` be a flat surjective morphism between reduced complex analytic spaces,
with `Y` locally irreducible (unibranch), `X` pure-dimensional of dimension `m`, and
`Y` pure-dimensional of dimension `n`. For a smooth compactly supported
`(m - n + r, m - n + r)`-form `α` on `X` (`r ≥ 0`), the MathOverflow question asks:

1. Is the push-forward current `f_*[α]` always represented by a form with continuous
   coefficients?
2. If the general case fails, what if we assume that `f` is smooth?

Here we parameterize dimensions as `n = s + r` and `m = s + r + d` (`s, r, d : ℕ`),
so that `d = m - n ≥ 0`, `m - n + r = r + d`, and test forms on `Y` have bidegree
`(n - r, n - r) = (s, s)`. The theorem `main` states the complete resolution of both
questions: the flat-morphism claim fails (even for smooth `X, Y` with `m > n`), while
the smooth-morphism claim holds for all reduced pure-dimensional complex analytic spaces.
-/

namespace OMA.S_mo_407628

open scoped BigOperators
open MeasureTheory

/-- Coefficient tensor of an ambient `(p, q)`-form on `ℂ^N`. -/
abbrev FormCoeff (N p q : ℕ) := (Fin p → Fin N) → (Fin q → Fin N) → ℂ

/-- Skew-symmetry in the `p` holomorphic and `q` antiholomorphic indices. -/
def IsAltForm {N p q : ℕ} (ω : FormCoeff N p q) : Prop :=
  (∀ (σ : Equiv.Perm (Fin p)) I J,
      ω (I ∘ σ) J = (Equiv.Perm.sign σ : ℂ) * ω I J) ∧
  (∀ (τ : Equiv.Perm (Fin q)) I J,
      ω I (J ∘ τ) = (Equiv.Perm.sign τ : ℂ) * ω I J)

/-- `(k, l)` entry of the complex Jacobian matrix of `F : ℂ^M → ℂ^N` at `x`. -/
noncomputable def jacobianEntry {M N : ℕ}
    (F : (Fin M → ℂ) → (Fin N → ℂ)) (x : Fin M → ℂ) (k : Fin N) (l : Fin M) : ℂ :=
  fderiv ℂ F x (Pi.single l 1) k

/-- Pullback of an ambient `(p, q)`-form on `ℂ^N` along a holomorphic map `F : ℂ^M → ℂ^N`. -/
noncomputable def pullbackForm {M N p q : ℕ}
    (F : (Fin M → ℂ) → (Fin N → ℂ)) (ω : (Fin N → ℂ) → FormCoeff N p q) :
    (Fin M → ℂ) → FormCoeff M p q :=
  fun x K L =>
    ∑ I : Fin p → Fin N, ∑ J : Fin q → Fin N,
      ω (F x) I J *
        (∏ a : Fin p, jacobianEntry F x (I a) (K a)) *
        (∏ b : Fin q, starRingEnd ℂ (jacobianEntry F x (J b) (L b)))

/-- Exterior (wedge) product of ambient forms of bidegrees `(p₁, q₁)` and `(p₂, q₂)`. -/
noncomputable def wedgeForm {N p₁ q₁ p₂ q₂ : ℕ}
    (α : FormCoeff N p₁ q₁) (β : FormCoeff N p₂ q₂) :
    FormCoeff N (p₁ + p₂) (q₁ + q₂) :=
  fun I J =>
    (((-1 : ℂ) ^ (q₁ * p₂)) /
        ((p₁.factorial * p₂.factorial * q₁.factorial * q₂.factorial : ℕ) : ℂ)) *
      ∑ σ : Equiv.Perm (Fin (p₁ + p₂)), ∑ τ : Equiv.Perm (Fin (q₁ + q₂)),
        (Equiv.Perm.sign σ : ℂ) * (Equiv.Perm.sign τ : ℂ) *
          α (fun a => I (σ (Fin.castAdd p₂ a))) (fun b => J (τ (Fin.castAdd q₂ b))) *
          β (fun a => I (σ (Fin.natAdd p₁ a))) (fun b => J (τ (Fin.natAdd q₁ b)))

/-- Top-degree coefficient of `α ∧ β` on `ℂ^d` when `p + q = d`. -/
noncomputable def topWedgeCoeff {d p q : ℕ} (h : p + q = d)
    (α : FormCoeff d p p) (β : FormCoeff d q q) : ℂ :=
  wedgeForm α β (Fin.cast h) (Fin.cast h)

/-- Euclidean / Wirtinger `2d`-dimensional volume density (up to `d!`) of a holomorphic map
`g : ℂ^d → ℂ^N` at `z`. -/
noncomputable def wirtingerVolDensity {d N : ℕ}
    (g : (Fin d → ℂ) → (Fin N → ℂ)) (z : Fin d → ℂ) : ℝ :=
  ∑ I : Fin d → Fin N,
    ‖Matrix.det (Matrix.of fun a b => jacobianEntry g z (I a) b)‖ ^ 2

/-- Disjoint Borel decomposition piece for a countable family of open sets. -/
def disjointPiece {α : Type*} (U : ℕ → Set α) (k : ℕ) : Set α :=
  U k \ ⋃ j < k, U j

/-- A reduced complex analytic space of pure complex dimension `d`, specified by:
* a locally compact Hausdorff underlying space,
* a holomorphically compatible atlas of local closed analytic embeddings into open subsets
  of `ℂ^N`, and
* an open dense regular locus `regLocus` equipped with a countable `d`-dimensional complex
  manifold atlas compatible with the local models and satisfying Lelong's finite local
  `2d`-volume property. -/
structure ReducedComplexSpace (d : ℕ) where
  carrier : Type
  top : TopologicalSpace carrier
  t2 : @T2Space carrier top
  locallyCompact : @LocallyCompactSpace carrier top
  /-- Index type for local closed analytic embeddings. -/
  ModelIdx : Type
  modelDim : ModelIdx → ℕ
  modelOpen : ModelIdx → Set carrier
  modelAmb : (i : ModelIdx) → Set (Fin (modelDim i) → ℂ)
  modelEmb : (i : ModelIdx) → carrier → (Fin (modelDim i) → ℂ)
  isOpen_modelOpen : ∀ i, @IsOpen carrier top (modelOpen i)
  isOpen_modelAmb : ∀ i, IsOpen (modelAmb i)
  modelEmb_mapsTo : ∀ i, Set.MapsTo (modelEmb i) (modelOpen i) (modelAmb i)
  modelEmb_injOn : ∀ i, Set.InjOn (modelEmb i) (modelOpen i)
  modelEmb_continuousOn :
    ∀ i, @ContinuousOn carrier (Fin (modelDim i) → ℂ) top _ (modelEmb i) (modelOpen i)
  modelEmb_isOpen_image :
    ∀ i (U : Set carrier), U ⊆ modelOpen i → @IsOpen carrier top U →
      ∃ V, IsOpen V ∧ modelEmb i '' U = V ∩ (modelEmb i '' modelOpen i)
  modelEmb_closed_in_amb :
    ∀ i, ∃ C, IsClosed C ∧ modelEmb i '' modelOpen i = C ∩ modelAmb i
  modelEmb_analytic_zero :
    ∀ i, ∀ w ∈ modelAmb i,
      ∃ V, IsOpen V ∧ w ∈ V ∧ V ⊆ modelAmb i ∧
        ∃ (k : ℕ) (fs : Fin k → (Fin (modelDim i) → ℂ) → ℂ),
          (∀ a, DifferentiableOn ℂ (fs a) V) ∧
          V ∩ (modelEmb i '' modelOpen i) = {z ∈ V | ∀ a, fs a z = 0}
  model_cover : ∀ z : carrier, ∃ i, z ∈ modelOpen i
  model_compat :
    ∀ (i j : ModelIdx) (z : carrier), z ∈ modelOpen i → z ∈ modelOpen j →
      ∃ V, IsOpen V ∧ modelEmb i z ∈ V ∧ V ⊆ modelAmb i ∧
        ∃ Φ : (Fin (modelDim i) → ℂ) → (Fin (modelDim j) → ℂ),
          DifferentiableOn ℂ Φ V ∧ Set.MapsTo Φ V (modelAmb j) ∧
          ∀ x ∈ modelOpen i ∩ modelOpen j, modelEmb i x ∈ V →
            Φ (modelEmb i x) = modelEmb j x
  /-- Open dense regular locus (smooth `d`-dimensional complex manifold). -/
  regLocus : Set carrier
  isOpen_regLocus : @IsOpen carrier top regLocus
  dense_regLocus : @Dense carrier top regLocus
  regChartOpen : ℕ → Set carrier
  regChartTarget : ℕ → Set (Fin d → ℂ)
  regChartMap : ℕ → carrier → (Fin d → ℂ)
  regChartInv : ℕ → (Fin d → ℂ) → carrier
  isOpen_regChartOpen : ∀ k, @IsOpen carrier top (regChartOpen k)
  isOpen_regChartTarget : ∀ k, IsOpen (regChartTarget k)
  regChartOpen_subset : ∀ k, regChartOpen k ⊆ regLocus
  regChart_cover : regLocus ⊆ ⋃ k, regChartOpen k
  regChartMap_mapsTo : ∀ k, Set.MapsTo (regChartMap k) (regChartOpen k) (regChartTarget k)
  regChartInv_mapsTo : ∀ k, Set.MapsTo (regChartInv k) (regChartTarget k) (regChartOpen k)
  regChart_left_inv : ∀ k, ∀ z ∈ regChartOpen k, regChartInv k (regChartMap k z) = z
  regChart_right_inv : ∀ k, ∀ w ∈ regChartTarget k, regChartMap k (regChartInv k w) = w
  regChartMap_continuousOn :
    ∀ k, @ContinuousOn carrier (Fin d → ℂ) top _ (regChartMap k) (regChartOpen k)
  regChartInv_continuousOn :
    ∀ k, @ContinuousOn (Fin d → ℂ) carrier _ top (regChartInv k) (regChartTarget k)
  regChart_holomorphic_transition :
    ∀ k l, DifferentiableOn ℂ (regChartMap l ∘ regChartInv k)
      {w ∈ regChartTarget k | regChartInv k w ∈ regChartOpen l}
  regChart_model_holomorphic :
    ∀ k i, DifferentiableOn ℂ (modelEmb i ∘ regChartInv k)
      {w ∈ regChartTarget k | regChartInv k w ∈ modelOpen i}
  regChart_model_retract :
    ∀ k i (z : carrier), z ∈ regChartOpen k → z ∈ modelOpen i →
      ∃ V, IsOpen V ∧ modelEmb i z ∈ V ∧ V ⊆ modelAmb i ∧
        ∃ Ψ : (Fin (modelDim i) → ℂ) → (Fin d → ℂ),
          DifferentiableOn ℂ Ψ V ∧
          ∀ x ∈ regChartOpen k ∩ modelOpen i, modelEmb i x ∈ V →
            Ψ (modelEmb i x) = regChartMap k x
  /-- Lelong's finite local `2d`-volume property on every local analytic model. -/
  lelong_integrable :
    ∀ (i : ModelIdx) (K : Set (Fin (modelDim i) → ℂ)), IsCompact K → K ⊆ modelAmb i →
      ∀ k, IntegrableOn (wirtingerVolDensity (modelEmb i ∘ regChartInv k))
        (regChartMap k '' (disjointPiece regChartOpen k ∩ modelOpen i ∩ modelEmb i ⁻¹' K))
        volume
  lelong_summable :
    ∀ (i : ModelIdx) (K : Set (Fin (modelDim i) → ℂ)), IsCompact K → K ⊆ modelAmb i →
      Summable (fun k =>
        ∫ w in regChartMap k '' (disjointPiece regChartOpen k ∩ modelOpen i ∩ modelEmb i ⁻¹' K),
          wirtingerVolDensity (modelEmb i ∘ regChartInv k) w)

/-- A function `h : Z.carrier → ℂ` is holomorphic on `U` if it locally extends to a
holomorphic function on the ambient space of every local model chart. -/
def IsHolomorphicOn {d : ℕ} (Z : ReducedComplexSpace d)
    (h : Z.carrier → ℂ) (U : Set Z.carrier) : Prop :=
  ∀ z ∈ U, ∀ (i : Z.ModelIdx), z ∈ Z.modelOpen i →
    ∃ V, IsOpen V ∧ Z.modelEmb i z ∈ V ∧ V ⊆ Z.modelAmb i ∧
      ∃ H : (Fin (Z.modelDim i) → ℂ) → ℂ, DifferentiableOn ℂ H V ∧
        ∀ x ∈ U ∩ Z.modelOpen i, Z.modelEmb i x ∈ V → H (Z.modelEmb i x) = h x

/-- Membership in the holomorphic stalk `𝒪_{Z, z} ⊆ Germ (nhds z) ℂ`. -/
def IsHolomorphicGerm {d : ℕ} (Z : ReducedComplexSpace d) (z : Z.carrier)
    (g : Filter.Germ (@nhds Z.carrier Z.top z) ℂ) : Prop :=
  ∃ h : Z.carrier → ℂ, (h : Filter.Germ (@nhds Z.carrier Z.top z) ℂ) = g ∧
    ∃ U, @IsOpen Z.carrier Z.top U ∧ z ∈ U ∧ IsHolomorphicOn Z h U

/-- A reduced complex analytic space is locally irreducible (unibranch) iff every stalk
`𝒪_{Z, z}` is an integral domain. -/
def IsLocallyIrreducible {d : ℕ} (Z : ReducedComplexSpace d) : Prop :=
  ∀ (z : Z.carrier) (g₁ g₂ : Filter.Germ (@nhds Z.carrier Z.top z) ℂ),
    IsHolomorphicGerm Z z g₁ → IsHolomorphicGerm Z z g₂ →
    g₁ * g₂ = 0 → g₁ = 0 ∨ g₂ = 0

/-- A holomorphic morphism between reduced complex analytic spaces. -/
structure HolomorphicMap {m n : ℕ}
    (X : ReducedComplexSpace m) (Y : ReducedComplexSpace n) where
  toFun : X.carrier → Y.carrier
  continuous_toFun : @Continuous X.carrier Y.carrier X.top Y.top toFun
  holomorphic :
    ∀ (x : X.carrier) (i : X.ModelIdx) (j : Y.ModelIdx),
      x ∈ X.modelOpen i → toFun x ∈ Y.modelOpen j →
      ∃ V, IsOpen V ∧ X.modelEmb i x ∈ V ∧ V ⊆ X.modelAmb i ∧
        ∃ F : (Fin (X.modelDim i) → ℂ) → (Fin (Y.modelDim j) → ℂ),
          DifferentiableOn ℂ F V ∧ Set.MapsTo F V (Y.modelAmb j) ∧
          ∀ x' ∈ X.modelOpen i, toFun x' ∈ Y.modelOpen j → X.modelEmb i x' ∈ V →
            F (X.modelEmb i x') = Y.modelEmb j (toFun x')

/-- Flatness of `f : X → Y`: at every `x ∈ X`, the stalk `𝒪_{X, x}` is a flat module
over `𝒪_{Y, f(x)}` (expressed via Bourbaki's equational criterion, Stacks Project 00HK). -/
def IsFlatMorphism {m n : ℕ} {X : ReducedComplexSpace m} {Y : ReducedComplexSpace n}
    (f : HolomorphicMap X Y) : Prop :=
  ∀ (x : X.carrier) (k : ℕ)
    (r : Fin k → Filter.Germ (@nhds Y.carrier Y.top (f.toFun x)) ℂ)
    (g : Fin k → Filter.Germ (@nhds X.carrier X.top x) ℂ),
    (∀ a, IsHolomorphicGerm Y (f.toFun x) (r a)) →
    (∀ a, IsHolomorphicGerm X x (g a)) →
    (∑ a, (r a).compTendsto f.toFun
      (@Continuous.continuousAt X.carrier Y.carrier X.top Y.top _ _ f.continuous_toFun) * g a = 0) →
    ∃ (l : ℕ)
      (c : Fin k → Fin l → Filter.Germ (@nhds Y.carrier Y.top (f.toFun x)) ℂ)
      (h : Fin l → Filter.Germ (@nhds X.carrier X.top x) ℂ),
      (∀ a b, IsHolomorphicGerm Y (f.toFun x) (c a b)) ∧
      (∀ b, IsHolomorphicGerm X x (h b)) ∧
      (∀ a, g a =
        ∑ b, (c a b).compTendsto f.toFun
          (@Continuous.continuousAt X.carrier Y.carrier X.top Y.top _ _ f.continuous_toFun) *
          h b) ∧
      (∀ b, ∑ a, r a * c a b = 0)

/-- Split `Fin (N + d) → ℂ` into its first `N` and last `d` coordinates. -/
def splitCoords {N d : ℕ} (z : Fin (N + d) → ℂ) : (Fin N → ℂ) × (Fin d → ℂ) :=
  (fun a => z (Fin.castAdd d a), fun b => z (Fin.natAdd N b))

/-- Join `(Fin N → ℂ)` and `(Fin d → ℂ)` into `Fin (N + d) → ℂ`. -/
def joinCoords {N d : ℕ} (y : Fin N → ℂ) (v : Fin d → ℂ) : Fin (N + d) → ℂ :=
  Fin.addCases y v

/-- Smoothness of a morphism `f : X → Y` of relative dimension `d`: locally on `X`, `f` is
biholomorphic over `Y` to the first projection `U × V → U` with `U ⊆ Y` open and
`V ⊆ ℂ^d` open (compatible with both the local analytic models and the regular-locus
manifold atlases). -/
def IsSmoothMorphism {n d : ℕ}
    {X : ReducedComplexSpace (n + d)} {Y : ReducedComplexSpace n}
    (f : HolomorphicMap X Y) : Prop :=
  ∀ x : X.carrier,
    ∃ (W : Set X.carrier) (j : Y.ModelIdx) (U : Set Y.carrier)
      (V : Set (Fin d → ℂ))
      (ψV : X.carrier → (Fin d → ℂ))
      (ψInv : Y.carrier → (Fin d → ℂ) → X.carrier),
      @IsOpen X.carrier X.top W ∧ x ∈ W ∧
      @IsOpen Y.carrier Y.top U ∧ U ⊆ Y.modelOpen j ∧
      IsOpen V ∧
      (∀ x' ∈ W, f.toFun x' ∈ U ∧ ψV x' ∈ V) ∧
      (∀ y ∈ U, ∀ v ∈ V, ψInv y v ∈ W ∧ f.toFun (ψInv y v) = y ∧ ψV (ψInv y v) = v) ∧
      (∀ x' ∈ W, ψInv (f.toFun x') (ψV x') = x') ∧
      @ContinuousOn X.carrier (Fin d → ℂ) X.top _ ψV W ∧
      @ContinuousOn (Y.carrier × (Fin d → ℂ)) X.carrier
        (@instTopologicalSpaceProd Y.carrier (Fin d → ℂ) Y.top _) X.top
        (fun p => ψInv p.1 p.2) (U ×ˢ V) ∧
      (∃ ΩU : Set (Fin (Y.modelDim j) → ℂ),
        IsOpen ΩU ∧ ΩU ⊆ Y.modelAmb j ∧
        Y.modelEmb j '' U = ΩU ∩ (Y.modelEmb j '' Y.modelOpen j)) ∧
      (∀ (i : X.ModelIdx) (x' : X.carrier), x' ∈ W → x' ∈ X.modelOpen i →
        (∃ O₁, IsOpen O₁ ∧ X.modelEmb i x' ∈ O₁ ∧ O₁ ⊆ X.modelAmb i ∧
          ∃ Φ₁ : (Fin (X.modelDim i) → ℂ) → (Fin (Y.modelDim j + d) → ℂ),
            DifferentiableOn ℂ Φ₁ O₁ ∧
            Set.MapsTo Φ₁ O₁ {z | (splitCoords z).1 ∈ Y.modelAmb j ∧ (splitCoords z).2 ∈ V} ∧
            ∀ z ∈ W ∩ X.modelOpen i, X.modelEmb i z ∈ O₁ →
              Φ₁ (X.modelEmb i z) = joinCoords (Y.modelEmb j (f.toFun z)) (ψV z)) ∧
        (∃ O₂, IsOpen O₂ ∧ joinCoords (Y.modelEmb j (f.toFun x')) (ψV x') ∈ O₂ ∧
          O₂ ⊆ {z | (splitCoords z).1 ∈ Y.modelAmb j ∧ (splitCoords z).2 ∈ V} ∧
          ∃ Φ₂ : (Fin (Y.modelDim j + d) → ℂ) → (Fin (X.modelDim i) → ℂ),
            DifferentiableOn ℂ Φ₂ O₂ ∧ Set.MapsTo Φ₂ O₂ (X.modelAmb i) ∧
            ∀ z ∈ W ∩ X.modelOpen i,
              joinCoords (Y.modelEmb j (f.toFun z)) (ψV z) ∈ O₂ →
              Φ₂ (joinCoords (Y.modelEmb j (f.toFun z)) (ψV z)) = X.modelEmb i z)) ∧
      (∀ x' ∈ W, x' ∈ X.regLocus ↔ f.toFun x' ∈ Y.regLocus) ∧
      (∀ (k l : ℕ),
        DifferentiableOn ℂ
          (fun w => joinCoords (Y.regChartMap l (f.toFun (X.regChartInv k w)))
            (ψV (X.regChartInv k w)))
          {w ∈ X.regChartTarget k |
            X.regChartInv k w ∈ W ∧ f.toFun (X.regChartInv k w) ∈ Y.regChartOpen l} ∧
        DifferentiableOn ℂ
          (fun z => X.regChartMap k
            (ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2))
          {z | (splitCoords z).1 ∈ Y.regChartTarget l ∧ (splitCoords z).2 ∈ V ∧
            Y.regChartInv l (splitCoords z).1 ∈ U ∧
            ψInv (Y.regChartInv l (splitCoords z).1) (splitCoords z).2 ∈ X.regChartOpen k})

/-- A differential `(p, q)`-form on the regular locus of a reduced complex space `Z`. -/
structure SpaceForm {d : ℕ} (Z : ReducedComplexSpace d) (p q : ℕ) where
  chartForm : ℕ → (Fin d → ℂ) → FormCoeff d p q
  alt : ∀ k, ∀ w ∈ Z.regChartTarget k, IsAltForm (chartForm k w)
  compat :
    ∀ k l (z : Z.carrier), z ∈ Z.regChartOpen k → z ∈ Z.regChartOpen l →
      chartForm k (Z.regChartMap k z) =
        pullbackForm (Z.regChartMap l ∘ Z.regChartInv k) (chartForm l) (Z.regChartMap k z)

/-- A form on `Z` is smooth (`C^∞`) if around every point of `Z` and in every local analytic
model it is the pullback of a smooth ambient `(p, q)`-form. -/
def IsSmoothForm {d p q : ℕ} (Z : ReducedComplexSpace d) (ω : SpaceForm Z p q) : Prop :=
  ∀ (z : Z.carrier) (i : Z.ModelIdx), z ∈ Z.modelOpen i →
    ∃ V, IsOpen V ∧ Z.modelEmb i z ∈ V ∧ V ⊆ Z.modelAmb i ∧
      ∃ ωAmb : (Fin (Z.modelDim i) → ℂ) → FormCoeff (Z.modelDim i) p q,
        ContDiffOn ℝ (⊤ : ℕ∞) ωAmb V ∧ (∀ v ∈ V, IsAltForm (ωAmb v)) ∧
        ∀ (k : ℕ) (w : Fin d → ℂ), w ∈ Z.regChartTarget k →
          Z.regChartInv k w ∈ Z.modelOpen i → Z.modelEmb i (Z.regChartInv k w) ∈ V →
          ω.chartForm k w = pullbackForm (Z.modelEmb i ∘ Z.regChartInv k) ωAmb w

/-- A form on `Z` has continuous coefficients if around every point of `Z` and in every
local analytic model it is the pullback of a continuous ambient `(p, q)`-form. -/
def IsContinuousForm {d p q : ℕ} (Z : ReducedComplexSpace d) (ω : SpaceForm Z p q) : Prop :=
  ∀ (z : Z.carrier) (i : Z.ModelIdx), z ∈ Z.modelOpen i →
    ∃ V, IsOpen V ∧ Z.modelEmb i z ∈ V ∧ V ⊆ Z.modelAmb i ∧
      ∃ ωAmb : (Fin (Z.modelDim i) → ℂ) → FormCoeff (Z.modelDim i) p q,
        ContinuousOn ωAmb V ∧ (∀ v ∈ V, IsAltForm (ωAmb v)) ∧
        ∀ (k : ℕ) (w : Fin d → ℂ), w ∈ Z.regChartTarget k →
          Z.regChartInv k w ∈ Z.modelOpen i → Z.modelEmb i (Z.regChartInv k w) ∈ V →
          ω.chartForm k w = pullbackForm (Z.modelEmb i ∘ Z.regChartInv k) ωAmb w

/-- Compact support of a form on `Z`. -/
def HasCompactSupportForm {d p q : ℕ} (Z : ReducedComplexSpace d) (ω : SpaceForm Z p q) : Prop :=
  ∃ K : Set Z.carrier, @IsCompact Z.carrier Z.top K ∧
    ∀ (k : ℕ) (w : Fin d → ℂ), w ∈ Z.regChartTarget k →
      Z.regChartInv k w ∉ K → ω.chartForm k w = 0

/-- `ψ` is the pullback `f^* φ` of a continuous form `φ` on `Y` along `f : X → Y`: at every
regular point of `X`, `ψ` agrees with the pullback of any local ambient representative of `φ`. -/
def IsPullbackForm {m n p q : ℕ} {X : ReducedComplexSpace m} {Y : ReducedComplexSpace n}
    (f : HolomorphicMap X Y) (φ : SpaceForm Y p q) (ψ : SpaceForm X p q) : Prop :=
  ∀ (x : X.carrier) (k : ℕ) (j : Y.ModelIdx),
    x ∈ X.regChartOpen k → f.toFun x ∈ Y.modelOpen j →
    ∀ (V : Set (Fin (Y.modelDim j) → ℂ))
      (φAmb : (Fin (Y.modelDim j) → ℂ) → FormCoeff (Y.modelDim j) p q),
      IsOpen V → Y.modelEmb j (f.toFun x) ∈ V → V ⊆ Y.modelAmb j →
      ContinuousOn φAmb V → (∀ v ∈ V, IsAltForm (φAmb v)) →
      (∀ (l : ℕ) (u : Fin n → ℂ), u ∈ Y.regChartTarget l →
        Y.regChartInv l u ∈ Y.modelOpen j → Y.modelEmb j (Y.regChartInv l u) ∈ V →
        φ.chartForm l u = pullbackForm (Y.modelEmb j ∘ Y.regChartInv l) φAmb u) →
      ψ.chartForm k (X.regChartMap k x) =
        pullbackForm (Y.modelEmb j ∘ f.toFun ∘ X.regChartInv k) φAmb (X.regChartMap k x)

/-- Integration of `ω₁ ∧ ω₂` over the regular locus `Z_reg` (when `p + q = d`). -/
noncomputable def integrateTopWedge {d p q : ℕ} (Z : ReducedComplexSpace d)
    (h : p + q = d) (ω₁ : SpaceForm Z p p) (ω₂ : SpaceForm Z q q) : ℂ :=
  ∑' k : ℕ, ∫ w in Z.regChartMap k '' disjointPiece Z.regChartOpen k,
    topWedgeCoeff h (ω₁.chartForm k w) (ω₂.chartForm k w)

/-- The form `β` represents the push-forward current `f_*[α]`: for every smooth compactly
supported test `(s, s)`-form `φ` on `Y` with pullback `ψ = f^* φ`,
`∫_X (f^* φ) ∧ α = ∫_Y φ ∧ β`. -/
def RepresentsPushforward {s r d : ℕ}
    {X : ReducedComplexSpace (s + r + d)} {Y : ReducedComplexSpace (s + r)}
    (f : HolomorphicMap X Y) (α : SpaceForm X (r + d) (r + d))
    (β : SpaceForm Y r r) : Prop :=
  ∀ (φ : SpaceForm Y s s) (ψ : SpaceForm X s s),
    IsSmoothForm Y φ → HasCompactSupportForm Y φ →
    IsPullbackForm f φ ψ →
    integrateTopWedge X (Nat.add_assoc s r d).symm ψ α =
      integrateTopWedge Y rfl φ β

/-- Primary question of MO 407628: does every flat surjective morphism `f : X → Y` between
reduced pure-dimensional complex analytic spaces (with `Y` locally irreducible) push forward
every smooth compactly supported `(m - n + r, m - n + r)`-form to a current represented by
a form with continuous coefficients? -/
def FlatFiberIntegrationContinuous : Prop :=
  ∀ (s r d : ℕ) (X : ReducedComplexSpace (s + r + d)) (Y : ReducedComplexSpace (s + r))
    (f : HolomorphicMap X Y),
    IsLocallyIrreducible Y →
    Function.Surjective f.toFun →
    IsFlatMorphism f →
    ∀ α : SpaceForm X (r + d) (r + d),
      IsSmoothForm X α → HasCompactSupportForm X α →
      ∃ β : SpaceForm Y r r, IsContinuousForm Y β ∧ RepresentsPushforward f α β

/-- Follow-up question of MO 407628: does the continuity of `f_*[α]` hold whenever
`f : X → Y` is a smooth surjective morphism? -/
def SmoothFiberIntegrationContinuous : Prop :=
  ∀ (s r d : ℕ) (X : ReducedComplexSpace (s + r + d)) (Y : ReducedComplexSpace (s + r))
    (f : HolomorphicMap X Y),
    IsLocallyIrreducible Y →
    Function.Surjective f.toFun →
    IsSmoothMorphism f →
    ∀ α : SpaceForm X (r + d) (r + d),
      IsSmoothForm X α → HasCompactSupportForm X α →
      ∃ β : SpaceForm Y r r, IsContinuousForm Y β ∧ RepresentsPushforward f α β

/-- Complete resolution of MO 407628: the general flat-morphism claim fails, whereas the
smooth-morphism follow-up holds. -/
theorem main :
    (¬ FlatFiberIntegrationContinuous) ∧ SmoothFiberIntegrationContinuous := by
  sorry

end OMA.S_mo_407628
