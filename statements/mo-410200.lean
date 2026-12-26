import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Hom
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-!
# Compatible almost complex structures with positive injectivity radius

Source: https://mathoverflow.net/questions/410200

Let `M` be a compact smooth manifold of positive dimension endowed with a smooth Riemannian
metric `gM`. On its cotangent bundle `T*M`, let `ω` be the canonical symplectic form (minus the
exterior derivative of the tautological Liouville `1`-form) and let `JHat` be the canonical
`ω`-compatible almost complex structure associated with the Sasaki metric `gHat`.

Let `J` denote the space of `1`-periodic smooth `ω`-compatible time-dependent almost complex
structures `J_t` on `T*M` with finite uniform Sasaki distance `‖J - JHat‖_∞ < ∞`, equipped with
the metric `dist(J₁, J₂) = ‖J₁ - J₂‖_∞ + dist_{C^∞_loc}(J₁, J₂)`. The question asks whether the
subset of `J` for which the associated Riemannian metrics `g_t = ω(·, J_t ·)` have positive
injectivity radius is dense in `J`.
-/

namespace OMA.S_mo_410200

open Bundle
open scoped Manifold ContDiff Bundle ENNReal

/-- Euclidean model space `ℝ^n` for an `n`-dimensional smooth manifold. -/
abbrev BaseSpace (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Continuous dual of the Euclidean model space `ℝ^n`. -/
abbrev DualSpace (n : ℕ) : Type := BaseSpace n →L[ℝ] ℝ

/-- Model space of the cotangent bundle `T*M`. -/
abbrev CotangentModelSpace (n : ℕ) : Type := BaseSpace n × DualSpace n

/-- Smooth boundaryless model with corners for `T*M`. -/
noncomputable abbrev CotangentModel (n : ℕ) :
    ModelWithCorners ℝ (CotangentModelSpace n) (ModelProd (BaseSpace n) (DualSpace n)) :=
  (𝓡 n).prod 𝓘(ℝ, DualSpace n)

/-- Fiber `T*_x M` of the cotangent bundle at `x : M`. -/
abbrev CotangentFiber (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (BaseSpace n) M]
    (x : M) : Type :=
  TangentSpace (𝓡 n) x →L[ℝ] Trivial M ℝ x

/-- Total space of the cotangent bundle `T*M`. -/
abbrev CotangentBundle (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (BaseSpace n) M] : Type _ :=
  TotalSpace (DualSpace n) (CotangentFiber n M)

/-- Section of the tangent bundle of `X`. -/
abbrev VectorField {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X] : Type _ :=
  ∀ x : X, TangentSpace I x

/-- Smoothness (`C^∞`) of a vector field as a section of `TangentBundle I X`. -/
def IsSmoothVectorField {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (U : VectorField I X) : Prop :=
  ContMDiff I I.tangent ∞ (fun x : X => (⟨x, U x⟩ : TangentBundle I X))

/-- Covariant `2`-tensor field on `X`. -/
abbrev TensorField2 {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X] : Type _ :=
  ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x →L[ℝ] ℝ

/-- Smoothness (`C^∞`) of a covariant `2`-tensor field evaluated on smooth vector fields. -/
def IsSmoothTensorField2 {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (T : TensorField2 I X) : Prop :=
  ∀ U V : VectorField I X, IsSmoothVectorField I U → IsSmoothVectorField I V →
    ContMDiff I 𝓘(ℝ) ∞ (fun x : X => T x (U x) (V x))

/-- Smooth Riemannian metric on `X`: smooth, symmetric, and pointwise positive-definite. -/
def IsRiemannianMetric {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (g : TensorField2 I X) : Prop :=
  IsSmoothTensorField2 I g ∧
    (∀ (x : X) (u v : TangentSpace I x), g x u v = g x v u) ∧
    (∀ (x : X) (u : TangentSpace I x), u ≠ 0 → 0 < g x u u)

/-- Directional derivative of `f : X → ℝ` at `x` along `v ∈ T_x X`. -/
noncomputable def dirDeriv {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (f : X → ℝ) (x : X) (v : TangentSpace I x) : ℝ :=
  mfderiv I 𝓘(ℝ) f x v

/-- Velocity vector `γ'(t) ∈ T_{γ(t)} X` of a curve `γ : ℝ → X`. -/
noncomputable def curveVelocity {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (γ : ℝ → X) (t : ℝ) : TangentSpace I (γ t) :=
  mfderiv 𝓘(ℝ) I γ t (1 : ℝ)

/-- Lie bracket `W = [U, V]` characterized by its derivation action on smooth functions. -/
def IsLieBracket {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    [IsManifold I ∞ X]
    (U V W : VectorField I X) : Prop :=
  IsSmoothVectorField I W ∧
    ∀ f : X → ℝ, ContMDiff I 𝓘(ℝ) ∞ f → ∀ x : X,
      dirDeriv I f x (W x) =
        dirDeriv I (fun y => dirDeriv I f y (V y)) x (U x) -
          dirDeriv I (fun y => dirDeriv I f y (U y)) x (V x)

/-- Levi-Civita connection `∇` of a smooth Riemannian metric `g`: smooth, `C^∞(X)`-linear in the
first slot, satisfying the Leibniz rule in the second, torsion-free, and metric-compatible. -/
def IsLeviCivitaConnection {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (g : TensorField2 I X)
    (nabla : VectorField I X → VectorField I X → VectorField I X) : Prop :=
  (∀ U V, IsSmoothVectorField I U → IsSmoothVectorField I V →
    IsSmoothVectorField I (nabla U V)) ∧
  (∀ U₁ U₂ V, IsSmoothVectorField I U₁ → IsSmoothVectorField I U₂ → IsSmoothVectorField I V →
    nabla (U₁ + U₂) V = nabla U₁ V + nabla U₂ V) ∧
  (∀ (f : X → ℝ) U V, ContMDiff I 𝓘(ℝ) ∞ f →
    IsSmoothVectorField I U → IsSmoothVectorField I V →
    ∀ x : X, nabla (fun y => f y • U y) V x = f x • nabla U V x) ∧
  (∀ U V₁ V₂, IsSmoothVectorField I U → IsSmoothVectorField I V₁ → IsSmoothVectorField I V₂ →
    nabla U (V₁ + V₂) = nabla U V₁ + nabla U V₂) ∧
  (∀ (f : X → ℝ) U V, ContMDiff I 𝓘(ℝ) ∞ f →
    IsSmoothVectorField I U → IsSmoothVectorField I V →
    ∀ x : X, nabla U (fun y => f y • V y) x = dirDeriv I f x (U x) • V x + f x • nabla U V x) ∧
  (∀ U V, IsSmoothVectorField I U → IsSmoothVectorField I V →
    IsLieBracket I U V (nabla U V - nabla V U)) ∧
  (∀ U V W, IsSmoothVectorField I U → IsSmoothVectorField I V → IsSmoothVectorField I W →
    ∀ x : X, dirDeriv I (fun y => g y (V y) (W y)) x (U x) =
      g x (nabla U V x) (W x) + g x (V x) (nabla U W x))

/-- Tautological Liouville `1`-form `λ_z(w) = p(dπ_z(w))` on `T*M`. -/
noncomputable def liouvilleForm (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (BaseSpace n) M] [IsManifold (𝓡 n) ∞ M] (z : CotangentBundle n M)
    (w : TangentSpace (CotangentModel n) z) : ℝ :=
  z.snd (mfderiv (CotangentModel n) (𝓡 n) TotalSpace.proj z w)

/-- Canonical symplectic form `ω = -dλ` on `T*M` (in local coordinates `∑ dq^i ∧ dp_i`). -/
def IsCanonicalSymplecticForm (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (BaseSpace n) M] [IsManifold (𝓡 n) ∞ M]
    (omega : TensorField2 (CotangentModel n) (CotangentBundle n M)) : Prop :=
  IsSmoothTensorField2 (CotangentModel n) omega ∧
    ∀ U V W : VectorField (CotangentModel n) (CotangentBundle n M),
      IsSmoothVectorField (CotangentModel n) U →
      IsSmoothVectorField (CotangentModel n) V →
      IsLieBracket (CotangentModel n) U V W →
      ∀ z : CotangentBundle n M,
        omega z (U z) (V z) =
          -(dirDeriv (CotangentModel n) (fun y => liouvilleForm n M y (V y)) z (U z) -
            dirDeriv (CotangentModel n) (fun y => liouvilleForm n M y (U y)) z (V z) -
            liouvilleForm n M z (W z))

/-- Vertical covariant component `K_ver(w) ∈ T*_x M` of `w ∈ T_z(T*M)` with respect to `∇`. -/
def IsVerticalCovDeriv (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (BaseSpace n) M]
    [IsManifold (𝓡 n) ∞ M]
    (nabla : VectorField (𝓡 n) M → VectorField (𝓡 n) M → VectorField (𝓡 n) M)
    (z : CotangentBundle n M) (w : TangentSpace (CotangentModel n) z)
    (β : CotangentFiber n M z.proj) : Prop :=
  ∀ γ : ℝ → CotangentBundle n M,
    ContMDiff 𝓘(ℝ) (CotangentModel n) ∞ γ → γ 0 = z →
    curveVelocity (CotangentModel n) γ 0 = w →
    ∀ U V : VectorField (𝓡 n) M,
      IsSmoothVectorField (𝓡 n) U → IsSmoothVectorField (𝓡 n) V →
      U z.proj = mfderiv (CotangentModel n) (𝓡 n) TotalSpace.proj z w →
      β (V z.proj) = deriv (fun s : ℝ => (γ s).snd (V (γ s).proj)) 0 - z.snd (nabla U V z.proj)

/-- Sasaki Riemannian metric `gHat` on `T*M` induced by `(M, gM)` and its Levi-Civita
connection `∇`. -/
def IsSasakiMetric (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (BaseSpace n) M]
    [IsManifold (𝓡 n) ∞ M]
    (gM : TensorField2 (𝓡 n) M)
    (nabla : VectorField (𝓡 n) M → VectorField (𝓡 n) M → VectorField (𝓡 n) M)
    (gHat : TensorField2 (CotangentModel n) (CotangentBundle n M)) : Prop :=
  IsRiemannianMetric (CotangentModel n) gHat ∧
    ∀ (z : CotangentBundle n M) (w₁ w₂ : TangentSpace (CotangentModel n) z)
      (β₁ β₂ : CotangentFiber n M z.proj) (u₁ u₂ : TangentSpace (𝓡 n) z.proj),
      IsVerticalCovDeriv n M nabla z w₁ β₁ →
      IsVerticalCovDeriv n M nabla z w₂ β₂ →
      (∀ y : TangentSpace (𝓡 n) z.proj, gM z.proj u₁ y = β₁ y) →
      (∀ y : TangentSpace (𝓡 n) z.proj, gM z.proj u₂ y = β₂ y) →
      gHat z w₁ w₂ =
        gM z.proj (mfderiv (CotangentModel n) (𝓡 n) TotalSpace.proj z w₁)
          (mfderiv (CotangentModel n) (𝓡 n) TotalSpace.proj z w₂) +
        gM z.proj u₁ u₂

/-- Endomorphism field of the tangent bundle of `X`. -/
abbrev EndField {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X] [ChartedSpace H X] : Type _ :=
  ∀ x : X, TangentSpace I x →L[ℝ] TangentSpace I x

/-- Canonical `ω`-compatible almost complex structure `JHat` on `T*M` coming from the Sasaki
metric: `JHat² = -Id` and `ω(·, JHat ·) = gHat`. -/
def IsCanonicalSasakiACS (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (BaseSpace n) M]
    [IsManifold (𝓡 n) ∞ M]
    (omega gHat : TensorField2 (CotangentModel n) (CotangentBundle n M))
    (JHat : EndField (CotangentModel n) (CotangentBundle n M)) : Prop :=
  (∀ U : VectorField (CotangentModel n) (CotangentBundle n M),
    IsSmoothVectorField (CotangentModel n) U →
    IsSmoothVectorField (CotangentModel n) (fun z => JHat z (U z))) ∧
  (∀ (z : CotangentBundle n M) (w : TangentSpace (CotangentModel n) z),
    JHat z (JHat z w) = -w) ∧
  (∀ (z : CotangentBundle n M) (w₁ w₂ : TangentSpace (CotangentModel n) z),
    omega z w₁ (JHat z w₂) = gHat z w₁ w₂)

/-- Canonical symplectic and Sasaki geometric structures on `T*M` induced by `(M, gM)`. -/
structure CotangentSasakiData (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (BaseSpace n) M] [IsManifold (𝓡 n) ∞ M] (gM : TensorField2 (𝓡 n) M) where
  nabla : VectorField (𝓡 n) M → VectorField (𝓡 n) M → VectorField (𝓡 n) M
  omega : TensorField2 (CotangentModel n) (CotangentBundle n M)
  gHat : TensorField2 (CotangentModel n) (CotangentBundle n M)
  JHat : EndField (CotangentModel n) (CotangentBundle n M)
  isLeviCivita : IsLeviCivitaConnection (𝓡 n) gM nabla
  isSymplectic : IsCanonicalSymplecticForm n M omega
  isSasaki : IsSasakiMetric n M gM nabla gHat
  isCanonicalACS : IsCanonicalSasakiACS n M omega gHat JHat

/-- Time-dependent tangent bundle endomorphism field `J_t` on `X`. -/
abbrev TimeDepEndField {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] : Type _ :=
  ℝ → EndField I X

/-- Joint `C^∞` smoothness of a time-dependent endomorphism field `J` on `ℝ × X`. -/
def IsSmoothTimeDepEnd {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] [IsManifold I ∞ X] (J : TimeDepEndField I X) : Prop :=
  ∀ U : VectorField I X, IsSmoothVectorField I U →
    ContMDiff (𝓘(ℝ).prod I) I.tangent ∞
      (fun p : ℝ × X => (⟨p.2, J p.1 p.2 (U p.2)⟩ : TangentBundle I X))

/-- Pointwise `ω`-compatible almost complex structure: `J² = -Id` and `ω(·, J ·)` is symmetric
and positive-definite. -/
def IsOmegaCompatibleACS (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (BaseSpace n) M]
    [IsManifold (𝓡 n) ∞ M]
    (omega : TensorField2 (CotangentModel n) (CotangentBundle n M))
    (J : EndField (CotangentModel n) (CotangentBundle n M)) : Prop :=
  (∀ (z : CotangentBundle n M) (w : TangentSpace (CotangentModel n) z), J z (J z w) = -w) ∧
  (∀ (z : CotangentBundle n M) (w₁ w₂ : TangentSpace (CotangentModel n) z),
    omega z w₁ (J z w₂) = omega z w₂ (J z w₁)) ∧
  (∀ (z : CotangentBundle n M) (w : TangentSpace (CotangentModel n) z),
    w ≠ 0 → 0 < omega z w (J z w))

/-- The space `J` of `1`-periodic smooth `ω`-compatible almost complex structures on `T*M` with
`‖J - JHat‖_∞ < ∞` measured in the Sasaki operator norm. -/
def compatibleACSSpace (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (BaseSpace n) M]
    [IsManifold (𝓡 n) ∞ M]
    {gM : TensorField2 (𝓡 n) M} (sasaki : CotangentSasakiData n M gM) :
    Set (TimeDepEndField (CotangentModel n) (CotangentBundle n M)) :=
  {J | IsSmoothTimeDepEnd (CotangentModel n) J ∧
    (∀ (t : ℝ) (z : CotangentBundle n M), J (t + 1) z = J t z) ∧
    (∀ t : ℝ, IsOmegaCompatibleACS n M sasaki.omega (J t)) ∧
    (∃ C : ℝ, 0 ≤ C ∧
      ∀ (t : ℝ) (z : CotangentBundle n M) (w : TangentSpace (CotangentModel n) z),
        sasaki.gHat z (J t z w - sasaki.JHat z w) (J t z w - sasaki.JHat z w) ≤
          C ^ 2 * sasaki.gHat z w w)}

/-- Uniform Sasaki operator-norm distance `‖J₁ - J₂‖_∞` on `ℝ × X`. -/
noncomputable def supDist {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (gHat : TensorField2 I X) (J₁ J₂ : TimeDepEndField I X) : ℝ :=
  sSup (insert (0 : ℝ) {c : ℝ | ∃ (t : ℝ) (z : X) (w : TangentSpace I z),
    gHat z w w = 1 ∧ c = Real.sqrt (gHat z (J₁ t z w - J₂ t z w) (J₁ t z w - J₂ t z w))})

/-- Local chart representation of `J₁ - J₂` as a map `ℝ × E → (E →L[ℝ] E)`. -/
noncomputable def localEndDiff {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (e : OpenPartialHomeomorph X H) (J₁ J₂ : TimeDepEndField I X)
    (p : ℝ × E) : E →L[ℝ] E :=
  let z : X := e.symm (I.symm p.2)
  let de : TangentSpace I z →L[ℝ] E := mfderiv I I e z
  let deInv : E →L[ℝ] TangentSpace I z := mfderiv I I e.symm (e z)
  de.comp ((J₁ p.1 z - J₂ p.1 z).comp deInv)

/-- Local `C^k` seminorm of `J₁ - J₂` on `[0, 1] × K` in chart `e`. -/
noncomputable def chartSeminorm {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (e : OpenPartialHomeomorph X H) (K : Set E) (k : ℕ)
    (J₁ J₂ : TimeDepEndField I X) : ℝ :=
  sSup (insert (0 : ℝ) {c : ℝ | ∃ t ∈ Set.Icc (0 : ℝ) 1, ∃ x ∈ K,
    c = ‖iteratedFDeriv ℝ k (localEndDiff I e J₁ J₂) (t, x)‖})

/-- Countable chart-compact exhaustion of `X` defining a Fréchet metric for `C^∞_loc`. -/
structure ChartCompactExhaustion {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) (X : Type*) [TopologicalSpace X]
    [ChartedSpace H X] where
  chart : ℕ → OpenPartialHomeomorph X H
  compactSet : ℕ → Set E
  chart_mem : ∀ i : ℕ, chart i ∈ atlas H X
  isCompact_set : ∀ i : ℕ, IsCompact (compactSet i)
  subset_target : ∀ i : ℕ, compactSet i ⊆ I '' (chart i).target
  covers : ∀ x : X, ∃ i : ℕ,
    x ∈ (chart i).source ∧ I ((chart i) x) ∈ interior (compactSet i)

/-- Fréchet metric `dist_{C^∞_loc}(J₁, J₂)` for `1`-periodic smooth endomorphism fields. -/
noncomputable def cInftyLocDist {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (exh : ChartCompactExhaustion I X)
    (J₁ J₂ : TimeDepEndField I X) : ℝ :=
  ∑' p : ℕ × ℕ, (1 / 2 : ℝ) ^ (p.1 + p.2 + 2) *
    min 1 (chartSeminorm I (exh.chart p.1) (exh.compactSet p.1) p.2 J₁ J₂)

/-- Complete metric `dist(J₁, J₂) = ‖J₁ - J₂‖_∞ + dist_{C^∞_loc}(J₁, J₂)` on `J`. -/
noncomputable def compatibleACSDist (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (BaseSpace n) M] [IsManifold (𝓡 n) ∞ M] {gM : TensorField2 (𝓡 n) M}
    (sasaki : CotangentSasakiData n M gM)
    (exh : ChartCompactExhaustion (CotangentModel n) (CotangentBundle n M))
    (J₁ J₂ : TimeDepEndField (CotangentModel n) (CotangentBundle n M)) : ℝ :=
  supDist (CotangentModel n) sasaki.gHat J₁ J₂ +
    cInftyLocDist (CotangentModel n) exh J₁ J₂

/-- Associated Riemannian metric `g_t(u, v) = ω(u, J_t v)` on `T*M` at time `t`. -/
noncomputable def associatedMetric (n : ℕ) (M : Type*) [TopologicalSpace M]
    [ChartedSpace (BaseSpace n) M] [IsManifold (𝓡 n) ∞ M]
    (omega : TensorField2 (CotangentModel n) (CotangentBundle n M))
    (J : TimeDepEndField (CotangentModel n) (CotangentBundle n M)) (t : ℝ) :
    TensorField2 (CotangentModel n) (CotangentBundle n M) :=
  fun z => ((J t z).precomp ℝ).comp (omega z)

/-- Riemannian length `∫_0^1 √(g(γ'(t), γ'(t))) dt` of a curve `γ` on `[0, 1]`. -/
noncomputable def curveLength {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (g : TensorField2 I X) (γ : ℝ → X) : ℝ :=
  ∫ t in (0 : ℝ)..1, Real.sqrt (g (γ t) (curveVelocity I γ t) (curveVelocity I γ t))

/-- Riemannian distance `d_g(z₁, z₂) ∈ [0, ∞]` as infimum of lengths of smooth curves. -/
noncomputable def riemDist {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (g : TensorField2 I X) (z₁ z₂ : X) : ℝ≥0∞ :=
  ⨅ γ : {c : ℝ → X // ContMDiff 𝓘(ℝ) I ∞ c ∧ c 0 = z₁ ∧ c 1 = z₂},
    ENNReal.ofReal (curveLength I g γ.1)

/-- Constant-speed Riemannian geodesic `γ` on `[0, 1]`, characterized as a smooth critical point
of the energy functional `∫_0^1 g(γ', γ') dt` for all smooth fixed-endpoint variations. -/
def IsGeodesic {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (g : TensorField2 I X) (γ : ℝ → X) : Prop :=
  ContMDiff 𝓘(ℝ) I ∞ γ ∧
    ∀ Γ : ℝ × ℝ → X, ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) I ∞ Γ →
      (∀ t : ℝ, Γ (0, t) = γ t) →
      (∀ s : ℝ, Γ (s, 0) = γ 0 ∧ Γ (s, 1) = γ 1) →
      deriv (fun s : ℝ => ∫ t in (0 : ℝ)..1,
        g (Γ (s, t)) (curveVelocity I (fun τ => Γ (s, τ)) t)
          (curveVelocity I (fun τ => Γ (s, τ)) t)) 0 = 0

/-- Open `g_z`-ball of radius `r` around `0` in `T_z X`. -/
def tangentBall {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (g : TensorField2 I X) (z : X) (r : ℝ) : Set (TangentSpace I z) :=
  {v : TangentSpace I z | g z v v < r ^ 2}

/-- Open `d_g`-ball of radius `r` around `z` in `X`. -/
def metricBall {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace H]
    (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X] [ChartedSpace H X]
    (g : TensorField2 I X) (z : X) (r : ℝ) : Set X :=
  {w : X | riemDist I g z w < ENNReal.ofReal r}

/-- The geodesic exponential map at `z` is defined on `B_{g_z}(0, r)` and restricts to a `C^∞`
diffeomorphism onto `B_{d_g}(z, r)`. -/
def IsNormalGeodesicBall {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (g : TensorField2 I X) (z : X) (r : ℝ) : Prop :=
  ∃ (expMap : E → X) (logMap : X → E),
    (∀ v ∈ tangentBall I g z r, ∃ γ : ℝ → X,
      IsGeodesic I g γ ∧ γ 0 = z ∧ curveVelocity I γ 0 = v ∧ γ 1 = expMap v) ∧
    ContMDiffOn 𝓘(ℝ, E) I ∞ expMap (tangentBall I g z r) ∧
    ContMDiffOn I 𝓘(ℝ, E) ∞ logMap (metricBall I g z r) ∧
    Set.BijOn expMap (tangentBall I g z r) (metricBall I g z r) ∧
    (∀ v ∈ tangentBall I g z r, logMap (expMap v) = v) ∧
    (∀ w ∈ metricBall I g z r, expMap (logMap w) = w)

/-- Pointwise injectivity radius `inj_g(z) ∈ [0, ∞]` at `z : X`. -/
noncomputable def pointwiseInjRad {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (g : TensorField2 I X) (z : X) : ℝ≥0∞ :=
  sSup (insert (0 : ℝ≥0∞)
    {ρ : ℝ≥0∞ | ∃ r : ℝ, 0 < r ∧ IsNormalGeodesicBall I g z r ∧ ρ = ENNReal.ofReal r})

/-- Global injectivity radius `inj(X, g) = inf_{z ∈ X} inj_g(z) ∈ [0, ∞]`. -/
noncomputable def injectivityRadius {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] (I : ModelWithCorners ℝ E H) {X : Type*} [TopologicalSpace X]
    [ChartedSpace H X] (g : TensorField2 I X) : ℝ≥0∞ :=
  ⨅ z : X, pointwiseInjRad I g z

/-- Density of a subset `S ⊆ J` with respect to `dist = ‖·‖_∞ + dist_{C^∞_loc}`. -/
def IsDenseInCompatibleACS (n : ℕ) (M : Type*) [TopologicalSpace M] [ChartedSpace (BaseSpace n) M]
    [IsManifold (𝓡 n) ∞ M]
    {gM : TensorField2 (𝓡 n) M} (sasaki : CotangentSasakiData n M gM)
    (exh : ChartCompactExhaustion (CotangentModel n) (CotangentBundle n M))
    (S : Set (TimeDepEndField (CotangentModel n) (CotangentBundle n M))) : Prop :=
  S ⊆ compatibleACSSpace n M sasaki ∧
    ∀ J ∈ compatibleACSSpace n M sasaki, ∀ ε : ℝ, 0 < ε →
      ∃ J' ∈ S, compatibleACSDist n M sasaki exh J' J < ε

/-- Are `1`-periodic smooth `ω`-compatible almost complex structures `J ∈ J` on `T*M` whose
associated Riemannian metrics `g_t = ω(·, J_t ·)` have positive injectivity radius dense in `J`
for every compact smooth Riemannian manifold `(M, gM)` of positive dimension? -/
theorem main :
    ∀ (n : ℕ), 1 ≤ n →
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M]
      [ChartedSpace (BaseSpace n) M] [IsManifold (𝓡 n) ∞ M]
      (gM : TensorField2 (𝓡 n) M), IsRiemannianMetric (𝓡 n) gM →
    ∀ (sasaki : CotangentSasakiData n M gM)
      (exh : ChartCompactExhaustion (CotangentModel n) (CotangentBundle n M)),
      IsDenseInCompatibleACS n M sasaki exh
        {J | J ∈ compatibleACSSpace n M sasaki ∧
          ∀ t : ℝ, 0 < injectivityRadius (CotangentModel n)
            (associatedMetric n M sasaki.omega J t)} := by
  sorry

end OMA.S_mo_410200
