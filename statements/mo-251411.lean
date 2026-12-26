import Mathlib

namespace OMA.S_mo_251411

open scoped Topology ComplexOrder
open MeasureTheory

/-- A holomorphic atlas of complex dimension `n` on a topological space `X`, given by an open
cover by partial homeomorphisms to `Fin n → ℂ` with holomorphic transition maps. -/
structure ComplexAtlas (n : ℕ) (X : Type*) [TopologicalSpace X] where
  Chart : Type
  chart : Chart → OpenPartialHomeomorph X (Fin n → ℂ)
  cover : ∀ x : X, ∃ i : Chart, x ∈ (chart i).source
  holomorphic_transition :
    ∀ i j : Chart,
      DifferentiableOn ℂ (chart j ∘ (chart i).symm)
        ((chart i).target ∩ (chart i).symm ⁻¹' (chart j).source)

/-- Standard `k`-th affine chart coordinate on complex projective `N`-space `ℙ^N(ℂ)`. -/
noncomputable def projAffineCoord {N : ℕ} (k : Fin (N + 1))
    (p : Projectivization ℂ (Fin (N + 1) → ℂ)) : Fin N → ℂ :=
  fun j => p.rep (k.succAbove j) / p.rep k

/-- A holomorphic map `f : X → ℙ^N(ℂ)` which is an injective holomorphic immersion. On a compact
Hausdorff manifold `X`, such a map is a closed holomorphic embedding into `ℙ^N(ℂ)`. -/
def IsHolomorphicProjEmbedding {n N : ℕ} {X : Type*} [TopologicalSpace X]
    (A : ComplexAtlas n X) (f : X → Projectivization ℂ (Fin (N + 1) → ℂ)) : Prop :=
  Function.Injective f ∧
    ∀ (i : A.Chart) (k : Fin (N + 1)),
      let U : Set (Fin n → ℂ) :=
        {z ∈ (A.chart i).target | (f ((A.chart i).symm z)).rep k ≠ 0}
      let g : (Fin n → ℂ) → (Fin N → ℂ) := fun z => projAffineCoord k (f ((A.chart i).symm z))
      IsOpen U ∧ DifferentiableOn ℂ g U ∧ ∀ z ∈ U, Function.Injective (fderiv ℂ g z)

/-- `(X, A)` is a connected compact complex projective manifold (nonempty, Hausdorff, and
admitting a holomorphic embedding into some complex projective space `ℙ^N(ℂ)`). -/
def IsProjectiveComplexManifold {n : ℕ} {X : Type*} [TopologicalSpace X]
    (A : ComplexAtlas n X) : Prop :=
  CompactSpace X ∧ T2Space X ∧ Nonempty X ∧ ConnectedSpace X ∧
    ∃ (N : ℕ) (f : X → Projectivization ℂ (Fin (N + 1) → ℂ)),
      IsHolomorphicProjEmbedding A f

/-- Holomorphic Wirtinger partial derivative `∂f/∂z_j` on `ℂ^n`. -/
noncomputable def wirtingerDel {n : ℕ} (j : Fin n) (f : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ *
    (fderiv ℝ f z (Pi.single j 1) - Complex.I * fderiv ℝ f z (Pi.single j Complex.I))

/-- Antiholomorphic Wirtinger partial derivative `∂f/∂z̄_k` on `ℂ^n`. -/
noncomputable def wirtingerDbar {n : ℕ} (k : Fin n) (f : (Fin n → ℂ) → ℂ)
    (z : Fin n → ℂ) : ℂ :=
  (2 : ℂ)⁻¹ *
    (fderiv ℝ f z (Pi.single k 1) + Complex.I * fderiv ℝ f z (Pi.single k Complex.I))

/-- Entrywise holomorphic Wirtinger derivative `∂M/∂z_j` of a complex matrix-valued map. -/
noncomputable def matDel {n r : ℕ} (j : Fin n)
    (M : (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ) (z : Fin n → ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun p q => wirtingerDel j (fun w => M w p q) z

/-- Entrywise antiholomorphic Wirtinger derivative `∂M/∂z̄_k` of a complex matrix-valued map. -/
noncomputable def matDbar {n r : ℕ} (k : Fin n)
    (M : (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ) (z : Fin n → ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  Matrix.of fun p q => wirtingerDbar k (fun w => M w p q) z

/-- Complex Jacobian matrix `J_{j, p} = ∂τ_j/∂z_p` of a map `τ : ℂ^n → ℂ^n`. -/
noncomputable def complexJacobian {n : ℕ} (τ : (Fin n → ℂ) → (Fin n → ℂ))
    (z : Fin n → ℂ) : Matrix (Fin n) (Fin n) ℂ :=
  Matrix.of fun j p => wirtingerDel p (fun w => τ w j) z

/-- A holomorphic vector bundle of rank `r` over `(X, A)`, given by a local holomorphic
trivialization cover `{baseSet α}` and holomorphic transition cocycle `trans α β : U_α ∩ U_β →
GL_r(ℂ)` (with fiber column coordinates transforming by `e_α = trans α β x *ᵥ e_β`). -/
structure HolomorphicVectorBundle {n : ℕ} {X : Type*} [TopologicalSpace X]
    (A : ComplexAtlas n X) (r : ℕ) where
  Triv : Type
  baseSet : Triv → Set X
  isOpen_baseSet : ∀ α : Triv, IsOpen (baseSet α)
  cover : ∀ x : X, ∃ α : Triv, x ∈ baseSet α
  trans : Triv → Triv → X → Matrix (Fin r) (Fin r) ℂ
  trans_self : ∀ (α : Triv) (x : X), x ∈ baseSet α → trans α α x = 1
  trans_cocycle :
    ∀ (α β γ : Triv) (x : X),
      x ∈ baseSet α → x ∈ baseSet β → x ∈ baseSet γ →
        trans α β x * trans β γ x = trans α γ x
  trans_holomorphic :
    ∀ (α β : Triv) (i : A.Chart) (p q : Fin r),
      DifferentiableOn ℂ (fun z => trans α β ((A.chart i).symm z) p q)
        ((A.chart i).target ∩ (A.chart i).symm ⁻¹' (baseSet α ∩ baseSet β))

/-- A smooth Hermitian metric `h` on a holomorphic vector bundle `E`, represented in each local
holomorphic frame `α` by a smooth positive-definite Hermitian matrix `H_α` (with inner product
`h(e, f) = star f_α ⬝ᵥ (H_α *ᵥ e_α)`, transforming by `H_β = g_{αβ}^H H_α g_{αβ}`). -/
structure HermitianMetric {n r : ℕ} {X : Type*} [TopologicalSpace X]
    {A : ComplexAtlas n X} (E : HolomorphicVectorBundle A r) where
  mat : E.Triv → X → Matrix (Fin r) (Fin r) ℂ
  smooth :
    ∀ (α : E.Triv) (i : A.Chart) (p q : Fin r),
      ContDiffOn ℝ ⊤ (fun z => mat α ((A.chart i).symm z) p q)
        ((A.chart i).target ∩ (A.chart i).symm ⁻¹' E.baseSet α)
  posDef : ∀ (α : E.Triv) (x : X), x ∈ E.baseSet α → (mat α x).PosDef
  compat :
    ∀ (α β : E.Triv) (x : X),
      x ∈ E.baseSet α → x ∈ E.baseSet β →
        mat β x = (E.trans α β x).conjTranspose * mat α x * E.trans α β x

/-- The `(j, k)`-component `F_{j k̄}(z) = -∂/∂z̄_k (H⁻¹ ∂H/∂z_j)` of the Chern connection
curvature `F(E, h) = ∑_{j,k} F_{j k̄} dz_j ∧ dz̄_k` in chart `i` and holomorphic frame `α`. -/
noncomputable def chernCurvatureFromMat {n r : ℕ}
    (H : (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ) (j k : Fin n) (z : Fin n → ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  -matDbar k (fun w => (H w)⁻¹ * matDel j H w) z

/-- Local Chern connection curvature components `F(E, h)_{j k̄}` in chart `i` and frame `α`. -/
noncomputable def chernCurvature {n r : ℕ} {X : Type*} [TopologicalSpace X]
    {A : ComplexAtlas n X} {E : HolomorphicVectorBundle A r} (h : HermitianMetric E)
    (i : A.Chart) (α : E.Triv) (j k : Fin n) (z : Fin n → ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  chernCurvatureFromMat (fun w => h.mat α ((A.chart i).symm w)) j k z

/-- The Chern curvature `F(E, h)` is Griffiths non-negative: for every `x ∈ X`, every `(1, 0)`
tangent vector `v = ∑_j v_j ∂/∂z_j`, and every fiber vector `e ∈ E_x`,
`h(F(E, h)(v, v̄) e, ē) ≥ 0`. -/
def IsGriffithsNonneg {n r : ℕ} {X : Type*} [TopologicalSpace X]
    {A : ComplexAtlas n X} {E : HolomorphicVectorBundle A r} (h : HermitianMetric E) : Prop :=
  ∀ (i : A.Chart) (α : E.Triv) (x : X),
    x ∈ (A.chart i).source → x ∈ E.baseSet α →
      ∀ (v : Fin n → ℂ) (e : Fin r → ℂ),
        let Fv : Matrix (Fin r) (Fin r) ℂ :=
          ∑ j : Fin n, ∑ k : Fin n,
            (v j * star (v k)) • chernCurvature h i α j k (A.chart i x)
        0 ≤ (star e ⬝ᵥ (h.mat α x * Fv).mulVec e).re

/-- A smooth Kähler `(1, 1)`-form `ω = (i / 2) ∑_{j,k} g_{j k̄} dz_j ∧ dz̄_k` on `(X, A)`. -/
structure KahlerForm {n : ℕ} {X : Type*} [TopologicalSpace X] (A : ComplexAtlas n X) where
  mat : A.Chart → (Fin n → ℂ) → Matrix (Fin n) (Fin n) ℂ
  smooth :
    ∀ (i : A.Chart) (j k : Fin n),
      ContDiffOn ℝ ⊤ (fun z => mat i z j k) (A.chart i).target
  posDef : ∀ (i : A.Chart) (z : Fin n → ℂ), z ∈ (A.chart i).target → (mat i z).PosDef
  compat :
    ∀ (i i' : A.Chart) (x : X),
      x ∈ (A.chart i).source → x ∈ (A.chart i').source →
        let J := complexJacobian (A.chart i ∘ (A.chart i').symm) (A.chart i' x)
        mat i' (A.chart i' x) =
          J.transpose * mat i (A.chart i x) * J.map star
  closed :
    ∀ (i : A.Chart) (j k l : Fin n) (z : Fin n → ℂ),
      z ∈ (A.chart i).target →
        wirtingerDel l (fun w => mat i w j k) z = wirtingerDel j (fun w => mat i w l k) z

/-- `ω` polarizes `(X, A)`: `ω` lies in the first Chern class `c₁(L)` of a positive (ample)
holomorphic line bundle `L → X`, i.e., `ω = (i / 2π) F(L, h_L)` for a smooth Hermitian metric
`h_L` on a holomorphic line bundle `L`. -/
def IsPolarization {n : ℕ} {X : Type*} [TopologicalSpace X]
    {A : ComplexAtlas n X} (ω : KahlerForm A) : Prop :=
  ∃ (L : HolomorphicVectorBundle A 1) (hL : HermitianMetric L),
    ∀ (i : A.Chart) (α : L.Triv) (x : X),
      x ∈ (A.chart i).source → x ∈ L.baseSet α →
        ∀ j k : Fin n,
          ω.mat i (A.chart i x) j k =
            (Real.pi : ℂ)⁻¹ * chernCurvature hL i α j k (A.chart i x) 0 0

/-- Local Kähler volume measure `(ω^n / n!)|_{U_i} = det(g_i(z)) dλ(z)` pushed forward from chart
`i` to `X`. -/
noncomputable def localKahlerMeasure {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {A : ComplexAtlas n X} (ω : KahlerForm A) (i : A.Chart) :
    Measure X :=
  ((volume.restrict (A.chart i).target).withDensity
    (fun z => ENNReal.ofReal (ω.mat i z).det.re)).map (A.chart i).symm

/-- Global Kähler volume measure `dV_ω = ω^n / n!` on `X`, obtained as the measure supremum of
the compatible chart volume measures `localKahlerMeasure ω i`. -/
noncomputable def kahlerVolumeMeasure {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {A : ComplexAtlas n X} (ω : KahlerForm A) : Measure X :=
  ⨆ i : A.Chart, localKahlerMeasure ω i

/-- Total integral `∫_X ω^n = n! · ∫_X dV_ω`. -/
noncomputable def kahlerTopIntegral {n : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {A : ComplexAtlas n X} (ω : KahlerForm A) : ℝ :=
  (Nat.factorial n : ℝ) * (kahlerVolumeMeasure ω Set.univ).toReal

/-- Normalized Kähler contraction `tr_ω ((i / 2π) F) = (1 / π) ∑_{j,k} (g⁻¹)_{k, j} F_{j k̄}`
of the Chern curvature of a local Hermitian matrix field `H` in chart `i`. -/
noncomputable def kahlerTraceFromMat {n r : ℕ} {X : Type*} [TopologicalSpace X]
    {A : ComplexAtlas n X} (ω : KahlerForm A) (i : A.Chart)
    (H : (Fin n → ℂ) → Matrix (Fin r) (Fin r) ℂ) (z : Fin n → ℂ) :
    Matrix (Fin r) (Fin r) ℂ :=
  ((Real.pi : ℂ)⁻¹) •
    ∑ j : Fin n, ∑ k : Fin n,
      ((ω.mat i z)⁻¹ k j) • chernCurvatureFromMat H j k z

/-- Normalized Kähler contraction `tr_ω ((i / 2π) F(E, h)) ∈ End(E_x)` in chart `i` and frame
`α`. -/
noncomputable def kahlerTrace {n r : ℕ} {X : Type*} [TopologicalSpace X]
    {A : ComplexAtlas n X} (ω : KahlerForm A) {E : HolomorphicVectorBundle A r}
    (h : HermitianMetric E) (i : A.Chart) (α : E.Triv) (x : X) :
    Matrix (Fin r) (Fin r) ℂ :=
  kahlerTraceFromMat ω i (fun w => h.mat α ((A.chart i).symm w)) (A.chart i x)

/-- Gauge- and chart-invariant pointwise scalar trace `tr_End(tr_ω((i / 2π) F(E, h)))(x)`,
satisfying `n c₁(E, h) ∧ ω^{n-1} = scalarKahlerTrace ω h · ω^n`. -/
noncomputable def scalarKahlerTrace {n r : ℕ} {X : Type*} [TopologicalSpace X]
    {A : ComplexAtlas n X} (ω : KahlerForm A) {E : HolomorphicVectorBundle A r}
    (h : HermitianMetric E) (x : X) : ℝ :=
  (kahlerTrace ω h (A.cover x).choose (E.cover x).choose x).trace.re

/-- Degree `deg_ω(E) = ∫_X c₁(E, h) ∧ ω^{n-1} = (n - 1)! · ∫_X scalarKahlerTrace ω h dV_ω`. -/
noncomputable def chernOneDegree {n r : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {A : ComplexAtlas n X} (ω : KahlerForm A)
    {E : HolomorphicVectorBundle A r} (h : HermitianMetric E) : ℝ :=
  (Nat.factorial (n - 1) : ℝ) * ∫ x : X, scalarKahlerTrace ω h x ∂(kahlerVolumeMeasure ω)

/-- A closed complex-analytic subset `Z ⊆ X` of complex codimension at least `2`. -/
def IsAnalyticCodimAtLeastTwo {n : ℕ} {X : Type*} [TopologicalSpace X]
    (A : ComplexAtlas n X) (Z : Set X) : Prop :=
  IsClosed Z ∧
    (n < 2 → Z = ∅) ∧
    ∀ x ∈ Z, ∃ (i : A.Chart) (W : Set (Fin n → ℂ)) (m : ℕ) (f : Fin m → (Fin n → ℂ) → ℂ),
      x ∈ (A.chart i).source ∧ IsOpen W ∧ W ⊆ (A.chart i).target ∧ A.chart i x ∈ W ∧
        (∀ l : Fin m, DifferentiableOn ℂ (f l) W) ∧
        {z ∈ W | (A.chart i).symm z ∈ Z} = {z ∈ W | ∀ l : Fin m, f l z = 0} ∧
        dimH {z ∈ W | (A.chart i).symm z ∈ Z} ≤ ((2 * (n - 2) : ℕ) : ENNReal)

/-- A holomorphic subbundle of rank `s` of `E|_{X \ Z}` outside a closed complex-analytic subset
`Z` of complex codimension at least `2` (representing a saturated coherent subsheaf of `E` of
rank `s`). -/
structure SingularHolomorphicSubbundle {n r : ℕ} {X : Type*} [TopologicalSpace X]
    {A : ComplexAtlas n X} (E : HolomorphicVectorBundle A r) (s : ℕ) where
  singLocus : Set X
  analytic_codim_two : IsAnalyticCodimAtLeastTwo A singLocus
  Triv : Type
  baseSet : Triv → Set X
  isOpen_baseSet : ∀ σ : Triv, IsOpen (baseSet σ)
  subset_compl : ∀ σ : Triv, baseSet σ ⊆ singLocusᶜ
  cover : ∀ x : X, x ∈ singLocusᶜ → ∃ σ : Triv, x ∈ baseSet σ
  parentTriv : Triv → E.Triv
  subset_parent : ∀ σ : Triv, baseSet σ ⊆ E.baseSet (parentTriv σ)
  frame : Triv → X → Matrix (Fin r) (Fin s) ℂ
  frame_holomorphic :
    ∀ (σ : Triv) (i : A.Chart) (p : Fin r) (q : Fin s),
      DifferentiableOn ℂ (fun z => frame σ ((A.chart i).symm z) p q)
        ((A.chart i).target ∩ (A.chart i).symm ⁻¹' baseSet σ)
  frame_injective :
    ∀ (σ : Triv) (x : X), x ∈ baseSet σ → Function.Injective (frame σ x).mulVec
  frame_compat :
    ∀ (σ τ : Triv) (x : X),
      x ∈ baseSet σ → x ∈ baseSet τ →
        ∃ g : Matrix (Fin s) (Fin s) ℂ,
          E.trans (parentTriv σ) (parentTriv τ) x * frame τ x = frame σ x * g

open scoped Classical in
/-- Pointwise scalar Kähler curvature trace of a singular holomorphic subbundle `S` of `E` with
respect to the restricted Hermitian metric `h|_S`. -/
noncomputable def subbundleScalarTrace {n r s : ℕ} {X : Type*} [TopologicalSpace X]
    {A : ComplexAtlas n X} (ω : KahlerForm A) {E : HolomorphicVectorBundle A r}
    (h : HermitianMetric E) (S : SingularHolomorphicSubbundle E s) (x : X) : ℝ :=
  if hx : x ∈ S.singLocusᶜ then
    let i := (A.cover x).choose
    let σ := (S.cover x hx).choose
    let HS : (Fin n → ℂ) → Matrix (Fin s) (Fin s) ℂ := fun w =>
      let y := (A.chart i).symm w
      (S.frame σ y).conjTranspose * h.mat (S.parentTriv σ) y * S.frame σ y
    (kahlerTraceFromMat ω i HS (A.chart i x)).trace.re
  else 0

/-- Chern-Weil degree `deg_ω(S) = ∫_{X \ Z} c₁(S, h|_S) ∧ ω^{n-1}` of a singular holomorphic
subbundle `S` of `E`. -/
noncomputable def subbundleDegree {n r s : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {A : ComplexAtlas n X} (ω : KahlerForm A)
    {E : HolomorphicVectorBundle A r} (h : HermitianMetric E)
    (S : SingularHolomorphicSubbundle E s) : ℝ :=
  (Nat.factorial (n - 1) : ℝ) *
    ∫ x in S.singLocusᶜ, subbundleScalarTrace ω h S x ∂(kahlerVolumeMeasure ω)

/-- Mumford-Takemoto `ω`-slope stability of `E`: for every coherent saturated subsheaf of rank
`0 < s < r`, its `ω`-slope `deg_ω(S) / s` is strictly smaller than `deg_ω(E) / r`. -/
def IsSlopeStable {n r : ℕ} {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {A : ComplexAtlas n X} (ω : KahlerForm A) (E : HolomorphicVectorBundle A r) : Prop :=
  ∀ (h : HermitianMetric E) (s : ℕ), 0 < s → s < r →
    ∀ S : SingularHolomorphicSubbundle E s,
      IntegrableOn (subbundleScalarTrace ω h S) S.singLocusᶜ (kahlerVolumeMeasure ω) →
        subbundleDegree ω h S / (s : ℝ) < chernOneDegree ω h / (r : ℝ)

/-- Topological Hermitian-Einstein constant `λ = (n / r) · (∫_X c₁(E) ∧ ω^{n-1}) / (∫_X ω^n)`. -/
noncomputable def heConstant {n r : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {A : ComplexAtlas n X} (ω : KahlerForm A)
    {E : HolomorphicVectorBundle A r} (h : HermitianMetric E) : ℝ :=
  ((n : ℝ) / (r : ℝ)) * (chernOneDegree ω h / kahlerTopIntegral ω)

/-- `h` is a Hermitian-Einstein metric on `(E, ω)`: the normalized Kähler trace of its Chern
curvature satisfies `tr_ω((i / 2π) F(E, h)) = λ · Id_E` everywhere on `X`, where
`λ = (n / r) · (∫_X c₁(E) ∧ ω^{n-1}) / (∫_X ω^n)`. -/
def IsHermitianEinstein {n r : ℕ} {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] {A : ComplexAtlas n X} (ω : KahlerForm A)
    {E : HolomorphicVectorBundle A r} (h : HermitianMetric E) : Prop :=
  ∀ (i : A.Chart) (α : E.Triv) (x : X),
    x ∈ (A.chart i).source → x ∈ E.baseSet α →
      kahlerTrace ω h i α x = ((heConstant ω h : ℂ) • (1 : Matrix (Fin r) (Fin r) ℂ))

/-- MathOverflow 251411: Let `E → X` be a stable holomorphic vector bundle over a polarized
complex projective manifold `(X, ω)`. If `E` admits a smooth Hermitian metric `h₀` whose Chern
curvature `F(E, h₀)` is Griffiths non-negative, is every Hermitian-Einstein metric `h` on
`(E, ω)` necessarily also Griffiths non-negative? -/
theorem main :
    ∀ (n r : ℕ), 0 < n → 0 < r →
      ∀ (X : Type) [TopologicalSpace X] [MeasurableSpace X] [BorelSpace X]
        (A : ComplexAtlas n X), IsProjectiveComplexManifold A →
        ∀ (ω : KahlerForm A), IsPolarization ω →
          ∀ (E : HolomorphicVectorBundle A r), IsSlopeStable ω E →
            ∀ (h₀ : HermitianMetric E), IsGriffithsNonneg h₀ →
              ∀ (h : HermitianMetric E), IsHermitianEinstein ω h →
                IsGriffithsNonneg h := by
  sorry

end OMA.S_mo_251411
