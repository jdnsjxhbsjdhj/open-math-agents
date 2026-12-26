import Mathlib

/-!
# De Rham relative cohomology and number of critical points

Let `M` be a smooth paracompact manifold without boundary, `f ∈ C^∞(M)`, and
`f^c = {x ∈ M | f x ≤ c}`. Assume that `(f, M)` satisfies the Palais-Smale condition (for
every sequence `x_i` in `M`, if `|f(x_i)|` is bounded and `‖df(x_i)‖ → 0` then `x_i` has a
subsequence converging to a critical point of `f`). Let `N` be a compact smooth manifold
without boundary such that `H^*(N) ≅ H^*(f^b, f^a)` in de Rham (relative) cohomology, where
`b > a` and `f⁻¹(a)` is nonempty and contains no critical points of `f`.

Does there always exist `g ∈ C^∞(N)` such that the number of critical points of `g` is less
than or equal to the number of critical points of `f` in `f^b \ f^a`?

Source: https://mathoverflow.net/questions/258503
-/

namespace OMA.S_mo_258503

/-- Standard `d`-dimensional Euclidean model space `ℝ^d`. -/
abbrev Euc (d : ℕ) : Type :=
  EuclideanSpace ℝ (Fin d)

/-- Boundaryless model with corners on `ℝ^d`. -/
noncomputable abbrev eucModel (d : ℕ) : ModelWithCorners ℝ (Euc d) (Euc d) :=
  modelWithCornersSelf ℝ (Euc d)

/-- Sublevel set `f^c = {x ∈ M | f x ≤ c}`. -/
def sublevelSet {M : Type} (f : M → ℝ) (c : ℝ) : Set M :=
  {x : M | f x ≤ c}

/-- A point `x ∈ M` is a critical point of `f : M → ℝ` if its differential vanishes at `x`. -/
def IsCriticalPoint (m : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    (f : M → ℝ) (x : M) : Prop :=
  mfderiv (eucModel m) (modelWithCornersSelf ℝ ℝ) f x = 0

/-- A smooth Riemannian metric on a boundaryless smooth `m`-manifold `M`. -/
structure RiemannianMetric (m : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Euc m) M] : Type where
  inner : (x : M) → TangentSpace (eucModel m) x →ₗ[ℝ] TangentSpace (eucModel m) x →ₗ[ℝ] ℝ
  symm : ∀ (x : M) (u v : TangentSpace (eucModel m) x), inner x u v = inner x v u
  pos : ∀ (x : M) (u : TangentSpace (eucModel m) x), u ≠ 0 → 0 < inner x u u
  smooth : ∀ e ∈ atlas (Euc m) M, ∀ i j : Fin m,
    ContDiffOn ℝ (⊤ : ℕ∞)
      (fun y => inner (e.symm y)
        (mfderiv (eucModel m) (eucModel m) e.symm y (EuclideanSpace.single i 1))
        (mfderiv (eucModel m) (eucModel m) e.symm y (EuclideanSpace.single j 1)))
      e.target

/-- Dual Riemannian operator norm `‖df(x)‖_g` of the differential of `f` at `x`. -/
noncomputable def differentialNorm (m : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc m) M] (g : RiemannianMetric m M) (f : M → ℝ) (x : M) : ℝ :=
  sSup ((fun v => |mfderiv (eucModel m) (modelWithCornersSelf ℝ ℝ) f x v|) ''
    {v : TangentSpace (eucModel m) x | g.inner x v v ≤ 1})

/-- Palais-Smale condition for `(f, M)` with respect to `g`: every sequence with `|f(x_i)|`
bounded and `‖df(x_i)‖_g → 0` has a subsequence converging to a critical point of `f`. -/
def IsPalaisSmale (m : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Euc m) M]
    (g : RiemannianMetric m M) (f : M → ℝ) : Prop :=
  ∀ u : ℕ → M,
    (∃ C : ℝ, ∀ i : ℕ, |f (u i)| ≤ C) →
    Filter.Tendsto (fun i => differentialNorm m g f (u i)) Filter.atTop (nhds 0) →
    ∃ (φ : ℕ → ℕ) (p : M), StrictMono φ ∧ IsCriticalPoint m f p ∧
      Filter.Tendsto (u ∘ φ) Filter.atTop (nhds p)

/-- Pointwise alternating covariant `k`-forms on a `d`-manifold `M`. -/
abbrev RawForm (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc d) M]
    (k : ℕ) : Type :=
  (x : M) → TangentSpace (eucModel d) x [⋀^Fin k]→L[ℝ] ℝ

/-- Local coordinate pullback `(e⁻¹)* ω` of a `k`-form `ω` in a chart `e`. -/
noncomputable def chartForm (d k : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] (e : OpenPartialHomeomorph M (Euc d))
    (ω : RawForm d M k) (y : Euc d) : Euc d [⋀^Fin k]→L[ℝ] ℝ :=
  (ω (e.symm y)).compContinuousLinearMap (mfderiv (eucModel d) (eucModel d) e.symm y)

/-- Smoothness of a differential `k`-form `ω` on a subset `U ⊆ M` in all atlas charts. -/
def IsSmoothFormOn (d k : ℕ) {M : Type} [TopologicalSpace M] [ChartedSpace (Euc d) M]
    (U : Set M) (ω : RawForm d M k) : Prop :=
  ∀ e ∈ atlas (Euc d) M, ContDiffOn ℝ (⊤ : ℕ∞) (chartForm d k e ω) (e.symm ⁻¹' U ∩ e.target)

/-- Exterior derivative `dω` of a differential `k`-form `ω` on a smooth `d`-manifold `M`. -/
noncomputable def extDerivForm (d k : ℕ) {M : Type} [TopologicalSpace M]
    [ChartedSpace (Euc d) M] (ω : RawForm d M k) : RawForm d M (k + 1) :=
  fun x =>
    (extDeriv (chartForm d k (chartAt (Euc d) x) ω)
      (chartAt (Euc d) x x)).compContinuousLinearMap
      (mfderiv (eucModel d) (eucModel d) (chartAt (Euc d) x) x)

/-- Global closed smooth `k`-forms on `N`. -/
def closedForms (d : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (Euc d) N]
    (k : ℕ) : Set (RawForm d N k) :=
  {ω | IsSmoothFormOn d k Set.univ ω ∧ extDerivForm d k ω = 0}

/-- Global exact smooth `k`-forms on `N` (with `{0}` in degree `0`). -/
def exactForms (d : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (Euc d) N] :
    (k : ℕ) → Set (RawForm d N k)
  | 0 => {0}
  | k + 1 => {ω | ∃ η : RawForm d N k,
      IsSmoothFormOn d k Set.univ η ∧ ω = extDerivForm d k η}

/-- Subquotient real vector space `span_ℝ(Z) / (span_ℝ(Z) ∩ span_ℝ(B))`. -/
abbrev SubQuot {V : Type} [AddCommGroup V] [Module ℝ V] (Z B : Set V) : Type :=
  ↥(Submodule.span ℝ Z) ⧸ (Submodule.span ℝ B).comap (Submodule.span ℝ Z).subtype

/-- The `k`-th de Rham cohomology vector space `H^k_dR(N)` of a smooth `d`-manifold `N`. -/
abbrev DeRhamCohomology (d : ℕ) (N : Type) [TopologicalSpace N] [ChartedSpace (Euc d) N]
    (k : ℕ) : Type :=
  SubQuot (closedForms d N k) (exactForms d N k)

/-- Relative de Rham `0`-cocycles for `(B, A)`: smooth `0`-forms closed on an open
neighborhood of `B` and vanishing on an open neighborhood of `A`. -/
def relClosedZero (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc d) M]
    (B A : Set M) : Set (RawForm d M 0) :=
  {ω | (∃ U : Set M, IsOpen U ∧ B ⊆ U ∧ IsSmoothFormOn d 0 U ω ∧
          ∀ x ∈ U, extDerivForm d 0 ω x = 0) ∧
       (∃ V : Set M, IsOpen V ∧ A ⊆ V ∧ ∀ x ∈ V, ω x = 0)}

/-- Zero-germ `0`-forms vanishing on an open neighborhood of `B`. -/
def relExactZero (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc d) M]
    (B : Set M) : Set (RawForm d M 0) :=
  {ω | ∃ U : Set M, IsOpen U ∧ B ⊆ U ∧ ∀ x ∈ U, ω x = 0}

/-- Bott-Tu mapping-cone relative `(k + 1)`-cocycles `(ω, θ) ∈ Ω^{k+1}(B) × Ω^k(A)` with
`d(ω, θ) = (dω, ω|_A - dθ) = 0` on open neighborhoods of `B` and `A`. -/
def relClosedSucc (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc d) M]
    (B A : Set M) (k : ℕ) : Set (RawForm d M (k + 1) × RawForm d M k) :=
  {p | (∃ U : Set M, IsOpen U ∧ B ⊆ U ∧ IsSmoothFormOn d (k + 1) U p.1 ∧
          ∀ x ∈ U, extDerivForm d (k + 1) p.1 x = 0) ∧
       (∃ V : Set M, IsOpen V ∧ A ⊆ V ∧ IsSmoothFormOn d k V p.2 ∧
          ∀ x ∈ V, p.1 x = extDerivForm d k p.2 x)}

/-- Bott-Tu mapping-cone relative `(k + 1)`-coboundaries (modulo forms vanishing on open
neighborhoods of `B` and `A`). -/
def relExactSucc (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc d) M]
    (B A : Set M) : (k : ℕ) → Set (RawForm d M (k + 1) × RawForm d M k)
  | 0 => {p | ∃ (α : RawForm d M 0) (U V : Set M),
      IsOpen U ∧ B ⊆ U ∧ IsSmoothFormOn d 0 U α ∧
      (∀ x ∈ U, p.1 x = extDerivForm d 0 α x) ∧
      IsOpen V ∧ A ⊆ V ∧ (∀ x ∈ V, p.2 x = α x)}
  | j + 1 => {p | ∃ (α : RawForm d M (j + 1)) (β : RawForm d M j) (U V : Set M),
      IsOpen U ∧ B ⊆ U ∧ IsSmoothFormOn d (j + 1) U α ∧
      (∀ x ∈ U, p.1 x = extDerivForm d (j + 1) α x) ∧
      IsOpen V ∧ A ⊆ V ∧ IsSmoothFormOn d j V β ∧
      (∀ x ∈ V, p.2 x = α x - extDerivForm d j β x)}

/-- The `k`-th relative de Rham cohomology vector space `H^k_dR(B, A)` of a pair `A ⊆ B` in
a smooth `d`-manifold `M`, via the Bott-Tu mapping cone on overneighborhood forms. -/
def RelDeRhamCohomology (d : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc d) M]
    (B A : Set M) : ℕ → Type
  | 0 => SubQuot (relClosedZero d M B A) (relExactZero d M B)
  | k + 1 => SubQuot (relClosedSucc d M B A k) (relExactSucc d M B A k)

/-- Additive group structure on `RelDeRhamCohomology d M B A k`. -/
noncomputable instance instAddCommGroupRelDeRham (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Euc d) M] (B A : Set M) :
    (k : ℕ) → AddCommGroup (RelDeRhamCohomology d M B A k)
  | 0 => inferInstanceAs (AddCommGroup (SubQuot (relClosedZero d M B A) (relExactZero d M B)))
  | k + 1 => inferInstanceAs
      (AddCommGroup (SubQuot (relClosedSucc d M B A k) (relExactSucc d M B A k)))

/-- Real vector space structure on `RelDeRhamCohomology d M B A k`. -/
noncomputable instance instModuleRelDeRham (d : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Euc d) M] (B A : Set M) :
    (k : ℕ) → Module ℝ (RelDeRhamCohomology d M B A k)
  | 0 => inferInstanceAs (Module ℝ (SubQuot (relClosedZero d M B A) (relExactZero d M B)))
  | k + 1 => inferInstanceAs
      (Module ℝ (SubQuot (relClosedSucc d M B A k) (relExactSucc d M B A k)))

theorem main :
    ∀ (m n : ℕ)
      (M : Type) [TopologicalSpace M] [T2Space M] [ParacompactSpace M]
      [ChartedSpace (Euc m) M] [IsManifold (eucModel m) (⊤ : ℕ∞) M]
      (gM : RiemannianMetric m M) (f : M → ℝ),
      ContMDiff (eucModel m) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) f →
      IsPalaisSmale m gM f →
      ∀ a b : ℝ, a < b →
      (f ⁻¹' {a}).Nonempty →
      (∀ x ∈ f ⁻¹' {a}, ¬ IsCriticalPoint m f x) →
      ∀ (N : Type) [TopologicalSpace N] [T2Space N] [CompactSpace N] [Nonempty N]
        [ChartedSpace (Euc n) N] [IsManifold (eucModel n) (⊤ : ℕ∞) N],
      (∀ k : ℕ, Nonempty (DeRhamCohomology n N k ≃ₗ[ℝ]
        RelDeRhamCohomology m M (sublevelSet f b) (sublevelSet f a) k)) →
      ∃ g : N → ℝ,
        ContMDiff (eucModel n) (modelWithCornersSelf ℝ ℝ) (⊤ : ℕ∞) g ∧
        {y : N | IsCriticalPoint n g y}.encard ≤
          {x : M | x ∈ sublevelSet f b \ sublevelSet f a ∧
            IsCriticalPoint m f x}.encard := by
  sorry

end OMA.S_mo_258503
