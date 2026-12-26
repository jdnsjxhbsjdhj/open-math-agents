import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.MFDeriv.Basic
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.LinearAlgebra.Alternating.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.SetTheory.Cardinal.Basic
import Mathlib.Topology.Connected.PathConnected

/-!
# 1-parameter family of minimal embeddings and the maximum principle

Source: https://mathoverflow.net/questions/406599

Let `M` be a closed (compact, connected, boundaryless) orientable smooth `3`-manifold, let `g_t`
(`t ∈ ℝ`) be a smooth `1`-parameter family of Riemannian metrics on `M`, and let `P ⊆ M` be a
fixed closed orientable embedded smooth surface that is minimal with respect to `g_t` for every
`t ∈ ℝ`. Let `Σ_t` (`t ∈ ℝ`) be a smooth `1`-parameter family of embedded minimal normal graphs
over `P` with respect to `g_t`, i.e., `Σ_t = {exp_p^{g_t}(f_t(p) N_t(p)) : p ∈ P}` for a smooth
unit normal field `N_t` along `P` (with respect to `g_t`) and a smooth family `f_t : P → ℝ`, with
each `Σ_t` minimally embedded in `(M, g_t)`.

Question: If `Σ_0 = P` and `Σ_t ≠ P` for all `t ≠ 0`, is the number of connected components of
`Q_t := P \ Σ_t` constant for `t ≠ 0`?
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_406599

/-- Standard `n`-dimensional Euclidean model space `ℝⁿ`. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Orientability of a smooth `n`-manifold without boundary, expressed via the existence of a
smooth nowhere-vanishing differential `n`-form. -/
def IsOrientableManifold (n : ℕ) (X : Type) [TopologicalSpace X]
    [ChartedSpace (Euc n) X] : Prop :=
  ∃ vol : ∀ p : X, TangentSpace (𝓡 n) p [⋀^Fin n]→ₗ[ℝ] ℝ,
    (∀ p : X, vol p ≠ 0) ∧
    ∀ p₀ : X, ContDiffAt ℝ ∞
      (fun x : Euc n =>
        vol ((chartAt (Euc n) p₀).symm x)
          (fun i : Fin n =>
            mfderiv (𝓡 n) (𝓡 n) (chartAt (Euc n) p₀).symm x (EuclideanSpace.single i 1)))
      (chartAt (Euc n) p₀ p₀)

/-- A smooth `1`-parameter family of Riemannian metrics `g_t` (`t ∈ ℝ`) on a smooth `3`-manifold
`M`. -/
structure RiemannianMetricFamily (M : Type) [TopologicalSpace M]
    [ChartedSpace (Euc 3) M] where
  /-- Pointwise inner product `g_t(p)` on `T_p M`. -/
  inner : ℝ → ∀ p : M, TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] ℝ
  /-- Symmetry of `g_t(p)`. -/
  symm : ∀ (t : ℝ) (p : M) (u v : TangentSpace (𝓡 3) p), inner t p u v = inner t p v u
  /-- Positive-definiteness of `g_t(p)`. -/
  pos : ∀ (t : ℝ) (p : M) (v : TangentSpace (𝓡 3) p), v ≠ 0 → 0 < inner t p v v
  /-- Smoothness of the metric components `g_{ij}(t, x)` in `(t, p)`. -/
  smooth : ∀ (t₀ : ℝ) (p₀ : M) (i j : Fin 3), ContDiffAt ℝ ∞
    (fun tx : ℝ × Euc 3 =>
      inner tx.1 ((chartAt (Euc 3) p₀).symm tx.2)
        (mfderiv (𝓡 3) (𝓡 3) (chartAt (Euc 3) p₀).symm tx.2 (EuclideanSpace.single i 1))
        (mfderiv (𝓡 3) (𝓡 3) (chartAt (Euc 3) p₀).symm tx.2 (EuclideanSpace.single j 1)))
    (t₀, chartAt (Euc 3) p₀ p₀)

/-- A smooth embedding (smooth injective topological embedding and immersion) of a `2`-manifold
`S` into a `3`-manifold `M`. -/
def IsSmoothSurfaceEmbedding (S M : Type) [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace M] [ChartedSpace (Euc 3) M] (ι : S → M) : Prop :=
  ContMDiff (𝓡 2) (𝓡 3) ∞ ι ∧ Topology.IsEmbedding ι ∧
    ∀ q : S, Function.Injective (mfderiv (𝓡 2) (𝓡 3) ι q)

/-- A subset `Sigma ⊆ M` is a closed (compact, connected, boundaryless) orientable embedded smooth
surface in `M`. -/
def IsClosedOrientableSurface (M : Type) [TopologicalSpace M] [ChartedSpace (Euc 3) M]
    (Sigma : Set M) : Prop :=
  ∃ (S : Type) (_ : TopologicalSpace S) (_ : T2Space S) (_ : SecondCountableTopology S)
    (_ : CompactSpace S) (_ : ConnectedSpace S) (_ : ChartedSpace (Euc 2) S)
    (_ : IsManifold (𝓡 2) ∞ S) (ι : S → M),
    IsOrientableManifold 2 S ∧ IsSmoothSurfaceEmbedding S M ι ∧ Set.range ι = Sigma

/-- Riemannian area density `√(E G - F²)` of a map `φ : ℝ² → M` at `u ∈ ℝ²`. -/
noncomputable def areaDensity {M : Type} [TopologicalSpace M] [ChartedSpace (Euc 3) M]
    (g : ∀ p : M, TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] ℝ)
    (φ : Euc 2 → M) (u : Euc 2) : ℝ :=
  let v₀ := mfderiv (𝓡 2) (𝓡 3) φ u (EuclideanSpace.single 0 1)
  let v₁ := mfderiv (𝓡 2) (𝓡 3) φ u (EuclideanSpace.single 1 1)
  Real.sqrt (g (φ u) v₀ v₀ * g (φ u) v₁ v₁ - g (φ u) v₀ v₁ ^ 2)

/-- An embedded surface `Sigma ⊆ M` is minimal with respect to `g` (vanishing first variation of
area under every compactly supported smooth ambient variation of any local parametrization). -/
def IsMinimalSurface {M : Type} [TopologicalSpace M] [ChartedSpace (Euc 3) M]
    (g : ∀ p : M, TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] ℝ)
    (Sigma : Set M) : Prop :=
  ∀ (U K : Set (Euc 2)) (ψ : Euc 2 → M) (Φ : ℝ × Euc 2 → M) (δ : ℝ),
    IsOpen U → IsCompact K → K ⊆ U → 0 < δ →
    ContMDiffOn (𝓡 2) (𝓡 3) ∞ ψ U →
    Set.InjOn ψ U →
    (∀ u ∈ U, ψ u ∈ Sigma ∧ Function.Injective (mfderiv (𝓡 2) (𝓡 3) ψ u)) →
    ContMDiffOn (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ Φ (Set.Ioo (-δ) δ ×ˢ U) →
    (∀ u ∈ U, Φ (0, u) = ψ u) →
    (∀ s ∈ Set.Ioo (-δ) δ, ∀ u ∈ U, u ∉ K → Φ (s, u) = ψ u) →
    HasDerivAt (fun s : ℝ => ∫ u in K, areaDensity g (fun x => Φ (s, x)) u) 0 0

/-- A smooth curve `γ : ℝ → M` is a `g`-geodesic on `[0, 1]` (critical point of the `g`-energy
functional under all smooth proper variations fixing `γ(0)` and `γ(1)`). -/
def IsGeodesicOnUnitInterval {M : Type} [TopologicalSpace M] [ChartedSpace (Euc 3) M]
    (g : ∀ p : M, TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] ℝ)
    (γ : ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ) (𝓡 3) ∞ γ ∧
    ∀ (Γ : ℝ × ℝ → M) (δ : ℝ),
      0 < δ →
      ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓡 3) ∞ Γ
        (Set.Ioo (-δ) δ ×ˢ Set.Ioo (-δ) (1 + δ)) →
      (∀ τ ∈ Set.Icc (0 : ℝ) 1, Γ (0, τ) = γ τ) →
      (∀ r ∈ Set.Ioo (-δ) δ, Γ (r, 0) = γ 0 ∧ Γ (r, 1) = γ 1) →
      HasDerivAt
        (fun r : ℝ => ∫ τ in Set.Icc (0 : ℝ) 1,
          let w := mfderiv 𝓘(ℝ, ℝ) (𝓡 3) (fun θ => Γ (r, θ)) τ (1 : ℝ)
          g (Γ (r, τ)) w w)
        0 0

/-- The relation `y = exp_p^g(v)`: there is a `g`-geodesic `γ` on `[0, 1]` with `γ(0) = p`,
`γ'(0) = v`, and `γ(1) = y`. -/
def IsExpMapTo {M : Type} [TopologicalSpace M] [ChartedSpace (Euc 3) M]
    (g : ∀ p : M, TangentSpace (𝓡 3) p →ₗ[ℝ] TangentSpace (𝓡 3) p →ₗ[ℝ] ℝ)
    (p : M) (v : TangentSpace (𝓡 3) p) (y : M) : Prop :=
  ∃ (γ : ℝ → M) (h0 : γ 0 = p),
    IsGeodesicOnUnitInterval g γ ∧ h0 ▸ mfderiv 𝓘(ℝ, ℝ) (𝓡 3) γ 0 (1 : ℝ) = v ∧ γ 1 = y

/-- A smooth `1`-parameter family of `g_t`-unit normal vector fields `N_t` along the embedded
surface `ι : S → M`. -/
def IsSmoothUnitNormalFamily {S M : Type}
    [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ∞ M]
    (g : RiemannianMetricFamily M) (ι : S → M)
    (N : ℝ → ∀ q : S, TangentSpace (𝓡 3) (ι q)) : Prop :=
  (∀ (t : ℝ) (q : S), g.inner t (ι q) (N t q) (N t q) = 1) ∧
  (∀ (t : ℝ) (q : S) (w : TangentSpace (𝓡 2) q),
    g.inner t (ι q) (N t q) (mfderiv (𝓡 2) (𝓡 3) ι q w) = 0) ∧
  ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3).tangent ∞
    (fun tq : ℝ × S => (⟨ι tq.2, N tq.1 tq.2⟩ : TangentBundle (𝓡 3) M))

/-- `Sigma : ℝ → Set M` is a smooth `1`-parameter family of embedded minimal normal graphs
`Σ_t = {exp_p^{g_t}(f_t(p) N_t(p)) : p ∈ P}` over `P = range ι` with respect to `g_t`. -/
def IsMinimalNormalGraphFamily {S M : Type}
    [TopologicalSpace S] [ChartedSpace (Euc 2) S]
    [TopologicalSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ∞ M]
    (g : RiemannianMetricFamily M) (ι : S → M) (Sigma : ℝ → Set M) : Prop :=
  ∃ (N : ℝ → ∀ q : S, TangentSpace (𝓡 3) (ι q)) (f : ℝ × S → ℝ) (Ψ : ℝ × S → M),
    IsSmoothUnitNormalFamily g ι N ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞ f ∧
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 2)) (𝓡 3) ∞ Ψ ∧
    (∀ (t : ℝ) (q : S), IsExpMapTo (g.inner t) (ι q) (f (t, q) • N t q) (Ψ (t, q))) ∧
    (∀ t : ℝ, IsSmoothSurfaceEmbedding S M (fun q => Ψ (t, q))) ∧
    (∀ t : ℝ, Sigma t =
      {y : M | ∃ q : S, IsExpMapTo (g.inner t) (ι q) (f (t, q) • N t q) y}) ∧
    (∀ t : ℝ, IsClosedOrientableSurface M (Sigma t) ∧ IsMinimalSurface (g.inner t) (Sigma t))

/-- For every closed orientable smooth `3`-manifold `M`, smooth `1`-parameter family of Riemannian
metrics `g_t` on `M`, fixed closed orientable embedded surface `P ⊆ M` minimal for each `g_t`, and
smooth `1`-parameter family of embedded minimal normal graphs `Σ_t` over `P` (with respect to
`g_t`) satisfying `Σ_0 = P` and `Σ_t ≠ P` for all `t ≠ 0`, the number of connected components of
`P \ Σ_t` is constant for `t ≠ 0`. -/
theorem main :
    ∀ (M : Type) [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
      [CompactSpace M] [ConnectedSpace M] [ChartedSpace (Euc 3) M] [IsManifold (𝓡 3) ∞ M],
    IsOrientableManifold 3 M →
    ∀ (g : RiemannianMetricFamily M)
      (S : Type) [TopologicalSpace S] [T2Space S] [SecondCountableTopology S]
      [CompactSpace S] [ConnectedSpace S] [ChartedSpace (Euc 2) S] [IsManifold (𝓡 2) ∞ S],
    IsOrientableManifold 2 S →
    ∀ (ι : S → M), IsSmoothSurfaceEmbedding S M ι →
    (∀ t : ℝ, IsMinimalSurface (g.inner t) (Set.range ι)) →
    ∀ (Sigma : ℝ → Set M), IsMinimalNormalGraphFamily g ι Sigma →
    Sigma 0 = Set.range ι →
    (∀ t : ℝ, t ≠ 0 → Sigma t ≠ Set.range ι) →
    ∀ t₁ t₂ : ℝ, t₁ ≠ 0 → t₂ ≠ 0 →
      Cardinal.mk (ConnectedComponents ↥(Set.range ι \ Sigma t₁)) =
        Cardinal.mk (ConnectedComponents ↥(Set.range ι \ Sigma t₂)) := by
  sorry

end OMA.S_mo_406599
