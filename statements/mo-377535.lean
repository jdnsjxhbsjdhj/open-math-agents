import Mathlib.Analysis.Calculus.ContDiff.Basic
import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Connected.Basic
import Mathlib.Topology.OpenPartialHomeomorph.Basic

namespace OMA.S_mo_377535

/-- A holomorphic atlas of complex dimension `2` on a topological space `M`. -/
structure ComplexSurfaceAtlas (M : Type) [TopologicalSpace M] where
  Idx : Type
  chart : Idx → OpenPartialHomeomorph M (ℂ × ℂ)
  covers : ∀ p : M, ∃ i : Idx, p ∈ (chart i).source
  holomorphic_transition : ∀ i j : Idx,
    DifferentiableOn ℂ ((chart j) ∘ (chart i).symm)
      ((chart i).target ∩ (chart i).symm ⁻¹' (chart j).source)

/-- `A` is a nonempty closed smooth `2`-dimensional real embedded submanifold without boundary of
the complex `2`-manifold `(M, atlas)`, defined by smooth real `4`-dimensional slice charts
compatible with `atlas`. -/
def IsClosedReal2Submanifold {M : Type} [TopologicalSpace M]
    (atlas : ComplexSurfaceAtlas M) (A : Set M) : Prop :=
  A.Nonempty ∧
  IsClosed A ∧
  ∀ p ∈ A, ∃ ψ : OpenPartialHomeomorph M (Fin 4 → ℝ),
    p ∈ ψ.source ∧
    (∀ i : atlas.Idx,
      ContDiffOn ℝ (⊤ : ℕ∞) (ψ ∘ (atlas.chart i).symm)
        ((atlas.chart i).target ∩ (atlas.chart i).symm ⁻¹' ψ.source)) ∧
    (∀ i : atlas.Idx,
      ContDiffOn ℝ (⊤ : ℕ∞) ((atlas.chart i) ∘ ψ.symm)
        (ψ.target ∩ ψ.symm ⁻¹' (atlas.chart i).source)) ∧
    ∀ q ∈ ψ.source, q ∈ A ↔ ψ q 2 = 0 ∧ ψ q 3 = 0

/-- A (saturated) singular holomorphic foliation by complex curves on a `2`-dimensional holomorphic
manifold `(M, atlas)`, given by a covering family of local holomorphic vector fields with isolated
(codimension `>= 2`) zeros that agree on overlaps up to nowhere-vanishing holomorphic factors. -/
structure SingularHolomorphicFoliation {M : Type} [TopologicalSpace M]
    (atlas : ComplexSurfaceAtlas M) where
  Idx : Type
  chartIdx : Idx → atlas.Idx
  dom : Idx → Set M
  isOpen_dom : ∀ α : Idx, IsOpen (dom α)
  dom_sub : ∀ α : Idx, dom α ⊆ (atlas.chart (chartIdx α)).source
  covers : ∀ p : M, ∃ α : Idx, p ∈ dom α
  vec : Idx → ℂ × ℂ → ℂ × ℂ
  holomorphic_vec : ∀ α : Idx,
    DifferentiableOn ℂ (vec α) ((atlas.chart (chartIdx α)) '' dom α)
  isolated_zeros : ∀ α : Idx,
    ∀ z ∈ (atlas.chart (chartIdx α)) '' dom α, vec α z = 0 →
      ∃ r : ℝ, 0 < r ∧
        ∀ w ∈ (atlas.chart (chartIdx α)) '' dom α, dist w z < r → vec α w = 0 → w = z
  compat : ∀ α β : Idx,
    let U := (atlas.chart (chartIdx α)) '' (dom α ∩ dom β)
    ∃ g : ℂ × ℂ → ℂ,
      DifferentiableOn ℂ g U ∧
      (∀ z ∈ U, g z ≠ 0) ∧
      ∀ z ∈ U,
        fderiv ℂ ((atlas.chart (chartIdx β)) ∘ (atlas.chart (chartIdx α)).symm) z (vec α z) =
          g z • vec β (atlas.chart (chartIdx β) ((atlas.chart (chartIdx α)).symm z))

/-- The singular locus `Sing(F)` of a singular holomorphic foliation `F`. -/
def singSet {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    (F : SingularHolomorphicFoliation atlas) : Set M :=
  {p : M | ∃ α : F.Idx, p ∈ F.dom α ∧ F.vec α (atlas.chart (F.chartIdx α) p) = 0}

/-- The regular locus `M \ Sing(F)` of a singular holomorphic foliation `F`. -/
def regSet {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    (F : SingularHolomorphicFoliation atlas) : Set M :=
  (singSet F)ᶜ

/-- A holomorphic foliated (flow-box) chart `phi` for `F` on `M \ Sing(F)`, straightening the
leaves locally to horizontal slices `{w : w.2 = const}`. -/
def IsFoliatedChart {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    (F : SingularHolomorphicFoliation atlas) (φ : OpenPartialHomeomorph M (ℂ × ℂ)) : Prop :=
  φ.source ⊆ regSet F ∧
  (∀ i : atlas.Idx,
    DifferentiableOn ℂ (φ ∘ (atlas.chart i).symm)
      ((atlas.chart i).target ∩ (atlas.chart i).symm ⁻¹' φ.source)) ∧
  (∀ i : atlas.Idx,
    DifferentiableOn ℂ ((atlas.chart i) ∘ φ.symm)
      (φ.target ∩ φ.symm ⁻¹' (atlas.chart i).source)) ∧
  ∀ (α : F.Idx), ∀ w ∈ φ.target, φ.symm w ∈ F.dom α →
    ∃ c : ℂ,
      fderiv ℂ ((atlas.chart (F.chartIdx α)) ∘ φ.symm) w (1, 0) =
        c • F.vec α (atlas.chart (F.chartIdx α) (φ.symm w))

/-- A plaque of `F`: a connected open horizontal slice in a holomorphic foliated chart. -/
def IsPlaque {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    (F : SingularHolomorphicFoliation atlas) (P : Set M) : Prop :=
  ∃ (φ : OpenPartialHomeomorph M (ℂ × ℂ)) (V : Set ℂ) (c : ℂ),
    IsFoliatedChart F φ ∧
    IsOpen V ∧
    IsConnected V ∧
    V ×ˢ ({c} : Set ℂ) ⊆ φ.target ∧
    P = φ.symm '' (V ×ˢ ({c} : Set ℂ))

/-- Plaque-chain equivalence on `M \ Sing(F)`. -/
def PlaqueConnected {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    (F : SingularHolomorphicFoliation atlas) (p q : M) : Prop :=
  p ∈ regSet F ∧ q ∈ regSet F ∧
    ∃ (k : ℕ) (P : Fin (k + 1) → Set M),
      (∀ s : Fin (k + 1), IsPlaque F (P s)) ∧
      p ∈ P 0 ∧
      q ∈ P (Fin.last k) ∧
      ∀ s : Fin k, (P s.castSucc ∩ P s.succ).Nonempty

/-- A (regular) leaf of the singular holomorphic foliation `F`. -/
def IsLeaf {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    (F : SingularHolomorphicFoliation atlas) (L : Set M) : Prop :=
  ∃ p ∈ regSet F, L = {q : M | PlaqueConnected F p q}

/-- A continuous loop `gamma : [0, 1] -> L` based at `p` in the leaf topology of `L` (continuous in
`M` and locally contained in plaques of `F`). -/
def IsLeafLoop {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    (F : SingularHolomorphicFoliation atlas) (L : Set M) (p : M) (γ : ℝ → M) : Prop :=
  ContinuousOn γ (Set.Icc 0 1) ∧
  γ 0 = p ∧
  γ 1 = p ∧
  (∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ L) ∧
  ∀ t ∈ Set.Icc (0 : ℝ) 1, ∃ (δ : ℝ) (P : Set M),
    0 < δ ∧ IsPlaque F P ∧
      ∀ s ∈ Set.Icc (0 : ℝ) 1, |s - t| < δ → γ s ∈ P

/-- A local holomorphic transversal `sigma : B(0, r) -> M \ Sing(F)` to `F` centered at `p`. -/
def IsHolomorphicTransversal {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    (F : SingularHolomorphicFoliation atlas) (p : M) (σ : ℂ → M) (r : ℝ) : Prop :=
  0 < r ∧
  σ 0 = p ∧
  ContinuousOn σ (Metric.ball 0 r) ∧
  (∀ z ∈ Metric.ball (0 : ℂ) r, σ z ∈ regSet F) ∧
  (∀ i : atlas.Idx,
    DifferentiableOn ℂ ((atlas.chart i) ∘ σ)
      (Metric.ball 0 r ∩ σ ⁻¹' (atlas.chart i).source)) ∧
  ∀ α : F.Idx, p ∈ F.dom α →
    ∀ c : ℂ,
      deriv ((atlas.chart (F.chartIdx α)) ∘ σ) 0 ≠
        c • F.vec α (atlas.chart (F.chartIdx α) p)

/-- `h` is a holomorphic holonomy return map on the transversal `(sigma, r)` obtained by analytic
plaque continuation along the leaf loop `gamma` through a chain of holomorphic foliated charts. -/
def IsHolonomyMap {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    (F : SingularHolomorphicFoliation atlas) (γ : ℝ → M)
    (σ : ℂ → M) (r : ℝ) (h : ℂ → ℂ) : Prop :=
  ∃ (δ : ℝ) (m : ℕ) (t : Fin (m + 1) → ℝ) (φ : Fin m → OpenPartialHomeomorph M (ℂ × ℂ))
    (u : Fin (m + 1) → ℂ → M),
    0 < δ ∧ δ ≤ r ∧
    t 0 = 0 ∧ t (Fin.last m) = 1 ∧ StrictMono t ∧
    DifferentiableOn ℂ h (Metric.ball 0 δ) ∧
    h 0 = 0 ∧
    (∀ z ∈ Metric.ball (0 : ℂ) δ, h z ∈ Metric.ball (0 : ℂ) r) ∧
    (∀ j : Fin m, IsFoliatedChart F (φ j)) ∧
    (∀ j : Fin m, ∀ s ∈ Set.Icc (t j.castSucc) (t j.succ), γ s ∈ (φ j).source) ∧
    (∀ j : Fin m, ∀ s ∈ Set.Icc (t j.castSucc) (t j.succ),
      (φ j (γ s)).2 = (φ j (γ (t j.castSucc))).2) ∧
    (∀ k : Fin (m + 1), ContinuousOn (u k) (Metric.ball 0 δ)) ∧
    (∀ k : Fin (m + 1), u k 0 = γ (t k)) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) δ, u 0 z = σ z) ∧
    (∀ z ∈ Metric.ball (0 : ℂ) δ, u (Fin.last m) z = σ (h z)) ∧
    ∀ j : Fin m, ∀ z ∈ Metric.ball (0 : ℂ) δ,
      u j.castSucc z ∈ (φ j).source ∧
      u j.succ z ∈ (φ j).source ∧
      (φ j (u j.castSucc z)).2 = (φ j (u j.succ z)).2

/-- A leaf `L` of `F` has non-trivial holonomy if some leaf loop in `L` induces a holonomy return
map whose germ at `0` is not the identity. -/
def HasNontrivialHolonomy {M : Type} [TopologicalSpace M] {atlas : ComplexSurfaceAtlas M}
    (F : SingularHolomorphicFoliation atlas) (L : Set M) : Prop :=
  ∃ (p : M) (γ : ℝ → M) (σ : ℂ → M) (r : ℝ) (h : ℂ → ℂ),
    p ∈ L ∧
    IsLeafLoop F L p γ ∧
    IsHolomorphicTransversal F p σ r ∧
    IsHolonomyMap F γ σ r h ∧
    ¬ (h =ᶠ[nhds (0 : ℂ)] id)

/-- There exists a `2`-dimensional holomorphic manifold `M` with a closed `2`-dimensional real
submanifold `A` of `M` such that for every singular holomorphic foliation `F` of `M`, every leaf of
`F` with non-trivial holonomy intersects `A`. -/
theorem main :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : SecondCountableTopology M)
      (_ : ConnectedSpace M) (atlas : ComplexSurfaceAtlas M) (A : Set M),
      IsClosedReal2Submanifold atlas A ∧
      ∀ (F : SingularHolomorphicFoliation atlas) (L : Set M),
        IsLeaf F L → HasNontrivialHolonomy F L → (L ∩ A).Nonempty := by
  sorry

end OMA.S_mo_377535
