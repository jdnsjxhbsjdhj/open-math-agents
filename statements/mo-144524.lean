import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Geometry.Manifold.Instances.Real
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Are Sasakian metrics (associated to bumpy metrics) bumpy?

Source: https://mathoverflow.net/questions/144524

A Riemannian metric on a compact smooth manifold is bumpy if along every nontrivial closed
geodesic (including iterates), every periodic Jacobi field (equivalently, every element of the
nullspace of the Hessian of the free-loop energy functional) is a constant multiple of the
velocity vector field. This file asks whether, for every bumpy Riemannian metric on a compact
connected smooth manifold of positive dimension, the associated Sasaki metric on the tangent
bundle (or its induced metric on the unit tangent bundle) is also bumpy.
-/

open scoped Manifold ContDiff Topology

namespace OMA.S_mo_144524

/-- A smooth vector field on a manifold `M` with model with corners `I`. -/
def IsSmoothVectorField {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (V : (p : M) → TangentSpace I p) : Prop :=
  ContMDiff I I.tangent ∞ (fun p : M => (Bundle.TotalSpace.mk' EM p (V p) : TangentBundle I M))

/-- Directional derivative `X(f)(p) = df_p(X_p)` of a scalar function `f : M → ℝ` along a vector
field `X`. -/
noncomputable def directionalDeriv {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    (X : (p : M) → TangentSpace I p) (f : M → ℝ) (p : M) : ℝ :=
  mfderiv I 𝓘(ℝ) f p (X p)

/-- A smooth Riemannian metric on a smooth manifold `M`: a smoothly varying symmetric
positive-definite bilinear form on each tangent space `TangentSpace I p`. -/
structure RiemannianMetric {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M] where
  inner : (p : M) → TangentSpace I p →L[ℝ] TangentSpace I p →L[ℝ] ℝ
  symm : ∀ (p : M) (u v : TangentSpace I p), inner p u v = inner p v u
  pos : ∀ (p : M) (u : TangentSpace I p), u ≠ 0 → 0 < inner p u u
  smooth : ∀ (V W : (p : M) → TangentSpace I p),
    IsSmoothVectorField I V → IsSmoothVectorField I W →
    ContMDiff I 𝓘(ℝ) ∞ (fun p : M => inner p (V p) (W p))

/-- An operator on vector fields `(X, Y) ↦ ∇_X Y` on `M`. -/
abbrev VectorFieldConn {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    (M : Type*) [TopologicalSpace M] [ChartedSpace HM M] : Type _ :=
  ((p : M) → TangentSpace I p) → ((p : M) → TangentSpace I p) → ((p : M) → TangentSpace I p)

/-- `conn` is the Levi-Civita connection of a Riemannian metric `g`: a smooth, torsion-free,
metric-compatible affine connection on `M`. -/
def IsLeviCivitaConnection {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : RiemannianMetric I M) (conn : VectorFieldConn I M) : Prop :=
  (∀ X Y, IsSmoothVectorField I X → IsSmoothVectorField I Y →
    IsSmoothVectorField I (conn X Y)) ∧
  (∀ X₁ X₂ Y, IsSmoothVectorField I X₁ → IsSmoothVectorField I X₂ → IsSmoothVectorField I Y →
    ∀ p, conn (fun q => X₁ q + X₂ q) Y p = conn X₁ Y p + conn X₂ Y p) ∧
  (∀ (f : M → ℝ) X Y, ContMDiff I 𝓘(ℝ) ∞ f → IsSmoothVectorField I X → IsSmoothVectorField I Y →
    ∀ p, conn (fun q => f q • X q) Y p = f p • conn X Y p) ∧
  (∀ X Y₁ Y₂, IsSmoothVectorField I X → IsSmoothVectorField I Y₁ → IsSmoothVectorField I Y₂ →
    ∀ p, conn X (fun q => Y₁ q + Y₂ q) p = conn X Y₁ p + conn X Y₂ p) ∧
  (∀ X (f : M → ℝ) Y, IsSmoothVectorField I X → ContMDiff I 𝓘(ℝ) ∞ f → IsSmoothVectorField I Y →
    ∀ p, conn X (fun q => f q • Y q) p =
      directionalDeriv I X f p • Y p + f p • conn X Y p) ∧
  (∀ X Y Z, IsSmoothVectorField I X → IsSmoothVectorField I Y → IsSmoothVectorField I Z →
    ∀ p, directionalDeriv I X (fun q => g.inner q (Y q) (Z q)) p =
      g.inner p (conn X Y p) (Z p) + g.inner p (Y p) (conn X Z p)) ∧
  (∀ X Y (f : M → ℝ), IsSmoothVectorField I X → IsSmoothVectorField I Y → ContMDiff I 𝓘(ℝ) ∞ f →
    ∀ p, directionalDeriv I (fun q => conn X Y q - conn Y X q) f p =
      directionalDeriv I X (directionalDeriv I Y f) p -
        directionalDeriv I Y (directionalDeriv I X f) p)

/-- Dombrowski's connection map `K : T_q(TM) → T_p M` (`q = (p, v)`) associated to `conn`,
characterized by acting as the identity on vertical lifts and as `conn X Y p` on differentials of
smooth sections `Y` with `Y p = v`. -/
def IsConnectionMapAt {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (conn : VectorFieldConn I M) (q : TangentBundle I M)
    (K : TangentSpace I.tangent q →L[ℝ] TangentSpace I q.proj) : Prop :=
  (∀ w : TangentSpace I q.proj,
    K (mfderiv 𝓘(ℝ, EM) I.tangent
        (fun u : EM =>
          (Bundle.TotalSpace.mk' EM q.proj u : TangentBundle I M)) q.snd w) = w) ∧
  (∀ X Y : (p : M) → TangentSpace I p,
    IsSmoothVectorField I X → IsSmoothVectorField I Y → Y q.proj = q.snd →
    K (mfderiv I I.tangent
        (fun p : M => (Bundle.TotalSpace.mk' EM p (Y p) : TangentBundle I M))
        q.proj (X q.proj)) =
      conn X Y q.proj)

/-- `gS` is the Sasaki metric on the tangent bundle `TM` associated to `(M, g)` and its
Levi-Civita connection `conn`: `g_S(ξ, ζ) = g(dπ(ξ), dπ(ζ)) + g(K(ξ), K(ζ))`. -/
def IsSasakiMetric {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : RiemannianMetric I M) (conn : VectorFieldConn I M)
    (gS : RiemannianMetric I.tangent (TangentBundle I M)) : Prop :=
  ∃ K : (q : TangentBundle I M) → TangentSpace I.tangent q →L[ℝ] TangentSpace I q.proj,
    (∀ q : TangentBundle I M, IsConnectionMapAt I conn q (K q)) ∧
    ∀ (q : TangentBundle I M) (ξ ζ : TangentSpace I.tangent q),
      gS.inner q ξ ζ =
        g.inner q.proj
          (mfderiv I.tangent I Bundle.TotalSpace.proj q ξ)
          (mfderiv I.tangent I Bundle.TotalSpace.proj q ζ) +
        g.inner q.proj (K q ξ) (K q ζ)

/-- The unit tangent bundle `T_1 M = {(p, v) ∈ TM | g_p(v, v) = 1}` of `(M, g)`. -/
def UnitTangentBundle {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : RiemannianMetric I M) : Set (TangentBundle I M) :=
  {q : TangentBundle I M | g.inner q.proj q.snd q.snd = 1}

/-- A smooth `d`-dimensional embedded-submanifold structure on a subset `S ⊆ N` (equipped with its
subspace topology), so `Subtype.val : S → N` is a smooth immersion and topological embedding. -/
def IsEmbeddedSubmanifold {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N]
    (d : ℕ) (S : Set N) [ChartedSpace (EuclideanSpace ℝ (Fin d)) S]
    [IsManifold (𝓡 d) ∞ S] : Prop :=
  Topology.IsEmbedding (Subtype.val : S → N) ∧
    ContMDiff (𝓡 d) IN ∞ (Subtype.val : S → N) ∧
    ∀ x : S, Function.Injective (mfderiv (𝓡 d) IN (Subtype.val : S → N) x)

/-- `gSub` is the Riemannian metric on an embedded submanifold `S ⊆ N` obtained by restricting
`gN` along the inclusion `Subtype.val : S → N`. -/
def IsInducedSubmanifoldMetric {EN : Type*} [NormedAddCommGroup EN] [NormedSpace ℝ EN]
    {HN : Type*} [TopologicalSpace HN] (IN : ModelWithCorners ℝ EN HN)
    {N : Type*} [TopologicalSpace N] [ChartedSpace HN N] [IsManifold IN ∞ N]
    (gN : RiemannianMetric IN N) (d : ℕ) (S : Set N)
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) S] [IsManifold (𝓡 d) ∞ S]
    (gSub : RiemannianMetric (𝓡 d) S) : Prop :=
  ∀ (x : S) (u v : TangentSpace (𝓡 d) x),
    gSub.inner x u v =
      gN.inner x.1
        (mfderiv (𝓡 d) IN (Subtype.val : S → N) x u)
        (mfderiv (𝓡 d) IN (Subtype.val : S → N) x v)

/-- A smooth `2π`-periodic loop `γ : ℝ → M` (representing a smooth element of the free loop space
`LM`). -/
def IsSmoothLoop {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] (γ : ℝ → M) : Prop :=
  Function.Periodic γ (2 * Real.pi) ∧ ContMDiff 𝓘(ℝ) I ∞ γ

/-- Velocity vector `γ'(θ) ∈ T_{γ(θ)} M` of a curve `γ : ℝ → M`. -/
noncomputable def loopVel {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    (γ : ℝ → M) (θ : ℝ) : TangentSpace I (γ θ) :=
  mfderiv 𝓘(ℝ) I γ θ (1 : ℝ)

/-- The free-loop energy functional `E(γ) = (1 / 2π) ∫_0^{2π} g(γ'(θ), γ'(θ)) dθ`. -/
noncomputable def loopEnergy {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : RiemannianMetric I M) (γ : ℝ → M) : ℝ :=
  (1 / (2 * Real.pi)) *
    ∫ θ in (0 : ℝ)..(2 * Real.pi), g.inner (γ θ) (loopVel I γ θ) (loopVel I γ θ)

/-- A smooth `1`-parameter variation `Γ : ℝ → ℝ → M` of a loop `γ` in the free loop space. -/
def IsSmoothVariation {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    (γ : ℝ → M) (Γ : ℝ → ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun p : ℝ × ℝ => Γ p.1 p.2) ∧
  (∀ s : ℝ, Function.Periodic (Γ s) (2 * Real.pi)) ∧
  ∀ θ : ℝ, Γ 0 θ = γ θ

/-- A smooth `2`-parameter variation `Γ : ℝ → ℝ → ℝ → M` of a loop `γ` in the free loop space. -/
def IsSmoothTwoParamVariation {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M]
    (γ : ℝ → M) (Γ : ℝ → ℝ → ℝ → M) : Prop :=
  ContMDiff 𝓘(ℝ, (ℝ × ℝ) × ℝ) I ∞ (fun p : (ℝ × ℝ) × ℝ => Γ p.1.1 p.1.2 p.2) ∧
  (∀ s t : ℝ, Function.Periodic (Γ s t) (2 * Real.pi)) ∧
  ∀ θ : ℝ, Γ 0 0 θ = γ θ

/-- A nontrivial closed geodesic of `(M, g)`: a nonconstant smooth `2π`-periodic critical point of
the loop energy functional `E`. -/
def IsClosedGeodesic {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : RiemannianMetric I M) (γ : ℝ → M) : Prop :=
  IsSmoothLoop I γ ∧
  (∃ θ : ℝ, loopVel I γ θ ≠ 0) ∧
  ∀ Γ : ℝ → ℝ → M, IsSmoothVariation I γ Γ →
    deriv (fun s : ℝ => loopEnergy I g (Γ s)) 0 = 0

/-- `J` lies in the nullspace of the Hessian `d²E_γ` at a closed geodesic `γ` (equivalently, `J` is
a smooth `2π`-periodic Jacobi field along `γ`). -/
def IsInEnergyHessianKernel {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : RiemannianMetric I M) (γ : ℝ → M)
    (J : (θ : ℝ) → TangentSpace I (γ θ)) : Prop :=
  (∃ Γ : ℝ → ℝ → M, ∃ h0 : ∀ θ : ℝ, Γ 0 θ = γ θ,
    IsSmoothVariation I γ Γ ∧
    ∀ θ : ℝ, (h0 θ) ▸ mfderiv 𝓘(ℝ) I (fun s : ℝ => Γ s θ) 0 (1 : ℝ) = J θ) ∧
  ∀ Γ : ℝ → ℝ → ℝ → M, ∀ h0 : ∀ θ : ℝ, Γ 0 0 θ = γ θ,
    IsSmoothTwoParamVariation I γ Γ →
    (∀ θ : ℝ, (h0 θ) ▸ mfderiv 𝓘(ℝ) I (fun s : ℝ => Γ s 0 θ) 0 (1 : ℝ) = J θ) →
    deriv (fun s : ℝ => deriv (fun t : ℝ => loopEnergy I g (Γ s t)) 0) 0 = 0

/-- A Riemannian metric `g` on `M` is bumpy if along every nontrivial closed geodesic `γ`
(including iterates), the `S¹`-orbit of `γ` obtained by rotating `γ` is a non-degenerate critical
submanifold of the free loop space, i.e., every vector field `J` in the Hessian nullspace of `E`
at `γ` is tangent to the rotation orbit (`J = c • γ'` for some constant `c ∈ ℝ`). -/
def IsBumpyMetric {EM : Type*} [NormedAddCommGroup EM] [NormedSpace ℝ EM]
    {HM : Type*} [TopologicalSpace HM] (I : ModelWithCorners ℝ EM HM)
    {M : Type*} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold I ∞ M]
    (g : RiemannianMetric I M) : Prop :=
  ∀ γ : ℝ → M, IsClosedGeodesic I g γ →
    ∀ J : (θ : ℝ) → TangentSpace I (γ θ), IsInEnergyHessianKernel I g γ J →
      ∃ c : ℝ, ∀ θ : ℝ, J θ = c • loopVel I γ θ

/-- Is the Sasaki metric `gS` on `TM` (or its restriction to the unit tangent bundle `T_1 M`)
always bumpy whenever `g` is a bumpy Riemannian metric on a compact connected smooth manifold `M`
of positive dimension? -/
theorem main :
  (∀ (n : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 n) ∞ M]
      [CompactSpace M] [ConnectedSpace M],
    1 ≤ n →
    ∀ (g : RiemannianMetric (𝓡 n) M) (conn : VectorFieldConn (𝓡 n) M)
      (gS : RiemannianMetric (𝓡 n).tangent (TangentBundle (𝓡 n) M)),
      IsLeviCivitaConnection (𝓡 n) g conn →
      IsBumpyMetric (𝓡 n) g →
      IsSasakiMetric (𝓡 n) g conn gS →
      IsBumpyMetric (𝓡 n).tangent gS) ∨
  (∀ (n : ℕ) (M : Type) [TopologicalSpace M]
      [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
      [T2Space M] [SecondCountableTopology M] [IsManifold (𝓡 n) ∞ M]
      [CompactSpace M] [ConnectedSpace M],
    1 ≤ n →
    ∀ (g : RiemannianMetric (𝓡 n) M) (conn : VectorFieldConn (𝓡 n) M)
      (gS : RiemannianMetric (𝓡 n).tangent (TangentBundle (𝓡 n) M))
      [ChartedSpace (EuclideanSpace ℝ (Fin (2 * n - 1))) (UnitTangentBundle (𝓡 n) g)]
      [IsManifold (𝓡 (2 * n - 1)) ∞ (UnitTangentBundle (𝓡 n) g)]
      (gU : RiemannianMetric (𝓡 (2 * n - 1)) (UnitTangentBundle (𝓡 n) g)),
      IsLeviCivitaConnection (𝓡 n) g conn →
      IsBumpyMetric (𝓡 n) g →
      IsSasakiMetric (𝓡 n) g conn gS →
      IsEmbeddedSubmanifold (𝓡 n).tangent (2 * n - 1) (UnitTangentBundle (𝓡 n) g) →
      IsInducedSubmanifoldMetric (𝓡 n).tangent gS (2 * n - 1) (UnitTangentBundle (𝓡 n) g) gU →
      IsBumpyMetric (𝓡 (2 * n - 1)) gU) := by
  sorry

end OMA.S_mo_144524
