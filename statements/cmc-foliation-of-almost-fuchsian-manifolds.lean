import Mathlib

/-!
# CMC foliations of almost-Fuchsian manifolds (Thurston)

Source: https://arxiv.org/abs/2311.04298
(Z. Huang, L. Lin, Z. Zhang, *Modified mean curvature flow and CMC foliation conjecture in almost
Fuchsian manifolds*, Conjecture 1.1, attributed to Thurston.)
Catalogue: https://lefttosolve.com/p/cmc-foliation-of-almost-fuchsian-manifolds
Credit: @Pampasgras

Question of the catalogue: does every almost-Fuchsian hyperbolic 3-manifold admit a smooth foliation
by closed embedded two-sided `π₁`-injective surfaces, each of constant mean curvature? Here `S` is a
closed connected orientable surface of genus at least `2`, `M` is a complete Riemannian 3-manifold of
sectional curvature `-1` homeomorphic to `S × ℝ`, and `M` is almost-Fuchsian if it contains a closed
embedded two-sided minimal surface `F ≅ S` whose inclusion is injective on `π₁` and whose principal
curvatures satisfy `|kᵢ| < 1`. `main` states the conjectured answer, yes.

SCOPE. The text of the catalogue differs from the paper, and `main` follows the catalogue, which
states its own question and says what counts as an answer. Conjecture 1.1 of the paper says more:
every almost-Fuchsian manifold is globally, monotonically and uniquely foliated by closed oriented
incompressible surfaces of constant mean curvature. `main` asserts only that such a foliation
exists; that the mean curvature is monotone from leaf to leaf and that the foliation is unique are
not claimed. A counterexample to `main` also refutes the conjecture of the paper. A proof of `main`
does not prove that conjecture, because it leaves monotonicity and uniqueness open.

Conventions:
* `M` carries Mathlib's standard block for a `C^∞` Riemannian manifold
  (`Mathlib/Geometry/Manifold/Riemannian/Basic.lean`), modelled on `ℝ³`, so without boundary. Its
  distance is the Riemannian distance, and `CompleteSpace M` is completeness for it. Connectedness
  and orientability of `M` follow from `M ≃ₜ S × ℝ`.
* Curvature and covariant derivatives are the classical coordinate expressions of the Levi-Civita
  connection, evaluated at a point `p` in the preferred chart `extChartAt` at `p`; they are
  tensorial, so the chart does not matter. `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`, and the
  sectional curvature of `X, Y` is `g(R(X, Y) Y, X) / (|X|² |Y|² - g(X, Y)²)`.
* A closed surface is compact, connected and without boundary. A smooth surface is orientable if
  smooth charts with positive transition Jacobians cover it. By the classification of surfaces, a
  closed connected orientable surface has genus at least `2` exactly if it is homeomorphic neither
  to the sphere nor to the torus.
* Homeomorphic smooth closed surfaces are diffeomorphic, so the minimal surface `F ≅ S` is given as
  the image of a smooth embedding of `S` itself, for the given (arbitrary) smooth structure of `S`.
* An embedded surface `f` is two-sided if it has a smooth unit normal field `ν`. Its principal
  curvatures `k₁, k₂` are the eigenvalues, with multiplicity, of the shape operator
  `df u ↦ ∇_u ν`, as in section 2.1 of the paper; replacing `ν` by `-ν` changes both signs. The mean
  curvature is `(k₁ + k₂) / 2`, and minimal means that it vanishes.
* A smooth foliation of `M` is a partition of `M` which in suitable smooth charts of `M` near every
  point is the partition into the planes `x₃ = const`, in the sense that points of the chart domain
  with equal last coordinate lie in the same leaf. Since the leaves in `main` are connected embedded
  surfaces, this is a foliation in the usual sense; see `IsSmoothFoliation`.
-/

namespace OMA.S_cmc_foliation_of_almost_fuchsian_manifolds

open Bundle
open scoped Manifold ContDiff

/-- The model space `ℝᵈ`. -/
abbrev Model (d : ℕ) := EuclideanSpace ℝ (Fin d)

section Coordinates

variable {d : ℕ}

/-- The partial derivative `∂ᵢ f (x)`. -/
noncomputable def partialDeriv (i : Fin d) (f : Model d → ℝ) (x : Model d) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The Christoffel symbol `Γᵏᵢⱼ = ½ ∑ₗ gᵏˡ (∂ᵢ gⱼₗ + ∂ⱼ gᵢₗ - ∂ₗ gᵢⱼ)`. -/
noncomputable def christoffel (g : Model d → Matrix (Fin d) (Fin d) ℝ) (k i j : Fin d)
    (x : Model d) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (g x)⁻¹ k l *
    (partialDeriv i (fun y => g y j l) x + partialDeriv j (fun y => g y i l) x -
      partialDeriv l (fun y => g y i j) x)

/-- `R(∂ᵢ, ∂ⱼ) ∂ₖ = ∑ₐ Rᵃᵢⱼₖ ∂ₐ` with `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`. -/
noncomputable def curvatureCoeff (g : Model d → Matrix (Fin d) (Fin d) ℝ) (a i j k : Fin d)
    (x : Model d) : ℝ :=
  partialDeriv i (christoffel g a j k) x - partialDeriv j (christoffel g a i k) x +
    ∑ b, (christoffel g a i b x * christoffel g b j k x -
      christoffel g a j b x * christoffel g b i k x)

end Coordinates

section Manifold

variable {d : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model d) M] [IsManifold (𝓡 d) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 d) x)]

/-- The coefficient matrix `gᵢⱼ(x)` of the Riemannian metric in the chart at `p`. -/
noncomputable def metricInChart (p : M) (x : Model d) : Matrix (Fin d) (Fin d) ℝ :=
  let D := mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) p).symm x
  Matrix.of fun i j => inner ℝ (D (EuclideanSpace.single i 1)) (D (EuclideanSpace.single j 1))

/-- The coordinates, in the chart at `p`, of a tangent vector `v` at a point `q` of that chart. -/
noncomputable def coords (p q : M) (v : TangentSpace (𝓡 d) q) : Model d :=
  mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) p) q v

/-- The tangent vector at `p` whose coordinates in the chart at `p` are `c`. -/
noncomputable def ofCoords (p : M) (c : Fin d → ℝ) : TangentSpace (𝓡 d) p :=
  mfderiv (𝓡 d) (𝓡 d) (extChartAt (𝓡 d) p).symm (extChartAt (𝓡 d) p p) (WithLp.toLp 2 c)

/-- The curvature tensor `R(u, v) w` at `p`. -/
noncomputable def curvature (p : M) (u v w : TangentSpace (𝓡 d) p) : TangentSpace (𝓡 d) p :=
  ofCoords p fun a => ∑ i, ∑ j, ∑ k,
    curvatureCoeff (metricInChart p) a i j k (extChartAt (𝓡 d) p p) *
      coords p p u i * coords p p v j * coords p p w k

/-- The derivative of a real function `h` on a surface at `q` in the direction of `u`. -/
noncomputable def dirDeriv {F : Type} [TopologicalSpace F] [ChartedSpace (Model 2) F]
    (h : F → ℝ) (q : F) (u : TangentSpace (𝓡 2) q) : ℝ :=
  mfderiv (𝓡 2) 𝓘(ℝ, ℝ) h q u

/-- The covariant derivative `∇_u ν` at `q` of a vector field `ν` along a map `f` from a surface:
in the chart at `f q` its `k`-th coordinate is `u(νᵏ) + ∑ᵢⱼ Γᵏᵢⱼ (df u)ⁱ νʲ`. -/
noncomputable def covDerivAlong {F : Type} [TopologicalSpace F] [ChartedSpace (Model 2) F]
    (f : F → M) (ν : (q : F) → TangentSpace (𝓡 d) (f q)) (q : F) (u : TangentSpace (𝓡 2) q) :
    TangentSpace (𝓡 d) (f q) :=
  ofCoords (f q) fun k =>
    dirDeriv (fun r => coords (f q) (f r) (ν r) k) q u +
      ∑ i, ∑ j, christoffel (metricInChart (f q)) k i j (extChartAt (𝓡 d) (f q) (f q)) *
        coords (f q) (f q) (mfderiv (𝓡 2) (𝓡 d) f q u) i * coords (f q) (f q) (ν q) j

variable (d M) in
/-- Every sectional curvature of `M` equals `-1`:
`g(R(X, Y) Y, X) = -(|X|² |Y|² - g(X, Y)²)` for all tangent vectors `X, Y` at a point. -/
def HasSectionalCurvatureNegOne : Prop :=
  ∀ (p : M) (X Y : TangentSpace (𝓡 d) p),
    inner ℝ (curvature p X Y Y) X = -(inner ℝ X X * inner ℝ Y Y - inner ℝ X Y ^ 2 : ℝ)

end Manifold

section Surfaces

variable {M : Type} [TopologicalSpace M] [ChartedSpace (Model 3) M] [IsManifold (𝓡 3) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
  {F : Type} [TopologicalSpace F] [ChartedSpace (Model 2) F] [IsManifold (𝓡 2) ∞ F]

/-- `f` is a smooth embedding of the surface `F` in `M` and `ν` is a smooth unit normal field along
`f`. The existence of `ν` says that the surface is two-sided. -/
def IsTwoSidedEmbedding (f : F → M) (ν : (q : F) → TangentSpace (𝓡 3) (f q)) : Prop :=
  Manifold.IsSmoothEmbedding (𝓡 2) (𝓡 3) ∞ f ∧
    ContMDiff (𝓡 2) (𝓡 3).tangent ∞ (fun q => (⟨f q, ν q⟩ : TangentBundle (𝓡 3) M)) ∧
    ∀ q, inner ℝ (ν q) (ν q) = (1 : ℝ) ∧
      ∀ u : TangentSpace (𝓡 2) q, inner ℝ (ν q) (mfderiv (𝓡 2) (𝓡 3) f q u) = (0 : ℝ)

/-- `k₁, k₂` are the principal curvatures at `q`, with multiplicity: an orthonormal basis
`df u₁, df u₂` of the tangent plane satisfies `∇_{uᵢ} ν = kᵢ df uᵢ`. -/
def HasPrincipalCurvatures (f : F → M) (ν : (q : F) → TangentSpace (𝓡 3) (f q)) (q : F)
    (k₁ k₂ : ℝ) : Prop :=
  ∃ u₁ u₂ : TangentSpace (𝓡 2) q,
    let D := mfderiv (𝓡 2) (𝓡 3) f q
    inner ℝ (D u₁) (D u₁) = (1 : ℝ) ∧ inner ℝ (D u₂) (D u₂) = (1 : ℝ) ∧
      inner ℝ (D u₁) (D u₂) = (0 : ℝ) ∧
      covDerivAlong f ν q u₁ = k₁ • D u₁ ∧ covDerivAlong f ν q u₂ = k₂ • D u₂

/-- `f` is injective on fundamental groups, for every base point. -/
def IsPiOneInjective (f : F → M) : Prop :=
  ∃ hf : Continuous f, ∀ q : F, Function.Injective (FundamentalGroup.map ⟨f, hf⟩ q)

variable (F M) in
/-- `M` contains a closed embedded two-sided `π₁`-injective minimal surface diffeomorphic to `F`
all of whose principal curvatures lie in `(-1, 1)`. -/
def HasSmallMinimalSurface : Prop :=
  ∃ (f : F → M) (ν : (q : F) → TangentSpace (𝓡 3) (f q)),
    IsTwoSidedEmbedding f ν ∧ IsPiOneInjective f ∧
      ∀ q, ∃ k₁ k₂ : ℝ, HasPrincipalCurvatures f ν q k₁ k₂ ∧
        (k₁ + k₂) / 2 = 0 ∧ |k₁| < 1 ∧ |k₂| < 1

/-- `L ⊆ M` is a closed (compact, connected, without boundary) embedded two-sided `π₁`-injective
surface of constant mean curvature `(k₁ + k₂) / 2`. -/
def IsClosedCMCSurface (L : Set M) : Prop :=
  ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F) (_ : CompactSpace F) (_ : ConnectedSpace F)
    (_ : ChartedSpace (Model 2) F) (_ : IsManifold (𝓡 2) ∞ F)
    (f : F → M) (ν : (q : F) → TangentSpace (𝓡 3) (f q)),
    Set.range f = L ∧ IsTwoSidedEmbedding f ν ∧ IsPiOneInjective f ∧
      ∃ c : ℝ, ∀ q, ∃ k₁ k₂ : ℝ, HasPrincipalCurvatures f ν q k₁ k₂ ∧ (k₁ + k₂) / 2 = c

/-- `𝓛` is a partition of `M` and every point lies in a smooth chart `e` of `M` such that points of
the chart domain with the same last coordinate lie in the same member of `𝓛`. By itself this also
allows members that are unions of leaves, for example the partition `{M}`. If all members are
connected embedded surfaces, as `main` requires, then `𝓛` is exactly the set of leaves of a smooth
codimension-one foliation: every plaque is then open in its member, so the members are tangent to
the planes `x₃ = const` in every such chart, and being connected they are single leaves. -/
def IsSmoothFoliation (𝓛 : Set (Set M)) : Prop :=
  Setoid.IsPartition 𝓛 ∧
    ∀ p : M, ∃ e ∈ IsManifold.maximalAtlas (𝓡 3) ∞ M, p ∈ e.source ∧
      ∀ x ∈ e.source, ∀ y ∈ e.source, e x 2 = e y 2 → ∀ L ∈ 𝓛, x ∈ L → y ∈ L

end Surfaces

/-- The smooth surface `S` is orientable: it is covered by smooth charts all of whose coordinate
changes have positive Jacobian determinant. -/
def IsOrientableSurface (S : Type) [TopologicalSpace S] [ChartedSpace (Model 2) S] : Prop :=
  ∃ A ⊆ IsManifold.maximalAtlas (𝓡 2) ∞ S, (∀ p : S, ∃ e ∈ A, p ∈ e.source) ∧
    ∀ e ∈ A, ∀ e' ∈ A, ∀ x ∈ (e.symm.trans e').source,
      0 < (fderiv ℝ (e.symm.trans e') x).det

/-- **Thurston's CMC foliation conjecture, existence part.** Every almost-Fuchsian 3-manifold has a
smooth foliation by closed embedded two-sided `π₁`-injective surfaces of constant mean curvature. -/
theorem main :
    ∀ (S : Type) [TopologicalSpace S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
      [ChartedSpace (Model 2) S] [IsManifold (𝓡 2) ∞ S],
      IsOrientableSurface S → IsEmpty (S ≃ₜ Metric.sphere (0 : Model 3) 1) →
      IsEmpty (S ≃ₜ Circle × Circle) →
      ∀ (M : Type) [EMetricSpace M] [ChartedSpace (Model 3) M] [IsManifold (𝓡 3) ∞ M]
        [RiemannianBundle (fun x : M => TangentSpace (𝓡 3) x)]
        [IsContMDiffRiemannianBundle (𝓡 3) ∞ (Model 3) (fun x : M => TangentSpace (𝓡 3) x)]
        [IsRiemannianManifold (𝓡 3) M] [CompleteSpace M],
        HasSectionalCurvatureNegOne 3 M → Nonempty (M ≃ₜ S × ℝ) → HasSmallMinimalSurface M S →
          ∃ 𝓛 : Set (Set M), IsSmoothFoliation 𝓛 ∧ ∀ L ∈ 𝓛, IsClosedCMCSurface L := by
  sorry

end OMA.S_cmc_foliation_of_almost_fuchsian_manifolds
