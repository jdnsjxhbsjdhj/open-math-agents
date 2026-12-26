import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.Geometry.Manifold.ContMDiff.Defs
import Mathlib.Geometry.Manifold.MFDeriv.Defs
import Mathlib.Geometry.Manifold.VectorBundle.Tangent
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Control of the Hessian of the distance function at infinity

Source: https://mathoverflow.net/questions/264403

Let `(M, g)` be a complete noncompact smooth Riemannian manifold and let `r(x) = dist o x` be the
Riemannian distance to a fixed point `o : M`. Assume that the sectional curvature satisfies
`|Rm|(x) ≤ K(r(x))` where `K(r) = 1 / (1 + r ^ k)` for some `k > 2`. Denoting by `U` the
Riemannian Hessian of `r` and by `g_r` the restriction of `g` to the tangent space of the
distance level set `{y | r(y) = r(x)}`, the question asks whether there exists `m = m(k) > 0`
such that for every such `(M, g, o)` there exist `C` and `R₀ > 0` with
`|U - (1 / r) g_r| ≤ C / r ^ m` for all `x` with `r(x) ≥ R₀` (at smooth points of `r`, i.e.
away from the cut locus of `o`).

## Formalization notes

* Smooth (`C^∞`) `n`-dimensional manifolds (`n ≥ 2`, so tangent 2-planes and sectional curvatures
  exist) are formalized using Mathlib's `ChartedSpace` and `IsManifold` over
  `EuclideanSpace ℝ (Fin n)`, with `MetricSpace M` induced by the infimum of lengths of
  piecewise-`C^1` curves, `SecondCountableTopology M`, `ConnectedSpace M`, `CompleteSpace M`, and
  `NoncompactSpace M`.
* Smooth Riemannian metrics, the Levi-Civita connection `∇`, the Riemann curvature tensor
  `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z` (with `[X, Y] = ∇_X Y - ∇_Y X` by
  torsion-freeness), the sectional curvature `g(R(X, Y) Y, X) / (g(X, X) g(Y, Y) - g(X, Y)^2)`,
  and the Riemannian Hessian `(Hess f)(X, Y) = X(Y f) - (∇_X Y) f` are defined intrinsically.
* On the level-set tangent space `ker (dr_x)`, the norm `|U - (1 / r) g_r|` is measured in the
  `g_r`-operator norm (equivalent up to a factor depending only on `n`, absorbed into `C`, to the
  `g_r`-Hilbert-Schmidt norm).
-/

open scoped ContDiff Manifold

namespace OMA.S_mo_264403

/-- Standard `n`-dimensional Euclidean model space. -/
abbrev Euc (n : ℕ) : Type := EuclideanSpace ℝ (Fin n)

/-- Trivial model with corners on `n`-dimensional Euclidean space. -/
noncomputable abbrev modelEuc (n : ℕ) : ModelWithCorners ℝ (Euc n) (Euc n) :=
  modelWithCornersSelf ℝ (Euc n)

/-- Trivial model with corners on `ℝ`. -/
noncomputable abbrev modelReal : ModelWithCorners ℝ ℝ ℝ :=
  modelWithCornersSelf ℝ ℝ

/-- A vector field (section of the tangent bundle) on a charted manifold `M`. -/
abbrev VectorField (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M] : Type :=
  (x : M) → TangentSpace (modelEuc n) x

/-- Smoothness (`C^∞`) of a vector field as a section of the tangent bundle. -/
def IsSmoothVectorField (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (modelEuc n) ∞ M] (X : VectorField n M) : Prop :=
  ContMDiff (modelEuc n) (modelEuc n).tangent ∞
    (fun x : M => (⟨x, X x⟩ : TangentBundle (modelEuc n) M))

/-- Directional derivative `X(f)` of a real-valued function along a vector field `X`. -/
noncomputable def dirDeriv (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (X : VectorField n M) (f : M → ℝ) (x : M) : ℝ :=
  mfderiv (modelEuc n) modelReal f x (X x)

/-- Intrinsic characterization of `Z = [X, Y]` as the Lie bracket of vector fields. -/
def IsLieBracket (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (modelEuc n) ∞ M] (X Y Z : VectorField n M) : Prop :=
  IsSmoothVectorField n M Z ∧
    ∀ f : M → ℝ, ContMDiff (modelEuc n) modelReal ∞ f →
      ∀ x : M, dirDeriv n M Z f x =
        dirDeriv n M X (dirDeriv n M Y f) x - dirDeriv n M Y (dirDeriv n M X f) x

/-- A smooth (`C^∞`) Riemannian metric on `M`. -/
structure RiemannianMetric (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (modelEuc n) ∞ M] where
  inner : (x : M) → TangentSpace (modelEuc n) x →ₗ[ℝ] TangentSpace (modelEuc n) x →ₗ[ℝ] ℝ
  symm : ∀ x u v, inner x u v = inner x v u
  pos_def : ∀ x u, u ≠ 0 → 0 < inner x u u
  smooth_inner : ∀ X Y : VectorField n M,
    IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
      ContMDiff (modelEuc n) modelReal ∞ (fun x => inner x (X x) (Y x))

/-- The Levi-Civita connection associated to a smooth Riemannian metric `g`. -/
structure LeviCivitaConnection (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (modelEuc n) ∞ M] (g : RiemannianMetric n M) where
  covDeriv : VectorField n M → VectorField n M → VectorField n M
  smooth_covDeriv : ∀ X Y, IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
    IsSmoothVectorField n M (covDeriv X Y)
  add_left : ∀ X₁ X₂ Y, IsSmoothVectorField n M X₁ → IsSmoothVectorField n M X₂ →
    IsSmoothVectorField n M Y → covDeriv (X₁ + X₂) Y = covDeriv X₁ Y + covDeriv X₂ Y
  smul_left : ∀ (f : M → ℝ) X Y, ContMDiff (modelEuc n) modelReal ∞ f →
    IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
    ∀ x, covDeriv (fun y => f y • X y) Y x = f x • covDeriv X Y x
  add_right : ∀ X Y₁ Y₂, IsSmoothVectorField n M X → IsSmoothVectorField n M Y₁ →
    IsSmoothVectorField n M Y₂ → covDeriv X (Y₁ + Y₂) = covDeriv X Y₁ + covDeriv X Y₂
  leibniz : ∀ (f : M → ℝ) X Y, ContMDiff (modelEuc n) modelReal ∞ f →
    IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
    ∀ x, covDeriv X (fun y => f y • Y y) x =
      dirDeriv n M X f x • Y x + f x • covDeriv X Y x
  metric_compat : ∀ X Y Z, IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
    IsSmoothVectorField n M Z →
    ∀ x, dirDeriv n M X (fun y => g.inner y (Y y) (Z y)) x =
      g.inner x (covDeriv X Y x) (Z x) + g.inner x (Y x) (covDeriv X Z x)
  torsion_free : ∀ X Y, IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
    IsLieBracket n M X Y (covDeriv X Y - covDeriv Y X)

/-- Riemann curvature endomorphism `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_{[X, Y]} Z`. -/
noncomputable def riemannCurvature (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (modelEuc n) ∞ M] (g : RiemannianMetric n M) (lc : LeviCivitaConnection n M g)
    (X Y Z : VectorField n M) : VectorField n M :=
  lc.covDeriv X (lc.covDeriv Y Z) - lc.covDeriv Y (lc.covDeriv X Z) -
    lc.covDeriv (lc.covDeriv X Y - lc.covDeriv Y X) Z

/-- Squared area `g(u, u) g(v, v) - g(u, v)^2` of the parallelogram spanned by `u, v`. -/
noncomputable def planeAreaSq (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (modelEuc n) ∞ M] (g : RiemannianMetric n M) (x : M)
    (u v : TangentSpace (modelEuc n) x) : ℝ :=
  g.inner x u u * g.inner x v v - (g.inner x u v) ^ 2

/-- Sectional curvature `K(X_x, Y_x) = g(R(X, Y) Y, X) / (g(X, X) g(Y, Y) - g(X, Y)^2)`. -/
noncomputable def sectionalCurvature (n : ℕ) (M : Type) [TopologicalSpace M]
    [ChartedSpace (Euc n) M] [IsManifold (modelEuc n) ∞ M] (g : RiemannianMetric n M)
    (lc : LeviCivitaConnection n M g) (X Y : VectorField n M) (x : M) : ℝ :=
  g.inner x (riemannCurvature n M g lc X Y Y x) (X x) / planeAreaSq n M g x (X x) (Y x)

/-- A piecewise-`C^1` curve on `[0, 1]` from `x` to `y`. -/
structure PiecewiseC1Curve (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    (x y : M) where
  segments : ℕ
  partition : Fin (segments + 1) → ℝ
  partition_zero : partition 0 = 0
  partition_last : partition (Fin.last segments) = 1
  partition_strictMono : StrictMono partition
  toFun : ℝ → M
  source : toFun 0 = x
  target : toFun 1 = y
  c1_on : ∀ i : Fin segments,
    ContMDiffOn modelReal (modelEuc n) 1 toFun
      (Set.Icc (partition i.castSucc) (partition i.succ))

/-- Instantaneous Riemannian speed of `γ` within `s` at parameter `t`. -/
noncomputable def curveSpeed (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (modelEuc n) ∞ M] (g : RiemannianMetric n M) (γ : ℝ → M) (s : Set ℝ) (t : ℝ) : ℝ :=
  Real.sqrt (g.inner (γ t)
    (mfderivWithin modelReal (modelEuc n) γ s t (1 : ℝ))
    (mfderivWithin modelReal (modelEuc n) γ s t (1 : ℝ)))

/-- Riemannian arc length of a piecewise-`C^1` curve. -/
noncomputable def curveLength (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (modelEuc n) ∞ M] (g : RiemannianMetric n M) {x y : M}
    (γ : PiecewiseC1Curve n M x y) : ℝ :=
  ∑ i : Fin γ.segments,
    ∫ t in (γ.partition i.castSucc)..(γ.partition i.succ),
      curveSpeed n M g γ.toFun (Set.Icc (γ.partition i.castSucc) (γ.partition i.succ)) t

/-- Riemannian distance between `x` and `y` as the infimum of piecewise-`C^1` curve lengths. -/
noncomputable def riemannianDist (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (modelEuc n) ∞ M] (g : RiemannianMetric n M) (x y : M) : ℝ :=
  sInf (Set.range (curveLength n M g (x := x) (y := y)))

/-- Riemannian Hessian `(Hess f)(X, Y)(x) = X(Y f)(x) - (∇_X Y)(f)(x)`. -/
noncomputable def hessian (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (Euc n) M]
    [IsManifold (modelEuc n) ∞ M] {g : RiemannianMetric n M} (lc : LeviCivitaConnection n M g)
    (f : M → ℝ) (X Y : VectorField n M) (x : M) : ℝ :=
  dirDeriv n M X (dirDeriv n M Y f) x - dirDeriv n M (lc.covDeriv X Y) f x

theorem main :
    ∀ k : ℝ, 2 < k →
      ∃ m : ℝ, 0 < m ∧
        ∀ n : ℕ, 2 ≤ n →
          ∀ (M : Type) [MetricSpace M] [SecondCountableTopology M]
            [ConnectedSpace M] [Nonempty M] [CompleteSpace M] [NoncompactSpace M]
            [ChartedSpace (Euc n) M] [IsManifold (modelEuc n) ∞ M]
            (g : RiemannianMetric n M) (lc : LeviCivitaConnection n M g) (o : M),
            (∀ x y : M, dist x y = riemannianDist n M g x y) →
            (∀ (x : M) (X Y : VectorField n M),
              IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
              0 < planeAreaSq n M g x (X x) (Y x) →
              |sectionalCurvature n M g lc X Y x| ≤ 1 / (1 + (dist o x) ^ k)) →
            ∃ C R₀ : ℝ, 0 < R₀ ∧
              ∀ x : M, R₀ ≤ dist o x →
                ContMDiffAt (modelEuc n) modelReal ∞ (dist o) x →
                ∀ X Y : VectorField n M,
                  IsSmoothVectorField n M X → IsSmoothVectorField n M Y →
                  dirDeriv n M X (dist o) x = 0 →
                  dirDeriv n M Y (dist o) x = 0 →
                  |hessian n M lc (dist o) X Y x -
                      (1 / dist o x) * g.inner x (X x) (Y x)| ≤
                    (C / (dist o x) ^ m) *
                      Real.sqrt (g.inner x (X x) (X x)) *
                      Real.sqrt (g.inner x (Y x) (Y x)) := by
  sorry

end OMA.S_mo_264403
