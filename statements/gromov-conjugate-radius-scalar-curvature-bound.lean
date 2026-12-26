import Mathlib

/-!
# Gromov's conjugate-radius bound from scalar curvature alone

Source: https://arxiv.org/abs/2203.14013
(M. Gromov, *Scalar curvature, injectivity radius and immersions with small second fundamental
forms*, Conjecture 1.A, noncompact clause, case `k = 0`, `m = n`:
`inf Sc(X) · (inf conj.rad(X))² ≤ π² (n - 1) (n - 2)` for connected, complete, non-compact `X`.)
Restated as Conjecture 1.1 of C. Li, https://arxiv.org/abs/2612.16340.
Catalogue: https://lefttosolve.com/p/gromov-conjugate-radius-scalar-curvature-bound
Credit: @Pampasgras

Let `n ≥ 3` and let `(Mⁿ, g)` be a complete, connected, noncompact Riemannian manifold without
boundary with `Scal_g ≥ n (n - 1)` everywhere. The conjecture says that
`conj(M, g) ≤ π √((n - 2) / n)`, where `conj(M, g)` is the infimum of all `t > 0` for which there
are a unit-speed geodesic `γ : [0, t] → M` and a nonzero Jacobi field along `γ` that vanishes at
both endpoints, and `conj(M, g) = +∞` if there are none. No assumption is made on the Ricci tensor.
The site asks to prove or disprove the bound; `main` states it in the direction conjectured by
Gromov.

Conventions:
* The hypotheses on `M` are Mathlib's standard block for a `C^∞` Riemannian manifold
  (`Mathlib/Geometry/Manifold/Riemannian/Basic.lean`), modelled on `ℝⁿ` (so without boundary). The
  distance of `M` is the Riemannian distance (`IsRiemannianManifold`: infimum of lengths of paths)
  and it induces the topology of `M`, so `M` is Hausdorff, and with `ConnectedSpace M` it is second
  countable. `CompleteSpace M` is completeness for this distance, which by the Hopf-Rinow theorem is
  the same as geodesic completeness. A connected manifold of this kind has at most the cardinality
  of the continuum, so letting `M` range over `Type` loses nothing.
* The Levi-Civita connection, the curvature and the covariant derivative along a curve are the
  classical coordinate expressions, evaluated at a point `p` in the preferred chart `extChartAt` at
  `p`. They are tensorial, so the choice of the chart does not matter.
* `R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`, `Ric(Y, Z) = tr (X ↦ R(X, Y) Z)` and
  `Scal = tr_g Ric`. So the unit sphere `Sⁿ` has `R(X, Y) Z = g(Y, Z) X - g(X, Z) Y` and
  `Scal = n (n - 1)`, and the Jacobi equation is `J'' + R(J, γ') γ' = 0`.
* A geodesic segment on `[0, t]` and a Jacobi field along it always extend, as solutions of ordinary
  differential equations, to an open neighbourhood of `[0, t]` in `ℝ`. They are given here on such a
  neighbourhood `U`, so that all derivatives at the endpoints are two-sided.
* `conj(M, g)` is an extended nonnegative real; the infimum of the empty set is `⊤`.
-/

namespace OMA.S_gromov_conjugate_radius_scalar_curvature_bound

open Bundle
open scoped Manifold ContDiff ENNReal

/-- The model space `ℝⁿ`. -/
abbrev Model (n : ℕ) := EuclideanSpace ℝ (Fin n)

section Coordinates

variable {n : ℕ}

/-- The partial derivative `∂ᵢ f (x)`. -/
noncomputable def partialDeriv (i : Fin n) (f : Model n → ℝ) (x : Model n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The Christoffel symbol `Γᵏᵢⱼ = ½ ∑ₗ gᵏˡ (∂ᵢ gⱼₗ + ∂ⱼ gᵢₗ - ∂ₗ gᵢⱼ)` of the metric with
coefficient matrix `g`. -/
noncomputable def christoffel (g : Model n → Matrix (Fin n) (Fin n) ℝ) (k i j : Fin n)
    (x : Model n) : ℝ :=
  (1 / 2 : ℝ) * ∑ l, (g x)⁻¹ k l *
    (partialDeriv i (fun y => g y j l) x + partialDeriv j (fun y => g y i l) x -
      partialDeriv l (fun y => g y i j) x)

/-- The curvature coefficient `Rᵃᵢⱼₖ`, where `R(∂ᵢ, ∂ⱼ) ∂ₖ = ∑ₐ Rᵃᵢⱼₖ ∂ₐ` and
`R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X,Y] Z`. -/
noncomputable def curvatureCoeff (g : Model n → Matrix (Fin n) (Fin n) ℝ) (a i j k : Fin n)
    (x : Model n) : ℝ :=
  partialDeriv i (christoffel g a j k) x - partialDeriv j (christoffel g a i k) x +
    ∑ b, (christoffel g a i b x * christoffel g b j k x -
      christoffel g a j b x * christoffel g b i k x)

/-- The Ricci coefficient `Ricⱼₖ = ∑ᵢ Rⁱᵢⱼₖ`. -/
noncomputable def ricciCoeff (g : Model n → Matrix (Fin n) (Fin n) ℝ) (j k : Fin n)
    (x : Model n) : ℝ :=
  ∑ i, curvatureCoeff g i i j k x

/-- The scalar curvature `∑ⱼₖ gʲᵏ Ricⱼₖ`; it equals `n (n - 1)` on the unit sphere `Sⁿ`. -/
noncomputable def scalarCoeff (g : Model n → Matrix (Fin n) (Fin n) ℝ) (x : Model n) : ℝ :=
  ∑ j, ∑ k, (g x)⁻¹ j k * ricciCoeff g j k x

end Coordinates

section Manifold

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
  [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]

/-- The coefficient matrix `gᵢⱼ(x)` of the Riemannian metric in the chart at `p`. -/
noncomputable def metricInChart (p : M) (x : Model n) : Matrix (Fin n) (Fin n) ℝ :=
  let d := mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm x
  Matrix.of fun i j => inner ℝ (d (EuclideanSpace.single i 1)) (d (EuclideanSpace.single j 1))

variable (n) in
/-- The scalar curvature of `M` at `p`. -/
noncomputable def scalarCurvature (p : M) : ℝ :=
  scalarCoeff (metricInChart p) (extChartAt (𝓡 n) p p)

/-- The coordinates, in the chart at `p`, of a tangent vector `v` at a point `q` of that chart. -/
noncomputable def coords (p q : M) (v : TangentSpace (𝓡 n) q) : Model n :=
  mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p) q v

/-- The tangent vector at `p` whose coordinates in the chart at `p` are `c`. -/
noncomputable def ofCoords (p : M) (c : Fin n → ℝ) : TangentSpace (𝓡 n) p :=
  mfderiv (𝓡 n) (𝓡 n) (extChartAt (𝓡 n) p).symm (extChartAt (𝓡 n) p p) (WithLp.toLp 2 c)

/-- The curvature tensor `R(u, v) w` at `p`. -/
noncomputable def curvature (p : M) (u v w : TangentSpace (𝓡 n) p) : TangentSpace (𝓡 n) p :=
  ofCoords p fun a => ∑ i, ∑ j, ∑ k,
    curvatureCoeff (metricInChart p) a i j k (extChartAt (𝓡 n) p p) *
      coords p p u i * coords p p v j * coords p p w k

variable (n) in
/-- The velocity `γ'(s)` of a curve. -/
noncomputable def velocity (γ : ℝ → M) (s : ℝ) : TangentSpace (𝓡 n) (γ s) :=
  mfderiv 𝓘(ℝ, ℝ) (𝓡 n) γ s (1 : ℝ)

/-- The covariant derivative `(DV/ds)(s)` of a vector field `V` along the curve `γ`. In the chart at
`γ s` its `k`-th coordinate is `(Vᵏ)' + ∑ᵢⱼ Γᵏᵢⱼ (γⁱ)' Vʲ`. -/
noncomputable def covDeriv (γ : ℝ → M) (V : (s : ℝ) → TangentSpace (𝓡 n) (γ s)) (s : ℝ) :
    TangentSpace (𝓡 n) (γ s) :=
  ofCoords (γ s) fun k =>
    deriv (fun r => coords (γ s) (γ r) (V r) k) s +
      ∑ i, ∑ j, christoffel (metricInChart (γ s)) k i j (extChartAt (𝓡 n) (γ s) (γ s)) *
        coords (γ s) (γ s) (velocity n γ s) i * coords (γ s) (γ s) (V s) j

variable (n) in
/-- On the open set `U ⊆ ℝ` the curve `γ` is a smooth unit-speed geodesic: `|γ'| = 1` and
`D γ' / ds = 0`. -/
def IsUnitSpeedGeodesicOn (γ : ℝ → M) (U : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n) ∞ γ U ∧
    ∀ s ∈ U, ‖velocity n γ s‖ = 1 ∧ covDeriv γ (velocity n γ) s = 0

/-- On the open set `U ⊆ ℝ` the vector field `J` along `γ` is a smooth Jacobi field:
`D²J / ds² + R(J, γ') γ' = 0`. -/
def IsJacobiFieldOn (γ : ℝ → M) (J : (s : ℝ) → TangentSpace (𝓡 n) (γ s)) (U : Set ℝ) : Prop :=
  ContMDiffOn 𝓘(ℝ, ℝ) (𝓡 n).tangent ∞ (fun s => (⟨γ s, J s⟩ : TangentBundle (𝓡 n) M)) U ∧
    ∀ s ∈ U, covDeriv γ (covDeriv γ J) s + curvature (γ s) (J s) (velocity n γ s) (velocity n γ s) = 0

variable (n M) in
/-- There are a unit-speed geodesic `γ : [0, t] → M` and a Jacobi field along `γ` that vanishes at
both endpoints and is not identically zero on `[0, t]`. -/
def HasConjugateSegment (t : ℝ) : Prop :=
  ∃ (U : Set ℝ) (γ : ℝ → M) (J : (s : ℝ) → TangentSpace (𝓡 n) (γ s)),
    IsOpen U ∧ Set.Icc 0 t ⊆ U ∧ IsUnitSpeedGeodesicOn n γ U ∧ IsJacobiFieldOn γ J U ∧
      J 0 = 0 ∧ J t = 0 ∧ ∃ s ∈ Set.Icc 0 t, J s ≠ 0

variable (n M) in
/-- The conjugate radius `conj(M, g) ∈ [0, ∞]`: the infimum of all `t > 0` with a unit-speed geodesic
segment of length `t` whose endpoints are conjugate along it; `⊤` if there is none. -/
noncomputable def conjugateRadius : ℝ≥0∞ :=
  sInf {r | ∃ t : ℝ, 0 < t ∧ HasConjugateSegment n M t ∧ r = ENNReal.ofReal t}

end Manifold

/-- **Gromov's conjecture.** A complete, connected, noncompact Riemannian `n`-manifold, `n ≥ 3`, with
scalar curvature at least `n (n - 1)` has conjugate radius at most `π √((n - 2) / n)`. -/
theorem main :
    ∀ (n : ℕ), 3 ≤ n →
      ∀ (M : Type) [EMetricSpace M] [ChartedSpace (Model n) M] [IsManifold (𝓡 n) ∞ M]
        [RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x)]
        [IsContMDiffRiemannianBundle (𝓡 n) ∞ (Model n) (fun x : M => TangentSpace (𝓡 n) x)]
        [IsRiemannianManifold (𝓡 n) M] [CompleteSpace M] [ConnectedSpace M] [NoncompactSpace M],
        (∀ p : M, (n : ℝ) * ((n : ℝ) - 1) ≤ scalarCurvature n p) →
          conjugateRadius n M ≤ ENNReal.ofReal (Real.pi * √(((n : ℝ) - 2) / (n : ℝ))) := by
  sorry

end OMA.S_gromov_conjugate_radius_scalar_curvature_bound
