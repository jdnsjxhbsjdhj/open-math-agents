import Mathlib

/-!
# Do closed nonpositively curved manifolds with nonzero Euler characteristic have positive simplicial volume?

Source: https://lefttosolve.com/p/simplicial-volume-euler-characteristic-conjecture and the papers it cites:
https://arxiv.org/abs/2506.09524 (Conjecture 2, due to Gromov, for aspherical manifolds, and Theorem 1.1, the case of
dimension four) and https://arxiv.org/abs/2612.26732 (introduction).
Credit: @Pampasgras

The conjecture. Let M be a closed Riemannian manifold of dimension n > 4 with nonpositive sectional curvature.
If the Euler characteristic of M is not zero, then the simplicial volume of M is positive. (Such M is aspherical
by the Cartan-Hadamard theorem, so this is a case of Gromov's conjecture that a closed aspherical manifold with
simplicial volume zero has Euler characteristic zero.)

Conventions.
* Closed means compact, Hausdorff, smooth and without boundary (charts in all of ℝⁿ). Second countability follows.
  Each such manifold is diffeomorphic to one in `Type`.
* Orientation. The simplicial volume is defined in both papers for oriented M, by the fundamental class. An
  orientation is given here by an integral cycle z that represents the fundamental class. So M is orientable, and
  both orientations are covered. For M not orientable the papers take half the simplicial volume of the orientation
  double cover. As the Euler characteristic doubles and the metric lifts, the claim for M is then the claim for its
  double cover, which is included here.
* Connectedness is not assumed. Both invariants are additive over components, as in section 2 of the first
  paper, so this says the same as the statement for connected M.
* Singular chains are finitely supported functions on the continuous maps from the standard simplex, with the usual
  alternating boundary. An integral cycle z represents a fundamental class if, for each point x of M, it generates
  the local homology H_n(M, M ∖ {x}; ℤ), which is infinite cyclic (Hatcher, Algebraic Topology, section 3.3).
* The simplicial volume is the infimum of the sums of |a_σ| over the real singular cycles ∑ a_σ σ that
  are homologous to z over ℝ. It is a real number, as z itself is one of these cycles.
* The Euler characteristic is ∑ (-1)^i dim H_i(M; ℝ) for i = 0, ..., n, with Mathlib's singular homology. The homology of
  an n-manifold vanishes above degree n, and it is finite dimensional as M is compact.
* Curvature is written in the charts of M with the classical formulas: Christoffel symbols of the metric matrix, and
  R(∂ᵢ, ∂ⱼ) ∂ₖ = ∑ₐ Rᵃᵢⱼₖ ∂ₐ with R(X, Y) Z = ∇_X ∇_Y Z - ∇_Y ∇_X Z - ∇_[X, Y] Z. The sectional curvature of the
  plane of u and v is ⟨R(u, v) v, u⟩ / (|u|² |v|² - ⟨u, v⟩²). The denominator is positive, and the numerator is 0 when u and v
  are linearly dependent. So the curvature is nonpositive if and only if ⟨R(u, v) v, u⟩ ≤ 0 for all u, v. With this sign
  the round sphere is positive and hyperbolic space is negative.
  The formulas follow the merged statement wp-hopf-conjecture on this site.
-/

open scoped Manifold ContDiff

namespace OMA.S_simplicial_volume_euler_characteristic_conjecture

section Chains

variable (A : Type) [CommRing A] {X : Type} [TopologicalSpace X]

/-- Singular k-simplices of X. -/
abbrev Simplex (k : ℕ) (X : Type) [TopologicalSpace X] : Type :=
  C(stdSimplex ℝ (Fin (k + 1)), X)

/-- The i-th face of a singular simplex. -/
noncomputable def face {k : ℕ} (i : Fin (k + 2)) (σ : Simplex (k + 1) X) : Simplex k X :=
  σ.comp ⟨stdSimplex.map i.succAbove, stdSimplex.continuous_map i.succAbove⟩

/-- Singular k-chains of X with coefficients in A. -/
abbrev Chain (k : ℕ) (X : Type) [TopologicalSpace X] : Type := Simplex k X →₀ A

/-- The singular boundary ∂σ = ∑ᵢ (-1)ⁱ (i-th face of σ), from (k + 1)-chains to k-chains. -/
noncomputable def boundary (k : ℕ) : Chain A (k + 1) X →ₗ[A] Chain A k X :=
  Finsupp.lsum A fun σ => ∑ i : Fin (k + 2), (-1 : A) ^ (i : ℕ) • Finsupp.lsingle (face i σ)

/-- The boundary of the k-chain c lies in the set P of singular simplices: each simplex with a nonzero coefficient
in ∂c is in P. In degree 0 the boundary is zero and there is no condition. If P is empty, this says that c is a
cycle. -/
def BoundaryIn {A : Type} [CommRing A] (P : (j : ℕ) → Set (Simplex j X)) : (k : ℕ) → Chain A k X → Prop
  | 0, _ => True
  | k + 1, c => ∀ σ ∈ (boundary A k c).support, σ ∈ P k

/-- The singular simplices of X that do not meet the point x, that is, those of X ∖ {x}. -/
def avoiding (x : X) (j : ℕ) : Set (Simplex j X) := {σ | x ∉ Set.range σ}

/-- z is an integral n-cycle that generates H_n(X, X ∖ {x}; ℤ) for all x: each relative cycle w of (X, X ∖ {x}) is
an integer multiple of z up to a boundary and a chain in X ∖ {x}. -/
def IsFundamentalCycle (n : ℕ) (z : Chain ℤ n X) : Prop :=
  BoundaryIn (fun _ => ∅) n z ∧
    ∀ (x : X) (w : Chain ℤ n X), BoundaryIn (avoiding x) n w →
      ∃ (m : ℤ) (b : Chain ℤ (n + 1) X),
        ∀ σ ∈ (w - m • z - boundary ℤ n b).support, σ ∈ avoiding x n

/-- The infimum of the ℓ¹ norms of the real cycles c homologous to z. -/
noncomputable def simplicialVolume {n : ℕ} (z : Chain ℤ n X) : ℝ :=
  sInf {r : ℝ | ∃ b : Chain ℝ (n + 1) X, ∃ c : Chain ℝ n X,
    c = z.mapRange (Int.cast : ℤ → ℝ) Int.cast_zero + boundary ℝ n b ∧
    r = ∑ σ ∈ c.support, |c σ|}

/-- The Euler characteristic of an n-manifold X, from singular homology with real coefficients. -/
noncomputable def eulerCharacteristic (n : ℕ) (X : Type) [TopologicalSpace X] : ℤ :=
  ∑ i ∈ Finset.range (n + 1), (-1 : ℤ) ^ i *
    (Module.finrank ℝ (((AlgebraicTopology.singularHomologyFunctor (ModuleCat ℝ) i).obj
      (ModuleCat.of ℝ ℝ)).obj (TopCat.of X)) : ℤ)

end Chains

section Curvature

/-- The model space ℝⁿ. -/
abbrev E (n : ℕ) := EuclideanSpace ℝ (Fin n)

/-- The partial derivative ∂ᵢ f (x). -/
noncomputable def partialDeriv {n : ℕ} (i : Fin n) (f : E n → ℝ) (x : E n) : ℝ :=
  fderiv ℝ f x (EuclideanSpace.single i 1)

/-- The Christoffel symbol Γᵃᵢⱼ = ½ ∑_b G^{ab} (∂ᵢ G_{jb} + ∂ⱼ G_{ib} - ∂_b G_{ij}). -/
noncomputable def christoffel {n : ℕ} (G : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n)
    (a i j : Fin n) : ℝ :=
  (1 / 2 : ℝ) * ∑ b, (G x)⁻¹ a b * (partialDeriv i (fun y => G y j b) x +
    partialDeriv j (fun y => G y i b) x - partialDeriv b (fun y => G y i j) x)

/-- The curvature coefficient Rᵃᵢⱼₖ, where R(∂ᵢ, ∂ⱼ) ∂ₖ = ∑ₐ Rᵃᵢⱼₖ ∂ₐ. -/
noncomputable def riemann {n : ℕ} (G : E n → Matrix (Fin n) (Fin n) ℝ) (x : E n)
    (a i j k : Fin n) : ℝ :=
  partialDeriv i (fun y => christoffel G y a j k) x -
    partialDeriv j (fun y => christoffel G y a i k) x +
    ∑ b, (christoffel G x a i b * christoffel G x b j k -
      christoffel G x a j b * christoffel G x b i k)

/-- ⟨R(u, v) v, u⟩ at x, for the metric with matrix G. -/
noncomputable def curvatureForm {n : ℕ} (G : E n → Matrix (Fin n) (Fin n) ℝ) (x u v : E n) : ℝ :=
  ∑ i, ∑ j, ∑ k, ∑ a, ∑ b, u i * v j * v k * u b * G x a b * riemann G x a i j k

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M]

/-- Smooth Riemannian metrics on M. -/
abbrev SmoothMetric (n : ℕ) (M : Type) [TopologicalSpace M] [ChartedSpace (E n) M]
    [IsManifold (𝓡 n) ∞ M] : Type :=
  Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (E n) (TangentSpace (𝓡 n) (M := M))

/-- The matrix of the metric g in the chart at p. -/
noncomputable def chartMetric (g : SmoothMetric n M) (p : M) (x : E n) :
    Matrix (Fin n) (Fin n) ℝ := fun i j =>
  g.inner ((chartAt (E n) p).symm x)
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (E n) p).symm x (EuclideanSpace.single i 1))
    (mfderiv (𝓡 n) (𝓡 n) (chartAt (E n) p).symm x (EuclideanSpace.single j 1))

/-- All sectional curvatures of g are nonpositive. -/
def NonpositiveSectionalCurvature (g : SmoothMetric n M) : Prop :=
  ∀ p : M, ∀ x ∈ (chartAt (E n) p).target, ∀ u v : E n,
    curvatureForm (chartMetric g p) x u v ≤ 0

end Curvature

/-- A closed Riemannian manifold M of dimension n > 4 with nonpositive sectional curvature and nonzero Euler
characteristic has positive simplicial volume. The cycle z represents the fundamental class of M. -/
theorem main : ∀ (n : ℕ) (M : Type) [TopologicalSpace M] [T2Space M] [CompactSpace M]
    [ChartedSpace (E n) M] [IsManifold (𝓡 n) ∞ M] (g : SmoothMetric n M)
    (z : Chain ℤ n M),
    4 < n → NonpositiveSectionalCurvature g → IsFundamentalCycle n z →
    eulerCharacteristic n M ≠ 0 → 0 < simplicialVolume z := by
  sorry

end OMA.S_simplicial_volume_euler_characteristic_conjecture
