import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Sqrt

/-!
# What the unit-time heat density measures
Source: https://mathoverflow.net/questions/281013
See Bérard, Besson and Gallot on embedding Riemannian manifolds
by their heat kernel, and the comments on the post.

For a compact surface take H = L²(M), b the real Laplace eigenbasis,
φ its smooth representatives, λ the nonnegative eigenvalues.
Take R(x)=K(·,x,1/2). The hypotheses below are the semigroup and
symmetry identity, continuity of K at time one, the action of the
half-time heat operator on each eigenfunction, and point separation
by eigenfunctions (e.g. by spectral approximation of smooth tests).

We recover the full spectral expansion of the time-one kernel, and
show that the distance of half-time profiles gives a topological
embedding. On a homogeneous space the diagonal is constant, so the
time-one density is exactly that constant minus half the squared
profile distance. Transitivity is not automatic for a compact quotient
of a homogeneous space. Without it one must keep both diagonal terms.
Nothing here identifies this spectral distance with geodesic distance.
-/

open Filter Topology
open scoped RealInnerProductSpace

namespace OMA.S_mo_281013

theorem main : ∀ {M H : Type} [TopologicalSpace M] [CompactSpace M]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]
    (b : HilbertBasis ℕ ℝ H) (φ : ℕ → M → ℝ) (eigen : ℕ → ℝ) (R : M → H) (K : M → M → ℝ),
    Continuous (Function.uncurry K) →
    (∀ x y, K x y = ⟪R x, R y⟫) →
    (∀ i x, ⟪b i,R x⟫ = Real.exp (-(eigen i)/2) * φ i x) →
    (∀ x y, (∀ i, φ i x = φ i y) → x = y) →
    IsClosedEmbedding R ∧
    (∀ x y, K x y = ∑' i, Real.exp (-(eigen i)) * φ i x * φ i y) ∧
    (∀ x y, dist (R x) (R y)^2 = K x x - 2*K x y + K y y ∧
      dist (R x) (R y)^2 = ∑' i, Real.exp (-(eigen i)) * (φ i x - φ i y)^2) ∧
    ((∀ x y, ∃ T : M → M, T x = y ∧ ∀ p q, K (T p) (T q) = K p q) →
      ∀ x y, K x y = K x x - dist (R x) (R y)^2/2 ∧
        (x ≠ y → K x y < K x x)) := by
  sorry

end OMA.S_mo_281013
