import Mathlib

/-!
# Deterministic forms of a linear chance constraint: the Gaussian case, its convexity, and the exponential moment bound

Source: https://mathoverflow.net/questions/272953
Credit: @Kay0k1

The post asks for tools that turn the chance constraint P(⟪ξ, x⟫ ≥ b) ≤ ε into a deterministic one.  It recalls that for a
Gaussian vector ξ with mean m and covariance S the constraint is equivalent to the second order cone constraint
b - ⟪m, x⟫ ≥ q ‖S^(1/2) x‖, where q is the quantile of order 1 - ε of the standard normal law, and calls it convex.  It also
recalls the approximation by exponential moments.  main states precisely when these reductions are correct.

* tail q is the probability that a standard normal variable is at least q.
* feasible m S b ε is the set of x that satisfy the chance constraint for the Gaussian law with mean m and covariance S.
* root S is the operator given by the positive semidefinite square root of the matrix S.
-/

namespace OMA.S_mo_272953

open MeasureTheory ProbabilityTheory
open scoped RealInnerProductSpace MatrixOrder

/-- The upper tail of the standard normal law. -/
noncomputable def tail (q : ℝ) : ℝ := (gaussianReal 0 1).real (Set.Ici q)

/-- The operator S^(1/2). -/
noncomputable def root {n : ℕ} (S : Matrix (Fin n) (Fin n) ℝ) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt S)

/-- The points x that satisfy the Gaussian chance constraint. -/
def feasible {n : ℕ} (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ) (b ε : ℝ) :
    Set (EuclideanSpace ℝ (Fin n)) :=
  {x | (multivariateGaussian m S).real {ξ | b ≤ ⟪ξ, x⟫} ≤ ε}

theorem main :
    -- for every ε strictly between 0 and 1 there is exactly one quantile q
    (∀ ε : ℝ, 0 < ε → ε < 1 → ∃! q : ℝ, tail q = ε) ∧
    -- the second order cone form, which is exact if S^(1/2) x is not zero
    (∀ (n : ℕ) (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ), S.PosSemidef →
      ∀ (b q : ℝ) (x : EuclideanSpace ℝ (Fin n)), root S x ≠ 0 →
        (x ∈ feasible m S b (tail q) ↔ q * ‖root S x‖ ≤ b - ⟪m, x⟫)) ∧
    -- if S^(1/2) x is zero the correct inequality is strict
    (∀ (n : ℕ) (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ), S.PosSemidef →
      ∀ (b ε : ℝ) (x : EuclideanSpace ℝ (Fin n)), 0 ≤ ε → ε < 1 → root S x = 0 →
        (x ∈ feasible m S b ε ↔ ⟪m, x⟫ < b)) ∧
    -- for ε < 1 the feasible sets are all convex if and only if ε < 1/2
    (∀ ε : ℝ, ε < 1 →
      ((∀ (n : ℕ) (m : EuclideanSpace ℝ (Fin n)) (S : Matrix (Fin n) (Fin n) ℝ), S.PosSemidef →
        ∀ b : ℝ, Convex ℝ (feasible m S b ε)) ↔ ε < 1 / 2)) ∧
    -- for an arbitrary law of ξ, a bound on one exponential moment implies the chance constraint
    (∀ (n : ℕ) (P : Measure (EuclideanSpace ℝ (Fin n))) [IsProbabilityMeasure P] (b ε t : ℝ)
      (x : EuclideanSpace ℝ (Fin n)), 0 < t → Integrable (fun ξ => Real.exp (t * (⟪ξ, x⟫ - b))) P →
        ∫ ξ, Real.exp (t * (⟪ξ, x⟫ - b)) ∂P ≤ ε → P.real {ξ | b ≤ ⟪ξ, x⟫} ≤ ε) := by
  sorry

end OMA.S_mo_272953
