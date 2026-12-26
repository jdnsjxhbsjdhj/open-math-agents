import Mathlib

/-!
# Why k-forms on quasiconformal manifolds carry the exponent n over k

Source: https://mathoverflow.net/questions/309630
Credit: @Kay0k1

Linear model of the change of coordinates for differential k-forms on R^n.
The pullback of ω by a linear map A is x ↦ (ω (A x)) ∘ A.
Part 1: if A has nonzero determinant and distortion ‖A‖^n ≤ K |det A|, the integral of
‖·‖^(n/k) grows by a factor of at most K.
Part 2: a bound that is uniform over all dilations (which are conformal) for one form with
finite nonzero p-th power integral forces p k = n.  In particular p = 2 forces n = 2 k.
-/

namespace OMA.S_mo_309630

/-- Covectors of degree k on R^n, with the operator norm. -/
abbrev Covector (n k : ℕ) : Type :=
  ContinuousAlternatingMap ℝ (EuclideanSpace ℝ (Fin n)) ℝ (Fin k)

/-- Pullback of a k-form along a linear map. -/
noncomputable def pullback {n k : ℕ}
    (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (ω : EuclideanSpace ℝ (Fin n) → Covector n k) :
    EuclideanSpace ℝ (Fin n) → Covector n k :=
  fun x => (ω (A x)).compContinuousLinearMap A

/-- The integral of the p-th power of the pointwise norm. -/
noncomputable def energy {n k : ℕ} (p : ℝ)
    (ω : EuclideanSpace ℝ (Fin n) → Covector n k) : ENNReal :=
  ∫⁻ x, ‖ω x‖ₑ ^ p

theorem main :
    (∀ (n k : ℕ), 1 ≤ k →
      ∀ (A : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) (K : ℝ),
        LinearMap.det A.toLinearMap ≠ 0 →
        ‖A‖ ^ n ≤ K * |LinearMap.det A.toLinearMap| →
        ∀ ω : EuclideanSpace ℝ (Fin n) → Covector n k,
          energy ((n : ℝ) / k) (pullback A ω) ≤ ENNReal.ofReal K * energy ((n : ℝ) / k) ω) ∧
    (∀ (n k : ℕ) (p : ℝ), 0 ≤ p →
      ∀ ω : EuclideanSpace ℝ (Fin n) → Covector n k,
        energy p ω ≠ 0 → energy p ω ≠ ⊤ →
        (∃ C : ENNReal, C ≠ ⊤ ∧ ∀ t : ℝ, 0 < t →
          energy p (pullback (t • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin n))) ω)
            ≤ C * energy p ω) →
        p * k = n) := by
  sorry

end OMA.S_mo_309630
