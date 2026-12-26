import Mathlib

/- Testing the proposed definition of symplectic Kodaira dimension by the signs of K^k times omega^(n-k) on products of n surfaces. In the cohomology ring the classes h i (area class of factor i) square to zero, the canonical class is the sum of c i times h i with c i = 2 g i - 2, a product symplectic class is the sum of a i times h i with a i positive, and integration reads off the coefficient of the product of all h i. When every c i is nonnegative the number K^k omega^(n-k) is positive exactly when k is at most the number of hyperbolic factors, so the largest such k is the Kodaira dimension for every product symplectic class. When there are both a sphere factor and a hyperbolic factor the sign of K omega^(n-1) depends on the symplectic class, so the naive sign definition fails outside the nef case. -/
namespace OMA.S_mo_230125
open MvPolynomial

/-- The linear class with coefficients c. -/
noncomputable def cls {n : ℕ} (c : Fin n → ℚ) : MvPolynomial (Fin n) ℚ := ∑ i, C (c i) * X i

/-- Intersection number of K^k and omega^(n-k). -/
noncomputable def num {n : ℕ} (c a : Fin n → ℚ) (k : ℕ) : ℚ :=
  coeff (∑ i, Finsupp.single i 1) (cls c ^ k * cls a ^ (n - k))

theorem main : (∀ (n : ℕ) (c a : Fin n → ℚ), (∀ i, 0 ≤ c i) → (∀ i, 0 < a i) → ∀ k ≤ n,
      (0 < num c a k ↔ k ≤ (Finset.univ.filter fun i => 0 < c i).card) ∧
      (num c a k = 0 ↔ (Finset.univ.filter fun i => 0 < c i).card < k)) ∧
    (∀ (n : ℕ) (c : Fin n → ℚ), (∃ i, c i < 0) → (∃ j, 0 < c j) →
      ∃ a b : Fin n → ℚ, (∀ i, 0 < a i) ∧ (∀ i, 0 < b i) ∧ num c a 1 < 0 ∧ 0 < num c b 1) := by
  sorry

end OMA.S_mo_230125
