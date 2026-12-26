import Mathlib

/-!
# A sharp symmetric polynomial lower bound for exponential Shannon entropy

Source: https://math.stackexchange.com/questions/5149777/a-polynomial-lower-bound-for-e-sum-x-i-ln-x-i
Reference: https://zenodo.org/records/23176453
Credit: @JJYYY-JJY

Let `p₁, …, pₙ` be nonnegative real numbers with sum `1`, and let `H = -∑ pᵢ ln pᵢ` with
`0 ln 0 = 0`. For `1 ≤ k ≤ n`, let `e_k` be the sum of the products of the entries over all
`k`-element subsets of the indices. Is `exp H ≥ ∑_{k=1}^n k · k! · e_k`, with equality exactly when
the positive entries are all equal? (Dang Dang proved it for `n ≤ 2` and asks about every `n ≥ 3`.)

Conventions:
* A distribution is `p : Fin n → ℝ` with nonnegative entries summing to `1` (so `n ≥ 1`).
* `entropy p = -∑ i, p i * Real.log (p i)`; since `Real.log 0 = 0` in Mathlib, a zero entry
  contributes `0`, which is the convention `0 ln 0 = 0`.
* `esymm p k` is the sum, over all `k`-element sets `s` of indices, of `∏ i ∈ s, p i`.
* `bound p = ∑_{k=1}^n k · k! · esymm p k`.
* `main` states, for every `n` and every such `p`, the inequality `bound p ≤ exp (entropy p)`
  together with the equality case: equality holds if and only if any two positive entries are
  equal. A proof of `main` or of its negation resolves the question.
-/

namespace OMA.S_mse_5149777_exponential_entropy

open Finset

/-- Shannon entropy of `p` with the natural logarithm; zero entries contribute `0`. -/
noncomputable def entropy {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  -∑ i, p i * Real.log (p i)

/-- The `k`-th elementary symmetric polynomial of the entries of `p`. -/
noncomputable def esymm {n : ℕ} (p : Fin n → ℝ) (k : ℕ) : ℝ :=
  ∑ s ∈ (univ : Finset (Fin n)).powersetCard k, ∏ i ∈ s, p i

/-- The polynomial `∑_{k=1}^n k · k! · e_k` of the entries of `p`. -/
noncomputable def bound {n : ℕ} (p : Fin n → ℝ) : ℝ :=
  ∑ k ∈ Icc 1 n, (k : ℝ) * (k.factorial : ℝ) * esymm p k

/-- For every probability vector `p` (nonnegative entries with sum `1`),
`∑_{k=1}^n k · k! · e_k(p) ≤ exp H(p)`, with equality exactly when the positive entries of `p` are
all equal. -/
theorem main : ∀ (n : ℕ) (p : Fin n → ℝ), (∀ i, 0 ≤ p i) → ∑ i, p i = 1 →
    bound p ≤ Real.exp (entropy p) ∧
      (bound p = Real.exp (entropy p) ↔ ∀ i j, 0 < p i → 0 < p j → p i = p j) := by
  sorry

end OMA.S_mse_5149777_exponential_entropy
