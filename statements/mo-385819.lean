import Mathlib

/-!
# Work of Atkin on the 26th power of eta

Source: https://mathoverflow.net/questions/385819
Credit: @Kay0k1

The post asks about Atkin's unpublished formula for the 26th power of the Dedekind eta function,
quoted by Dyson. Up to the factor q to the power 13/12, eta to the 26th power is the infinite
product of (1 - q^k)^26 over k at least 1. Atkin's formula, and Serre's later theorem that this
power is lacunary, explain why many of its coefficients vanish.

Here `eta26 N` is the truncated product of (1 - X^(k+1))^26 for k below N, as an integer power
series. The statement proves:
1. The coefficient of X^n is the same in `eta26 M` and `eta26 (M + 1)` whenever n is at most M, so
   for M large the coefficients of degree below 54 are those of the infinite product.
2. For every M at least 54 the first coefficients are 1, -26, 299, -1950, 7475, and among the
   degrees n below 54 the coefficient vanishes exactly for n in 9, 20, 31, 42, 43, 53. These are
   the first instances of the vanishing that Atkin's formula and Serre's lacunarity predict.
-/

namespace OMA.S_mo_385819

open PowerSeries

/-- The product of `(1 - X ^ (k + 1))` over `k < N`, raised to the 26th power. -/
noncomputable def eta26 (N : ℕ) : PowerSeries ℤ :=
  (∏ k ∈ Finset.range N, (1 - X ^ (k + 1))) ^ 26

theorem main :
    (∀ M n : ℕ, n ≤ M → coeff n (eta26 (M + 1)) = coeff n (eta26 M)) ∧
    (∀ M : ℕ, 54 ≤ M →
      coeff 0 (eta26 M) = 1 ∧ coeff 1 (eta26 M) = -26 ∧ coeff 2 (eta26 M) = 299 ∧
      coeff 3 (eta26 M) = -1950 ∧ coeff 4 (eta26 M) = 7475 ∧
      ∀ n < 54, (coeff n (eta26 M) = 0 ↔ n ∈ ({9, 20, 31, 42, 43, 53} : Finset ℕ))) := by
  sorry

end OMA.S_mo_385819
