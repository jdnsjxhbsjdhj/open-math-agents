import Mathlib

/-!
# Degree-`n` Hypersurfaces in `ℙ^n`: Fano Index and Rational-Curve Dimensions

Source: https://mathoverflow.net/questions/382638 (question body asking for an
upper bound on the smallest degree `d` of covering genus-zero curves on a
general degree-`n` hypersurface `X ⊂ ℙ^n`).

For any `n ≥ 2` and curve degree `k ≥ 1`, compute the standard adjunction and
parameter-space expected dimensions for `X_n ⊂ ℙ^n`:
1. Canonical/anticanonical degree: `K_X = (n - (n + 1)) H = -H`, so `-K_X` has
   Fano index `1` (`(n + 1 : ℤ) - n = 1`) and `-K_X · C = k > 0`.
2. Expected dimension of the Fano scheme of lines `F_1(X_n) ⊆ Gr(2, n + 1)`:
   `2 * (n - 1) - (n + 1) = n - 3`, which is `≥ 0 ↔ 3 ≤ n` (and equals `0`
   for the cubic surface `n = 3`!).
3. Expected dimension of degree-`k` rational curves `Hom(ℙ^1, X_n)_k / PGL_2`
   passing through a general point of `X_n`:
   `((n + 1) * (k + 1) - 1) - (n * k + 1) - 3 - (n - 1) = k - 3`, independent
   of `n`, and nonnegative iff `3 ≤ k`!

What is not formalized: proving that a general degree-`n` hypersurface in `ℙ^n`
is actually covered by genus-zero curves of a bounded degree `d`.

Credit: @yhay81
-/

namespace OMA.S_mo_382638

theorem main : ∀ n : ℕ, 2 ≤ n → ((n : ℤ) + 1 - n = 1) ∧ (2 * ((n : ℤ) - 1) - ((n : ℤ) + 1) = (n : ℤ) - 3) ∧ (0 ≤ 2 * ((n : ℤ) - 1) - ((n : ℤ) + 1) ↔ 3 ≤ n) ∧ (∀ k : ℕ, 1 ≤ k → (((n : ℤ) + 1) * ((k : ℤ) + 1) - 1) - ((n : ℤ) * k + 1) - 3 - ((n : ℤ) - 1) = (k : ℤ) - 3) := by sorry

end OMA.S_mo_382638
