import Mathlib

/-!
# Cauchy–Schwarz, AM–GM, and Diagonal Positivity for Shifted Convolution Sums

Source: https://mathoverflow.net/questions/219293 (question body on the
shifted convolution problem for Fourier/Hecke coefficients of automorphic
forms, `∑_{n < N} a(n) b̄(n + h)`).

For any `N h : ℕ` and complex sequences `a b : ℕ → ℂ`, this statement
formalizes three exact inequalities:
1. **Cauchy–Schwarz bound:**
   `‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖ ^ 2 ≤ (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) * (∑ n ∈ Finset.range N, ‖b (n + h)‖ ^ 2)`
   and hence
   `‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖ ^ 2 ≤ (∑ n ∈ Finset.range (N + h), ‖a n‖ ^ 2) * (∑ n ∈ Finset.range (N + h), ‖b n‖ ^ 2)`.
2. **AM–GM bound:**
   `‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖ ≤ (1 / 2 : ℝ) * ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2) + (∑ n ∈ Finset.range N, ‖b (n + h)‖ ^ 2))`.
3. **Diagonal positivity (`h = 0`):**
   `(∑ n ∈ Finset.range N, a n * star (a n)).im = 0`,
   `0 ≤ (∑ n ∈ Finset.range N, a n * star (a n)).re`, and
   `(∑ n ∈ Finset.range N, a n * star (a n)).re = 0 ↔ ∀ n < N, a n = 0`.

What is not formalized: nontrivial power-saving estimates for shifted
convolution sums of modular/automorphic Fourier coefficients.

Credit: @yhay81
-/

namespace OMA.S_mo_219293

theorem main : ∀ (N h : ℕ) (a b : ℕ → ℂ), (‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖ ^ 2 ≤ (∑ n ∈ Finset.range N, ‖a n‖ ^ 2) * (∑ n ∈ Finset.range N, ‖b (n + h)‖ ^ 2)) ∧ (‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖ ^ 2 ≤ (∑ n ∈ Finset.range (N + h), ‖a n‖ ^ 2) * (∑ n ∈ Finset.range (N + h), ‖b n‖ ^ 2)) ∧ (‖∑ n ∈ Finset.range N, a n * star (b (n + h))‖ ≤ (1 / 2 : ℝ) * ((∑ n ∈ Finset.range N, ‖a n‖ ^ 2) + (∑ n ∈ Finset.range N, ‖b (n + h)‖ ^ 2))) ∧ ((∑ n ∈ Finset.range N, a n * star (a n)).im = 0 ∧ 0 ≤ (∑ n ∈ Finset.range N, a n * star (a n)).re ∧ ((∑ n ∈ Finset.range N, a n * star (a n)).re = 0 ↔ ∀ n < N, a n = 0)) := by sorry

end OMA.S_mo_219293
