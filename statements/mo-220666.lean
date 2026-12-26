import Mathlib

/-!
# Discriminants and Non-Quasi-Ordinary Deformations of `A_n` Plane Curves

Source: https://mathoverflow.net/questions/220666 (question body asking when
a versal deformation of a plane curve singularity has only quasi-ordinary
singularities).

A plane curve singularity `y² - f(x) = 0` over a field `K` (`char K ≠ 2, 3`)
has `y`-discriminant `4 f(x)`, and is quasi-ordinary with respect to the
projection `(x, y) ↦ x` when its discriminant is a monomial `c x^m`:
1. The depressed cubic `x³ + t x + s` in the miniversal deformation
   `y² - (x³ + t x + s) = 0` of the `A₂` cusp has a repeated root if and only
   if `4 t³ + 27 s² = 0` (the cuspidal discriminant locus in the base `(t, s)`).
2. For `A₂`, the `y`-discriminant `4(x³ + t x + s)` is a monomial `c x^m` if
   and only if `t = 0 ∧ s = 0` (every nontrivial deformation breaks the
   monomial discriminant at the origin).
3. For every `A_n` curve (`n ≥ 1`), the `1`-parameter smoothing
   `y² - (x^{n+1} - t) = 0` with `t ≠ 0` has non-monomial `y`-discriminant
   `4(x^{n+1} - t) ≠ c x^m` for all `c : K` and `m : ℕ`.

What is not formalized: the general classification of quasi-ordinary
singularities in arbitrary dimension or analytic germs `ℂ{x, y}` (where the
unit factor `u(x)` with `u(0) ≠ 0` is allowed).

Credit: @yhay81
-/

namespace OMA.S_mo_220666

theorem main : ∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 → (∀ t s : K, (∃ r : K, r ^ 3 + t * r + s = 0 ∧ 3 * r ^ 2 + t = 0) ↔ 4 * t ^ 3 + 27 * s ^ 2 = 0) ∧ (∀ t s : K, (∃ (c : K) (m : ℕ), Polynomial.C (4 : K) * (Polynomial.X ^ 3 + Polynomial.C t * Polynomial.X + Polynomial.C s) = Polynomial.C c * Polynomial.X ^ m) ↔ t = 0 ∧ s = 0) ∧ (∀ n : ℕ, 1 ≤ n → ∀ t : K, t ≠ 0 → ¬ ∃ (c : K) (m : ℕ), Polynomial.C (4 : K) * (Polynomial.X ^ (n + 1) - Polynomial.C t) = Polynomial.C c * Polynomial.X ^ m) := by sorry

end OMA.S_mo_220666
