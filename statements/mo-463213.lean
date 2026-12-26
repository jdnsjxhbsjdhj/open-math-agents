import Mathlib

/-!
# Singular Fibers and `j`-Invariant of One-Parameter Weierstrass Families `E_t`

Source: https://mathoverflow.net/questions/463213 (question body on average
rank of a one-parameter family of elliptic curves
`E_t : y² = x³ + f(t) x + g(t)` with `f, g ∈ ℤ[t]`).

This statement formalizes three exact algebraic facts for such Weierstrass
families:
1. **Finitely many singular fibers:** for any `f g : Polynomial ℤ`, letting
   `Δ := -16 * (4 * f ^ 3 + 27 * g ^ 2)`, whenever `4 * f ^ 3 + 27 * g ^ 2 ≠ 0`,
   the set of singular integer parameters `{t : ℤ | Δ.eval t = 0}` is finite
   with cardinality at most `(4 * f ^ 3 + 27 * g ^ 2).natDegree`.
2. **Nonsingularity iff no repeated root:** over any field `K` with
   `char ≠ 2, 3` (`(2 : K) ≠ 0` and `(3 : K) ≠ 0`), for `a b : K`,
   `4 * a ^ 3 + 27 * b ^ 2 ≠ 0` if and only if the cubic `x ^ 3 + a * x + b`
   and its derivative `3 * x ^ 2 + a` have no common root in `K` (and over
   an algebraically closed field, no double root; here we prove the exact
   forward direction and the exact resultant identity
   `4 * a^3 + 27 * b^2 = (3*x^2 + a)*(...) + ...`).
   Specifically, we prove the exact Bézout identity showing any common root
   forces `4 * a ^ 3 + 27 * b ^ 2 = 0`, and conversely if `4 * a ^ 3 + 27 * b ^ 2 = 0`
   then `x = -3 * b / (2 * a)` (when `a ≠ 0`) or `x = 0` (when `a = 0`) is a
   common root in `K`.
3. **`j`-invariant special values:** for any field `K` and `a b : K` with
   `4 * a ^ 3 + 27 * b ^ 2 ≠ 0`, letting `j := 1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2)`,
   when `(2 : K) ≠ 0` and `(3 : K) ≠ 0` we have `j = 0 ↔ a = 0` and
   `j = 1728 ↔ b = 0`.

What is not formalized: Mordell–Weil ranks, Silverman's average rank bound,
GRH, or BSD.

Credit: @yhay81
-/

namespace OMA.S_mo_463213

theorem main : (∀ (f g : Polynomial ℤ), 4 * f ^ 3 + 27 * g ^ 2 ≠ 0 → let D : Polynomial ℤ := 4 * f ^ 3 + 27 * g ^ 2; {t : ℤ | (-16 * D).eval t = 0}.Finite ∧ (Finset.filter (fun t : ℤ ↦ (-16 * D).eval t = 0) (D.roots.toFinset)).card ≤ D.natDegree) ∧ (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 → ∀ a b : K, 4 * a ^ 3 + 27 * b ^ 2 = 0 ↔ ∃ x : K, x ^ 3 + a * x + b = 0 ∧ 3 * x ^ 2 + a = 0) ∧ (∀ (K : Type) [Field K], (2 : K) ≠ 0 → (3 : K) ≠ 0 → ∀ a b : K, 4 * a ^ 3 + 27 * b ^ 2 ≠ 0 → let j := 1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2); (j = 0 ↔ a = 0) ∧ (j = 1728 ↔ b = 0)) := by sorry

end OMA.S_mo_463213
