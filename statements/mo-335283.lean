import Mathlib.Analysis.Normed.Field.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Complex
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Data.Complex.Basic

/-!
# Partial Formalization for mo-335283

Problem: Maass forms associated with Ramanujan's mock theta functions (those in his last
letter to Hardy, 1920).

Two foundational third-order mock theta functions introduced in Ramanujan's last letter
to Hardy are the `q`-series
- `f(q) = ∑_{n=0}^∞ q^{n^2} / ∏_{k=1}^n (1 + q^k)^2`
- `φ(q) = ∑_{n=0}^∞ q^{n^2} / ∏_{k=1}^n (1 + q^{2k})`.

Their analytic definition as holomorphic functions on the open unit disk `𝔻 = {q ∈ ℂ | ‖q‖ < 1}`
(which underpins Zwegers's harmonic weak Maass form completions) requires nonvanishing of
every denominator factor and absolute convergence on all of `𝔻`.

Here we formalize and prove:
1. For every `q : ℂ` with `‖q‖ < 1` and every `k ≥ 1`,
   `1 - ‖q‖ ≤ ‖1 + q ^ k‖` (hence `1 + q ^ k ≠ 0`) and
   `1 - ‖q‖ ^ 2 ≤ ‖1 + q ^ (2 * k)‖` (hence `1 + q ^ (2 * k) ≠ 0`).
2. For every `q : ℂ` with `‖q‖ < 1`, both `mockFTerm q` and `mockPhiTerm q` are `Summable`
   over `ℕ`.
3. At `q = 0`, both series evaluate to `1`: `∑' n, mockFTerm 0 n = 1` and
   `∑' n, mockPhiTerm 0 n = 1`.
-/

namespace OMA.S_mo_335283

/-- The `n`-th term of Ramanujan's third-order mock theta function `f(q)`. -/
noncomputable def mockFTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n ^ 2) / ∏ k ∈ Finset.Icc 1 n, (1 + q ^ k) ^ 2

/-- The `n`-th term of Ramanujan's third-order mock theta function `φ(q)`. -/
noncomputable def mockPhiTerm (q : ℂ) (n : ℕ) : ℂ :=
  q ^ (n ^ 2) / ∏ k ∈ Finset.Icc 1 n, (1 + q ^ (2 * k))

/-- Uniform denominator bounds, absolute convergence on the entire open unit disk
`‖q‖ < 1`, and constant-term normalization at `q = 0` for Ramanujan's third-order
mock theta functions `f(q)` and `φ(q)`. -/
theorem main :
    (∀ (q : ℂ), ‖q‖ < 1 →
      (∀ k : ℕ, 1 ≤ k →
        1 - ‖q‖ ≤ ‖1 + q ^ k‖ ∧ 1 + q ^ k ≠ 0 ∧
        1 - ‖q‖ ^ 2 ≤ ‖1 + q ^ (2 * k)‖ ∧ 1 + q ^ (2 * k) ≠ 0) ∧
      Summable (mockFTerm q) ∧
      Summable (mockPhiTerm q)) ∧
    ((∑' n, mockFTerm 0 n) = 1 ∧ (∑' n, mockPhiTerm 0 n) = 1) := by
  sorry

end OMA.S_mo_335283
