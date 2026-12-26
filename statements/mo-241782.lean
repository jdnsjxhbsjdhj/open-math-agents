import Mathlib

/-!
# Jones polynomials stay positive at index at least 4

Source: https://mathoverflow.net/questions/241782
Credit: @Kay0k1

The post asks whether N in M_infinity is of depth 2 for an infinite depth finite index subfactor.
Main proves two elementary facts framing that question. With t = 1/index, the Jones polynomials
P_0 = P_1 = 1, P_(n+2) = P_(n+1) - t P_n stay positive for all n when index is at least 4 (so the
Jones projection relations never truncate, the only regime where infinite depth occurs), while at
t = 2/5 positivity fails at n = 4; and the indices d^(n+1) of N in M_n are unbounded, so
N in M_infinity has infinite index.
Scope: real-number recursion and growth only; no von Neumann algebras, no bimodules, and the
depth 2 question itself is not answered. Weak fit, flagged for coordinator hold.
-/

namespace OMA.S_mo_241782

noncomputable def jonesP (t : ℝ) : ℕ → ℝ
  | 0 => 1
  | 1 => 1
  | (n + 2) => jonesP t (n + 1) - t * jonesP t n

theorem main :
    (∀ t : ℝ, 0 ≤ t → t ≤ 1 / 4 → ∀ n : ℕ, 0 < jonesP t n ∧ jonesP t n ≤ 2 * jonesP t (n + 1)) ∧
      (0 < jonesP (2 / 5) 3 ∧ jonesP (2 / 5) 4 < 0) ∧
      (∀ d : ℝ, 1 < d → ∀ C : ℝ, ∃ n : ℕ, C < d ^ (n + 1)) := by
  sorry

end OMA.S_mo_241782
