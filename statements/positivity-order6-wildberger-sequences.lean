import Mathlib

/-!
# Wildberger-type order-6 sequences: a negative term for C = 10²⁰? infinitely many for C = 25?

Source: https://people.mpi-sws.org/~joel/publications/skolem_and_positivity_survey26.pdf
Credit: @gityonghu687

Let gamma = -7 + 24 i (so |gamma| = 25), and for an integer C >= 1 put

  u_n^(C) = C * n * (25^n - Re(gamma^n)) + Im(gamma^n),

an integer linear recurrence sequence of order 6 with characteristic polynomial
(X - 25)^2 * (X^2 + 14X + 625)^2.

The source asks two questions, and each part counts alone as an answer:

(a) For C = 10^20, is there n >= 1 with u_n^(C) < 0?
    Known: u_n > 0 for 1 <= n <= 10^10000 (Wildberger; survey authors, 2026).
(b) For Wildberger's C = 25, whose first negative term has a 69-digit index,
    are there infinitely many negative terms?

Both questions reduce to how well alpha = 1/4 + arctan(1/7)/pi is approximated from
above by rationals: u_n < 0 iff ceil(n * alpha) - n * alpha < arctan(1 / (C * n)) / pi.
The statement below records the affirmative form of each question.
-/

namespace OMA.S_positivity_order6_wildberger_sequences

-- definitions the statement needs (no sorry, no axiom)

/-- gamma = -7 + 24 i, a Gaussian integer with norm 625. -/
def gamma : GaussianInt := ⟨-7, 24⟩

/-- u_n^(C) = C * n * (25^n - Re(gamma^n)) + Im(gamma^n), an integer for natural C and n. -/
def u (C n : ℕ) : ℤ := (C : ℤ) * (n : ℤ) * ((25 : ℤ) ^ n - (gamma ^ n).re) + (gamma ^ n).im

theorem main : (∃ n : ℕ, 1 ≤ n ∧ u (10 ^ 20) n < 0) ∧
    (∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ u 25 n < 0) := by
  sorry

end OMA.S_positivity_order6_wildberger_sequences
