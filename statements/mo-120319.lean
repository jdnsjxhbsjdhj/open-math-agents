import Mathlib

/-!
MathOverflow 120319: How did Nochka find weights in his proof of Cartan's conjecture?

Formalizes the exact combinatorial-analytic core of Nochka's weight lemma (1983):
1. Abel summation / greedy matroid inequality (the core reason Nochka weights work):
   For any antitone non-negative sequence b : Fin k -> R (representing log(1/|f, H_j|)
   sorted in descending order), any non-negative weights w : Fin k -> R, and any
   prefix rank function r : Fin (k + 1) -> R with r(0) = 0, if every prefix satisfies
     sum_{j < m} w_j <= r(m),
   then
     sum_{j < k} w_j * b_j <= sum_{j < k} (r(j + 1) - r(j)) * b_j.
   When r(j) is the matroid rank of the first j hyperplanes, r(j + 1) - r(j) is 1
   exactly on the greedy linearly independent basis and 0 elsewhere, so the RHS
   equals the sum over a basis of size n + 1!
2. Multiplicative (geometric-mean) form: for positive a_j >= 1 ordered descendingly,
     prod_{j < k} a_j^(w_j) <= prod_{j < k} a_j^(r(j + 1) - r(j)).
3. Exact Nochka constant bound: if theta > 0, 0 < w_j <= 1/theta for all j < q,
   and q - 2*N + n - 1 = theta * (sum_j w_j - (n + 1)), then
     theta <= (2*N - n + 1) / (n + 1).
4. Explicit extremal uniform weights: for 1 <= n <= N and q >= 2*N - n + 1,
   setting theta = (2*N - n + 1) / (n + 1) and w_j = (n + 1) / (2*N - n + 1)
   gives 0 < w_j, w_j * theta = 1, and satisfies the exact Nochka upper bound.

Scope note: formalizes the core greedy Abel-summation inequality and Nochka constant
bounds, not the full analytic Second Main Theorem of Nevanlinna theory.
-/

namespace OMA.S_mo_120319

open scoped BigOperators

/-- Nochka's greedy Abel-summation lemma, constant upper bound, and uniform weights. -/
theorem main :
    -- (1) Core additive Nochka inequality via Abel summation on prefix ranks
    (∀ (k : ℕ) (w b : Fin k → ℝ) (r : ℕ → ℝ),
      Antitone b →
      (∀ j : Fin k, 0 ≤ b j) →
      r 0 = 0 →
      (∀ m : ℕ, m ≤ k →
        (∑ j : Fin k, if j.val < m then w j else 0) ≤ r m) →
      (∑ j : Fin k, w j * b j) ≤
        ∑ j : Fin k, (r (j.val + 1) - r j.val) * b j) ∧
    -- (2) Multiplicative (proximity-product) form for a_j >= 1
    (∀ (k : ℕ) (w a : Fin k → ℝ) (r : ℕ → ℝ),
      Antitone a →
      (∀ j : Fin k, 1 ≤ a j) →
      r 0 = 0 →
      (∀ m : ℕ, m ≤ k →
        (∑ j : Fin k, if j.val < m then w j else 0) ≤ r m) →
      (∏ j : Fin k, (a j) ^ (w j)) ≤
        ∏ j : Fin k, (a j) ^ (r (j.val + 1) - r j.val)) ∧
    -- (3) Exact upper bound on the Nochka constant theta from the weight equation
    (∀ (q N n : ℕ) (θ : ℝ) (w : Fin q → ℝ),
      0 < θ →
      (∀ j : Fin q, w j ≤ θ⁻¹) →
      (q : ℝ) - 2 * N + n - 1 = θ * ((∑ j : Fin q, w j) - (n + 1)) →
      θ ≤ (2 * (N : ℝ) - n + 1) / (n + 1)) ∧
    -- (4) Exact uniform weights realizing the extremal constant theta = (2N - n + 1)/(n + 1)
    (∀ (n N : ℕ), n ≤ N →
      let θ : ℝ := (2 * (N : ℝ) - n + 1) / (n + 1)
      let ω : ℝ := (n + 1) / (2 * (N : ℝ) - n + 1)
      0 < θ ∧ 0 < ω ∧ ω * θ = 1 ∧ 1 ≤ θ ∧ (N + 1 : ℝ) * ω ≤ (n + 1 : ℝ)) := by
  sorry

end OMA.S_mo_120319
