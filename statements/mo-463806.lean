import Mathlib

/-!
Source: https://mathoverflow.net/questions/463806
Credit: @Kay0k1

Multi-scale exponent-2 upper bounds for critical planar percolation arm events
(boundary 3-arm A_3^+(m,n) and bulk 5-arm A_5(m,n)).

Proved scope:
- (1) Exact dyadic multi-scale decay: if a nonnegative annulus-event function
  f : Nat -> Nat -> R obeys submultiplicativity f(m, n) <= f(m, k) * f(k, n)
  for m <= k <= n (BK/disjoint-annuli bound) and single-octave decay
  f(k, 2*k) <= 1/4 for all k >= 1, then f(m, 2^t * m) <= (m / (2^t * m))^2
  for all m >= 1 and t : Nat.
- (2) Arbitrary-scale extension via monotonicity: if in addition
  f(m, n2) <= f(m, n1) for m <= n1 <= n2, then for all 1 <= m <= n,
  f(m, n) <= 4 * (m / n)^2.
- (3) Box-counting / bounded-multiplicity upper bound: on a finite probability
  space (Omega, q) with q >= 0, if a finite family of K >= 1 events E_i each
  has probability >= p and pointwise sum of indicators <= M, then p <= M / K
  (giving the O((m/n)^2) estimate when K = (n/m)^2 disjoint sub-boxes exist).

Caveat: Deriving the single-octave bound P(A_3^+(k, 2k)) <= 1/4 or
P(A_5(k, 2k)) <= 1/4 on the triangular lattice uses RSW/Reimer/color-switching
geometry not formalized in Mathlib; this statement proves the exact multi-scale
deduction from the dyadic, monotonicity, and box-counting principles.
-/

namespace OMA.S_mo_463806

theorem main :
  -- (1) Dyadic submultiplicativity yields exact (m / (2^t * m))^2 decay
  (∀ (f : ℕ → ℕ → ℝ),
    (∀ m n, 0 ≤ f m n) →
    (∀ m, 1 ≤ m → f m m ≤ 1) →
    (∀ m k n, 1 ≤ m → m ≤ k → k ≤ n → f m n ≤ f m k * f k n) →
    (∀ k, 1 ≤ k → f k (2 * k) ≤ (1 : ℝ) / 4) →
    ∀ m t : ℕ, 1 ≤ m → f m (2 ^ t * m) ≤ ((m : ℝ) / ((2 ^ t * m : ℕ) : ℝ)) ^ 2) ∧
  -- (2) Monotonicity extends dyadic decay to all 1 <= m <= n with factor 4
  (∀ (f : ℕ → ℕ → ℝ),
    (∀ m n, 0 ≤ f m n) →
    (∀ m, 1 ≤ m → f m m ≤ 1) →
    (∀ m k n, 1 ≤ m → m ≤ k → k ≤ n → f m n ≤ f m k * f k n) →
    (∀ m n₁ n₂, 1 ≤ m → m ≤ n₁ → n₁ ≤ n₂ → f m n₂ ≤ f m n₁) →
    (∀ k, 1 ≤ k → f k (2 * k) ≤ (1 : ℝ) / 4) →
    ∀ m n : ℕ, 1 ≤ m → m ≤ n → f m n ≤ 4 * ((m : ℝ) / (n : ℝ)) ^ 2) ∧
  -- (3) Box-counting / bounded-multiplicity estimate on finite probability spaces
  (∀ (Ω ι : Type) [Fintype Ω] [Fintype ι] (q : Ω → ℝ) (ind : ι → Ω → ℝ) (p M : ℝ),
    (∀ ω, 0 ≤ q ω) →
    (∑ ω : Ω, q ω) = 1 →
    (∀ i : ι, p ≤ ∑ ω : Ω, q ω * ind i ω) →
    (∀ ω : Ω, ∑ i : ι, ind i ω ≤ M) →
    (Fintype.card ι : ℝ) * p ≤ M) := by
  sorry

end OMA.S_mo_463806
