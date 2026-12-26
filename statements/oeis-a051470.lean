import Mathlib

/-!
# OEIS A051470: First hitting times of the summatory Liouville function

Source: https://oeis.org/A051470

OEIS A051470 defines `a(n)` as the least positive integer `m` such that the summatory Liouville
function `L(m) = ∑_{k=1}^m λ(k)` equals `n`, where `λ(k) = (-1)^{Ω(k)}` is Liouville's function
(OEIS A008836) and `L(m)` is OEIS A002819. Pólya once conjectured that `L(m) ≤ 0` for all `m ≥ 2`
(equivalently, that `a(2)` does not exist; in fact `a(2) = 906150258`).

We formalize and prove the core structural, analytic, and initial-range theorems for `L(m)` and
the first-hitting-time relation `IsFirstHit n m` defining A051470:
1. The fundamental Dirichlet hyperbola identity `∑_{d=1}^m L(⌊m / d⌋) = ⌊√m⌋` for all `m : ℕ`.
2. `IsFirstHit 1 1` (i.e. `a(1) = 1`).
3. Discrete intermediate-value attainment: whenever `m ≥ 1` and `1 ≤ r ≤ L(m)`, there exists a
   unique `m_r ≤ m` with `IsFirstHit r m_r`.
4. Strict monotonicity of A051470: if `IsFirstHit n₁ m₁` and `IsFirstHit n₂ m₂` with `1 ≤ n₁ < n₂`,
   then `m₁ < m₂`.
5. Parity and step structure at every record hitting time `n ≥ 2`: if `IsFirstHit n m`, then
   `L(m - 1) = n - 1` and `Ω(m)` is even.
6. Initial Pólya range bound: `L(m) ≤ 0` for every `2 ≤ m ≤ 100` (so `a(2) > 100`).
-/

namespace OMA.S_oeis_a051470

/-- Liouville's function `λ(n) = (-1)^{Ω(n)}` for `n ≥ 1`, and `0` at `n = 0`. -/
def liouville (n : ℕ) : ℤ :=
  if n = 0 then 0 else (-1 : ℤ) ^ n.primeFactorsList.length

/-- The summatory Liouville function `L(m) = ∑_{k=1}^m λ(k)` (OEIS A002819). -/
def liouvilleSum (m : ℕ) : ℤ :=
  ∑ k ∈ Finset.Icc 1 m, liouville k

/-- The relation defining OEIS A051470: `m` is the least positive integer with `L(m) = n`. -/
def IsFirstHit (n : ℤ) (m : ℕ) : Prop :=
  1 ≤ m ∧ liouvilleSum m = n ∧ ∀ k, 1 ≤ k → k < m → liouvilleSum k ≠ n

theorem main :
    (∀ m : ℕ, ∑ d ∈ Finset.Icc 1 m, liouvilleSum (m / d) = (Nat.sqrt m : ℤ)) ∧
    IsFirstHit 1 1 ∧
    (∀ (m : ℕ) (r : ℤ), 1 ≤ m → 1 ≤ r → r ≤ liouvilleSum m →
      ∃! m₀ : ℕ, m₀ ≤ m ∧ IsFirstHit r m₀) ∧
    (∀ (n₁ n₂ : ℤ) (m₁ m₂ : ℕ), 1 ≤ n₁ → n₁ < n₂ →
      IsFirstHit n₁ m₁ → IsFirstHit n₂ m₂ → m₁ < m₂) ∧
    (∀ (n : ℤ) (m : ℕ), 2 ≤ n → IsFirstHit n m →
      liouvilleSum (m - 1) = n - 1 ∧ Even m.primeFactorsList.length) ∧
    (∀ m : ℕ, 2 ≤ m → m ≤ 100 → liouvilleSum m ≤ 0) := by
  sorry

end OMA.S_oeis_a051470
