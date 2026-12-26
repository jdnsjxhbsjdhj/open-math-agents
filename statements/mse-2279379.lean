import Mathlib

/-!
# What is the latest verified research on the 3x+1 Problem?

Source: https://math.stackexchange.com/questions/2279379/what-is-the-latest-verified-research-on-the-3x1-problem
Credit: Adm Bin Harbi (0xnoag) - Corvo Security

Collatz (3x+1) conjecture: for every positive integer n, repeated application of
T(n) = n / 2 if n is even and T(n) = 3 * n + 1 if n is odd eventually reaches 1.

The map T is defined below as `collatzStep : ℕ → ℕ`. The theorem `main` states
that for every `n : ℕ` with `1 ≤ n` there exists `k : ℕ` such that iterating
`collatzStep` `k` times starting from `n` yields `1`. The iterate count `k` may
be `0`, which covers the starting value `n = 1` with `k = 0`.

A proof of `main` establishes the conjecture for all positive integers; a
disproof is a starting value `n ≥ 1` that never reaches `1` (for example, a
cycle that does not contain `1`).

The source thread quotes verified cycle exclusions as context: Steiner (1977),
the only 1-cycle is the trivial one; Simons (2004), there is no 2-cycle; and
Simons and de Weger (2003), there is no k-cycle for k ≤ 68. The source asks
what further verified progress has been made; the mathematical proposition
stated here is the full conjecture itself.
-/

namespace OMA.S_mse_2279379

/-- The Collatz map `T : ℕ → ℕ`, with `T n = n / 2` for even `n` and
`T n = 3 * n + 1` for odd `n`. -/
def collatzStep (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

theorem main : ∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, collatzStep^[k] n = 1 := by
  sorry

end OMA.S_mse_2279379
