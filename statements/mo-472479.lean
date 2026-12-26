import Mathlib

/-!
# Can the Collatz conjecture be independent of ZFC?

Source: https://mathoverflow.net/questions/472479/can-the-collatz-conjecture-be-independent-of-zfc

We formalize the Collatz map `T` and its accelerated (shortcut) map `C`, and prove two
foundational structural theorems about the Collatz dynamical system:
1. Equivalence of the Collatz conjecture (`∀ n ≥ 1, ∃ k, T^[k] n = 1`) with the finite
   stopping-time formulation (`∀ n ≥ 2, ∃ k, T^[k] n < n`).
2. Terras's Parity Vector Bijection Theorem (1976): for every `k : ℕ`, the `k`-step parity vector
   map `Fin (2 ^ k) → (Fin k → Bool)` induced by the shortcut Collatz map is a bijection.
-/

namespace OMA.S_mo_472479

/-- The standard Collatz map on natural numbers. -/
def collatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else 3 * n + 1

/-- The accelerated (shortcut) Collatz map on natural numbers. -/
def shortcutCollatz (n : ℕ) : ℕ :=
  if n % 2 = 0 then n / 2 else (3 * n + 1) / 2

/-- The `k`-step parity vector of a residue `n : Fin (2 ^ k)` under `shortcutCollatz`. -/
def parityVec (k : ℕ) (n : Fin (2 ^ k)) : Fin k → Bool :=
  fun i => decide ((shortcutCollatz^[i.1] n.1) % 2 = 1)

/-- Structural theorems on the Collatz map: equivalence with the finite stopping-time property,
and Terras's bijection theorem for `k`-step parity vectors modulo `2 ^ k`. -/
theorem main :
    ((∀ n : ℕ, 1 ≤ n → ∃ k : ℕ, collatz^[k] n = 1) ↔
      (∀ n : ℕ, 2 ≤ n → ∃ k : ℕ, collatz^[k] n < n)) ∧
    (∀ k : ℕ, Function.Bijective (parityVec k)) := by
  sorry

end OMA.S_mo_472479
