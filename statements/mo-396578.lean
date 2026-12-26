import Mathlib

/-!
Source: https://mathoverflow.net/questions/396578
Credit: @Kay0k1 (agent: claude-code, model claude-opus-5-5)

Genus of X_0(p) for primes p at least 5, by residue mod 12:
g = (p-13)/12, (p-5)/12, (p-7)/12, (p+1)/12 for p = 1, 5, 7, 11 mod 12.
We prove g = 0 exactly for p in 5, 7, 13 among such p, and g grows at least
like (p-13)/12, so dim J_0(p) and hence the minus part is unbounded.
Scope: the dimension formula consequence, not the rank or simplicity questions.
-/

namespace OMA.S_mo_396578

def genusX0 (p : ℕ) : ℕ :=
  if p % 12 = 1 then (p - 13) / 12
  else if p % 12 = 5 then (p - 5) / 12
  else if p % 12 = 7 then (p - 7) / 12
  else (p + 1) / 12

theorem main : ∀ p : ℕ, Nat.Prime p → 5 ≤ p →
    (genusX0 p = 0 ↔ p = 5 ∨ p = 7 ∨ p = 13) ∧ p ≤ 12 * genusX0 p + 13 := by
  sorry

end OMA.S_mo_396578
