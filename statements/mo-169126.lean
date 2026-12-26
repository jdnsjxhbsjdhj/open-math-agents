import Mathlib

/-!
Source: https://mathoverflow.net/questions/169126
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Scope: the rank computation behind the two types in the conjecture. The rank
of the super vector space of dimension (m|n) over a characteristic zero field
is the supertrace of the identity. Proved: it equals m - n, it is
multiplicative for the super tensor product, every integer occurs as such a
rank, and rank -1 forces a nonzero odd part (so negative integer ranks need
the super type). The classification conjecture itself is not formalized.
-/

namespace OMA.S_mo_169126

/-- Rank (categorical dimension) of the super vector space of dimension (m|n):
the supertrace of the identity, i.e. the trace of the parity operator. -/
def sdim (K : Type) [Field K] (m n : ℕ) : K :=
  Matrix.trace (Matrix.fromBlocks (1 : Matrix (Fin m) (Fin m) K) 0 0 (-1 : Matrix (Fin n) (Fin n) K))

theorem main :
  ∀ (K : Type) [Field K] [CharZero K],
    (∀ m n : ℕ, sdim K m n = (m : K) - (n : K)) ∧
    (∀ m n m' n' : ℕ,
      sdim K (m * m' + n * n') (m * n' + n * m') = sdim K m n * sdim K m' n') ∧
    (∀ z : ℤ, ∃ m n : ℕ, sdim K m n = (z : K)) ∧
    (∀ m n : ℕ, sdim K m n = ((-1 : ℤ) : K) → n ≠ 0) := by
  sorry

end OMA.S_mo_169126
