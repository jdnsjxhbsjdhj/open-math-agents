import Mathlib

namespace OMA.S_mo_199299

-- Algebraic cyclic subgroup in the infinite product only. No analytic completion.
def diagonal (q : ℕ → ℕ) (z : ℤ) : ∀ i, ZMod (q i) :=
  fun i => (z : ZMod (q i))

theorem main :
    ∀ q : ℕ → ℕ, (∀ N : ℕ, ∃ i, N < q i) →
      Function.Injective (diagonal q) ∧
      ∀ (m : ℕ) (a b : ℤ),
        (∃ k : ℤ, diagonal q a = diagonal q (b + m * k)) ↔
          (a : ZMod m) = (b : ZMod m) := by
  sorry

end OMA.S_mo_199299
