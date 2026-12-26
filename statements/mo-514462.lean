import Mathlib

namespace OMA.S_mo_514462

/- Cyclic Morse movie with index one and two events changing Euler characteristic by two. Every closed movie has equal counts, and its half length bounds every genus excursion. No existence or minimization over knot fibrations. -/
def walk (x : ℤ) : List Bool → ℤ
  | [] => x
  | b :: bs => walk (if b then x - 2 else x + 2) bs

theorem main :
    ∀ (x : ℤ) (u v : List Bool), walk x (u ++ v) = x →
      ∃ k : ℕ, (u ++ v).count true = k ∧ (u ++ v).count false = k ∧
        (u ++ v).length = 2 * k ∧ |walk x u - x| ≤ 2 * (k : ℤ) := by
  sorry

end OMA.S_mo_514462
