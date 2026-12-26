import OMAStatements.S_oeis_a393289
import Mathlib

-- Reduction oeis-a393289.R2 of oeis-a393289
-- Credit: @doncan-orozco

/-! The genus of the path complement, split by the order modulo 12 and 36. Each hypothesis is the exact formula for
its orders. H2 and H3 are the orders for which cyclic patterns with extra vertices, handles and edge flips are known
to give rotation systems with enough faces; H1 is everything else, with the exceptional order 10. -/

namespace OMA.R_oeis_a393289_R2

/-- The order 10, and the orders congruent to 0, 4, 5, 8, 9 modulo 12 or to 13, 25 modulo 36. -/
def H1 : Prop := OMA.S_oeis_a393289.genus 10 = 3 ∧ ∀ n : ℕ, 8 ≤ n →
  (n % 12 = 0 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 36 = 13 ∨ n % 36 = 25) →
  (OMA.S_oeis_a393289.genus n : ℤ) = ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

/-- The orders congruent to 2, 7, 10, 11 modulo 12, except 10. -/
def H2 : Prop := ∀ n : ℕ, 8 ≤ n → n ≠ 10 →
  (n % 12 = 2 ∨ n % 12 = 7 ∨ n % 12 = 10 ∨ n % 12 = 11) →
  (OMA.S_oeis_a393289.genus n : ℤ) = ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

/-- The orders congruent to 3, 6 modulo 12 or to 1 modulo 36. -/
def H3 : Prop := ∀ n : ℕ, 8 ≤ n → (n % 12 = 3 ∨ n % 12 = 6 ∨ n % 36 = 1) →
  (OMA.S_oeis_a393289.genus n : ℤ) = ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

theorem main : H1 → H2 → H3 → type_of% @OMA.S_oeis_a393289.main := by
  intro a b c n hn
  by_cases h10 : n = 10
  · subst h10
    rw [if_pos rfl, a.1]
    rfl
  · rw [if_neg h10]
    rcases (show (n % 12 = 0 ∨ n % 12 = 4 ∨ n % 12 = 5 ∨ n % 12 = 8 ∨ n % 12 = 9 ∨ n % 36 = 13 ∨ n % 36 = 25) ∨
      (n % 12 = 2 ∨ n % 12 = 7 ∨ n % 12 = 10 ∨ n % 12 = 11) ∨ (n % 12 = 3 ∨ n % 12 = 6 ∨ n % 36 = 1) by omega) with h | h | h
    · exact a.2 n hn h
    · exact b n hn h10 h
    · exact c n hn h

end OMA.R_oeis_a393289_R2
