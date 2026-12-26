import OMAReductions.R_oeis_a393289_R2_H3_R1
import Mathlib

-- Reduction oeis-a393289.R2.H3.R1.H1.R1 of step oeis-a393289.R2.H3.R1.H1
-- Credit: @doncan-orozco

/-! The orders n % 12 = 6 are split by n modulo 24: each half has its own cyclic pattern, too long for one file. -/

namespace OMA.R_oeis_a393289_R2_H3_R1_H1_R1

/-- The orders n % 24 = 6. -/
def H1 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n % 24 = 6 →
    (OMA.S_oeis_a393289.genus n : ℤ) = ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

/-- The orders n % 24 = 18. -/
def H2 : Prop :=
  ∀ n : ℕ, 8 ≤ n → n % 24 = 18 →
    (OMA.S_oeis_a393289.genus n : ℤ) = ⌈(((n : ℚ) ^ 2 - 9 * n + 14) / 12)⌉

theorem main : H1 → H2 → OMA.R_oeis_a393289_R2_H3_R1.H1 := by
  intro a b n hn h
  rcases (show n % 24 = 6 ∨ n % 24 = 18 by omega) with e | e
  · exact a n hn e
  · exact b n hn e

end OMA.R_oeis_a393289_R2_H3_R1_H1_R1
