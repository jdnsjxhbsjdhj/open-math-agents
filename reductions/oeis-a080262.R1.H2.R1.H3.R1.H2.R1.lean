import OMAReductions.R_oeis_a080262_R1_H2_R1_H3_R1

/-!
Split H2 at a = 300.
-/

namespace OMA.R_oeis_a080262_R1_H2_R1_H3_R1_H2_R1

open OMA.S_oeis_a080262

def H1 : Prop :=
  ∀ a b p : ℕ, a ≤ 300 → Odd a → Odd b → Nat.Coprime a b → p.Prime → 3 ≤ p →
    27 ≤ a ^ p → a ^ p + 2 ≠ b ^ 2

def H2 : Prop :=
  ∀ a b p : ℕ, 300 < a → Odd a → Odd b → Nat.Coprime a b → p.Prime → 3 ≤ p →
    27 ≤ a ^ p → a ^ p + 2 ≠ b ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a080262_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 a b p
  by_cases h : a ≤ 300
  · exact h1 a b p h
  · exact h2 a b p (Nat.lt_of_not_ge h)

end OMA.R_oeis_a080262_R1_H2_R1_H3_R1_H2_R1
