import OMAReductions.R_oeis_a072868_R1_H1_R1

/-!
Split H2 at k = 300.
-/

namespace OMA.R_oeis_a072868_R1_H1_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ k a s : ℕ, k ≤ 300 → 1 ≤ k → Odd k → 1 ≤ a → Odd s → sigma 1 k - k = 2 ^ a * s ^ 2 →
    sigma 1 (2 ^ a * s ^ 2) ≠ k

def H2 : Prop :=
  ∀ k a s : ℕ, 300 < k → 1 ≤ k → Odd k → 1 ≤ a → Odd s → sigma 1 k - k = 2 ^ a * s ^ 2 →
    sigma 1 (2 ^ a * s ^ 2) ≠ k

theorem main : H1 → H2 → OMA.R_oeis_a072868_R1_H1_R1.H2 := by
  intro h1 h2 k a s
  by_cases h : k ≤ 300
  · exact h1 k a s h
  · exact h2 k a s (Nat.lt_of_not_ge h)

end OMA.R_oeis_a072868_R1_H1_R1_H2_R1
