import OMAReductions.R_oeis_a072868_R1_H1_R1

/-!
Split H1 at k = 300.
-/

namespace OMA.R_oeis_a072868_R1_H1_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ k s : ℕ, k ≤ 300 → 1 ≤ k → Odd k → Odd s → sigma 1 k - k = s ^ 2 → sigma 1 (s ^ 2) ≠ k

def H2 : Prop :=
  ∀ k s : ℕ, 300 < k → 1 ≤ k → Odd k → Odd s → sigma 1 k - k = s ^ 2 → sigma 1 (s ^ 2) ≠ k

theorem main : H1 → H2 → OMA.R_oeis_a072868_R1_H1_R1.H1 := by
  intro h1 h2 k s
  by_cases hle : k ≤ 300
  · exact h1 k s hle
  · exact h2 k s (by omega)

end OMA.R_oeis_a072868_R1_H1_R1_H1_R1
