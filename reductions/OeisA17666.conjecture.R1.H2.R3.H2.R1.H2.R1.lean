import OMAReductions.R_OeisA17666_conjecture_R1_H2_R3_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n k : ℕ, n ≤ 300 → 1 < n → Odd n → 3 ≤ k → Even k → 16 ≤ n.primeFactors.card →
    k % 4 = 0 → sigma 1 n ≠ k * n

def H2 : Prop :=
  ∀ n k : ℕ, 300 < n → 1 < n → Odd n → 3 ≤ k → Even k → 16 ≤ n.primeFactors.card →
    k % 4 = 0 → sigma 1 n ≠ k * n

theorem main : H1 → H2 → OMA.R_OeisA17666_conjecture_R1_H2_R3_H2_R1.H2 := by
  intro h1 h2 n k
  by_cases hle : n ≤ 300
  · exact h1 n k hle
  · exact h2 n k (by omega)

end OMA.R_OeisA17666_conjecture_R1_H2_R3_H2_R1_H2_R1
