import OMAReductions.R_oeis_a038711_R1

namespace OMA.R_oeis_a038711_R1_H2_R1

open OMA.S_oeis_a038711

/-- Unconditional verification of Fortune's upper bound `m < p_{n+1}^2` for `1 ≤ n ≤ 7`. -/
def H1 : Prop :=
  ∀ n m : ℕ, 1 ≤ n → n ≤ 7 → IsLeastPrimeOffset n m → m < (Nat.nth Nat.Prime n) ^ 2

/-- Tail of Fortune's conjecture for `n ≥ 8`. -/
def H2 : Prop :=
  ∀ n m : ℕ, 8 ≤ n → IsLeastPrimeOffset n m → m < (Nat.nth Nat.Prime n) ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a038711_R1.H2 := by
  intro h1 h2 n m hn hm
  by_cases h7 : n ≤ 7
  · exact h1 n m hn h7 hm
  · exact h2 n m (by omega) hm

end OMA.R_oeis_a038711_R1_H2_R1
