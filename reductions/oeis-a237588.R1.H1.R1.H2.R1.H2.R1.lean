import OMAReductions.R_oeis_a237588_R1_H1_R1_H2_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a237588_R1_H1_R1_H2_R1_H2_R1

open ArithmeticFunction OMA.S_oeis_a237588

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Odd n → 1 < n → IsSquare n → ¬ 3 ∣ n → 99 * 99 < n → a n ≠ 0

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Odd n → 1 < n → IsSquare n → ¬ 3 ∣ n → 99 * 99 < n → a n ≠ 0

theorem main : H1 → H2 → OMA.R_oeis_a237588_R1_H1_R1_H2_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a237588_R1_H1_R1_H2_R1_H2_R1
