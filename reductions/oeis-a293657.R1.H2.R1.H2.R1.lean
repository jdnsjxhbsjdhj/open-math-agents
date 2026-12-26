import OMAReductions.R_oeis_a293657_R1_H2_R1

namespace OMA.R_oeis_a293657_R1_H2_R1_H2_R1

open OMA.S_oeis_a293657

/-- Exhaustive discharge of all base-4 circular-prime candidates below `4^6 = 4096` (`n ≤ 1013` holds for every `n < 4096`). -/
def H1 : Prop :=
  ∀ n : ℕ, n < 4096 → IsCircularPrime n → ¬ HasEqualDigits n →
    ¬ (0 ∈ Nat.digits 4 n ∨ 2 ∈ Nat.digits 4 n ∨ (Nat.digits 4 n).count 1 % 3 = 0) → n ≤ 1013

/-- Remaining base-4 circular-prime candidates `4096 ≤ n` (at least `7` base-4 digits). -/
def H2 : Prop :=
  ∀ n : ℕ, 4096 ≤ n → IsCircularPrime n → ¬ HasEqualDigits n →
    ¬ (0 ∈ Nat.digits 4 n ∨ 2 ∈ Nat.digits 4 n ∨ (Nat.digits 4 n).count 1 % 3 = 0) → n ≤ 1013

theorem main : H1 → H2 → OMA.R_oeis_a293657_R1_H2_R1.H2 := by
  intro h1 h2 n hcirc hneq hrem
  by_cases hlt : n < 4096
  · exact h1 n hlt hcirc hneq hrem
  · exact h2 n (by omega) hcirc hneq hrem

end OMA.R_oeis_a293657_R1_H2_R1_H2_R1
