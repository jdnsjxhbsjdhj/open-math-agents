import OMAReductions.R_oeis_a285796_R1_H2_R1

/-!
Split H1 interval 2024 < n at n = 3024.
-/

namespace OMA.R_oeis_a285796_R1_H2_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ n : ℕ, 2024 < n → n ≤ 3024 → n % 2 = 0 → moebius (n - 1) ≠ 1 → moebius (n / 2) ≠ 1 →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ moebius a = 1 ∧ moebius b = 1

def H2 : Prop :=
  ∀ n : ℕ, 3024 < n → n % 2 = 0 → moebius (n - 1) ≠ 1 → moebius (n / 2) ≠ 1 →
    ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a + b = n ∧ moebius a = 1 ∧ moebius b = 1

theorem main : H1 → H2 → OMA.R_oeis_a285796_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 3024
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a285796_R1_H2_R1_H1_R1
