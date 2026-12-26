import OMAReductions.R_oeis_a254595_R1_H2_R2

/-!
Split H3 interval 100 < n at n = 400.
-/

namespace OMA.R_oeis_a254595_R1_H2_R2_H3_R1

open OMA.S_oeis_a254595

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → ∃ m : ℕ, 0 < m ∧ m % 13 = 10 ∧ m % 169 ≠ 49 ∧
      {t : ℕ × ℕ × ℕ |
        t.1 % 2 = 1 ∧ t.2.1 % 6 = 1 ∧ t.2.2 % 6 = 5 ∧
        6 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 24 * m + 8}.ncard = n

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → ∃ m : ℕ, 0 < m ∧ m % 13 = 10 ∧ m % 169 ≠ 49 ∧
      {t : ℕ × ℕ × ℕ |
        t.1 % 2 = 1 ∧ t.2.1 % 6 = 1 ∧ t.2.2 % 6 = 5 ∧
        6 * t.1 ^ 2 + t.2.1 ^ 2 + t.2.2 ^ 2 = 24 * m + 8}.ncard = n

theorem main : H1 → H2 → OMA.R_oeis_a254595_R1_H2_R2.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a254595_R1_H2_R2_H3_R1
