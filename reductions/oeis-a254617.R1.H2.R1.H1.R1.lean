import OMAReductions.R_oeis_a254617_R1_H2_R1

/-!
Split H1 interval 100 < n at n = 400.
-/

namespace OMA.R_oeis_a254617_R1_H2_R1_H1_R1

open OMA.S_oeis_a254617

def H1 : Prop :=
  ∀ n : ℕ, 100 < n → n ≤ 400 → Even n →
    ∃ m : ℕ, 0 < m ∧
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1 ∧
          q.2.1 % 3 ≠ 0 ∧ q.2.2 % 3 ≠ 0 ∧
          q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card = n

def H2 : Prop :=
  ∀ n : ℕ, 400 < n → Even n →
    ∃ m : ℕ, 0 < m ∧
      ((Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6) ×ˢ Finset.range (24 * m + 6)).filter
        (fun q => 3 * q.1 ^ 2 + q.2.1 ^ 2 + q.2.2 ^ 2 = 24 * m + 5 ∧
          q.1 % 2 = 1 ∧ q.2.1 % 2 = 1 ∧ q.2.2 % 2 = 1 ∧
          q.2.1 % 3 ≠ 0 ∧ q.2.2 % 3 ≠ 0 ∧
          q.2.1 % 6 = 1 ∧ (q.2.2 % 6 = 5 ∨ q.2.2 = 1))).card = n

theorem main : H1 → H2 → OMA.R_oeis_a254617_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 400
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a254617_R1_H2_R1_H1_R1
