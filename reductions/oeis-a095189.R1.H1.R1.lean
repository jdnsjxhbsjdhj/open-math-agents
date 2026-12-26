import OMAReductions.R_oeis_a095189_R1

/-!
Split H1 interval 10 ≤ n at n = 310.
-/

namespace OMA.R_oeis_a095189_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 10 ≤ n → n ≤ 310 → Even n →
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n

def H2 : Prop :=
  ∀ n : ℕ, 310 < n → Even n →
    ∃ k p : ℕ, 1 ≤ k ∧ p.Prime ∧
      (10 ^ k + p) ^ n ≤ n * (10 ^ k) ^ n ∧
      n * (10 ^ k) ^ n < (10 ^ k + p + 1) ^ n

theorem main : H1 → H2 → OMA.R_oeis_a095189_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 310
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a095189_R1_H1_R1
