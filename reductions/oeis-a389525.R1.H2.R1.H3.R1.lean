import OMAReductions.R_oeis_a389525_R1_H2_R1

/-!
Split H3 interval 7700000 < n at n = 7701000.
-/

namespace OMA.R_oeis_a389525_R1_H2_R1_H3_R1

open OMA.S_oeis_a389525

def H1 : Prop :=
  ∀ n : ℕ, 7700000 < n → n ≤ 7701000 → n % 4 = 2 →
    ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

def H2 : Prop :=
  ∀ n : ℕ, 7701000 < n → n % 4 = 2 →
    ∃ i j k m : ℕ, 1 ≤ m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = prime (i ^ 2) + prime (j ^ 2) + prime (k ^ 2) + 2 * prime (m ^ 2)

theorem main : H1 → H2 → OMA.R_oeis_a389525_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 7701000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a389525_R1_H2_R1_H3_R1
