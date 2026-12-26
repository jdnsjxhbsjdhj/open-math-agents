import OMAReductions.R_mo_501356_R1_H2_R1_H2_R1

/-!
Split H1 interval 1000000 < n at n = 1001000.
-/

namespace OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1

open OMA.S_mo_501356

def H1 : Prop :=
  ∀ n : ℕ, 1000000 < n → n ≤ 1001000 → ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
        + 2 * squareIndexPrime m

def H2 : Prop :=
  ∀ n : ℕ, 1001000 < n → ∃ i j k m : ℕ, 0 < m ∧ m ≤ k ∧ k ≤ j ∧ j ≤ i ∧
      2 * n + 1 = squareIndexPrime i + squareIndexPrime j + squareIndexPrime k
        + 2 * squareIndexPrime m

theorem main : H1 → H2 → OMA.R_mo_501356_R1_H2_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1001000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_501356_R1_H2_R1_H2_R1_H1_R1
