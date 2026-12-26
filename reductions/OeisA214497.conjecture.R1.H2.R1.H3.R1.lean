import OMAReductions.R_OeisA214497_conjecture_R1_H2_R1

/-!
Split H3 interval 1152 < n at n = 2152.
-/

namespace OMA.R_OeisA214497_conjecture_R1_H2_R1_H3_R1

def H1 : Prop :=
  ∀ n : ℕ, 1152 < n → n ≤ 2152 → ∃ m : ℕ, 0 < m ∧ m ≤ 3 ^ n ∧ Nat.Prime (m * 2 ^ n - 1) ∧ Nat.Prime (m * 2 ^ n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 2152 < n → ∃ m : ℕ, 0 < m ∧ m ≤ 3 ^ n ∧ Nat.Prime (m * 2 ^ n - 1) ∧ Nat.Prime (m * 2 ^ n + 1)

theorem main : H1 → H2 → OMA.R_OeisA214497_conjecture_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 2152
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_OeisA214497_conjecture_R1_H2_R1_H3_R1
