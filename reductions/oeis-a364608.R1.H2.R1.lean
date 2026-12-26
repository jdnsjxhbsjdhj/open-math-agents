import OMAReductions.R_oeis_a364608_R1

/-!
Split tail 1000 ≤ n at n = 1300.
-/

namespace OMA.R_oeis_a364608_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 1000 ≤ n → n ≤ 1300 → (¬ ∃ m : ℕ, 2 * n + 1 = 2 ^ m - 1) → ∃ k : ℕ, 1 ≤ k ∧ (Nat.digits 2 ((2 * n + 1) ^ k)).count 0 = (Nat.digits 2 ((2 * n + 1) ^ k)).count 1

def H2 : Prop :=
  ∀ n : ℕ, 1300 < n → (¬ ∃ m : ℕ, 2 * n + 1 = 2 ^ m - 1) → ∃ k : ℕ, 1 ≤ k ∧ (Nat.digits 2 ((2 * n + 1) ^ k)).count 0 = (Nat.digits 2 ((2 * n + 1) ^ k)).count 1

theorem main : H1 → H2 → OMA.R_oeis_a364608_R1.H2 := by
  intro h1 h2 n hn hnot
  by_cases hle : n ≤ 1300
  · exact h1 n hn hle hnot
  · exact h2 n (by omega) hnot

end OMA.R_oeis_a364608_R1_H2_R1
