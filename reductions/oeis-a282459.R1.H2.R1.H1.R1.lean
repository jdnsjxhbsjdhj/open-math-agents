import OMAReductions.R_oeis_a282459_R1_H2_R1

/-!
Split H1 interval 34359738386 < n at n = 34359739386.
-/

namespace OMA.R_oeis_a282459_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 34359738386 < n → n ≤ 34359739386 → (2 * n + 1) % 43730115 = 0 → (2 * n + 1) % 7 = 5 →
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
      ¬ Nat.Prime (2 * n + 1 - 2 ^ k)

def H2 : Prop :=
  ∀ n : ℕ, 34359739386 < n → (2 * n + 1) % 43730115 = 0 → (2 * n + 1) % 7 = 5 →
    ∃ k : ℕ, 0 < k ∧ 2 ^ k < 2 * n + 1 ∧ 1 < 2 * n + 1 - 2 ^ k ∧
      ¬ Nat.Prime (2 * n + 1 - 2 ^ k)

theorem main : H1 → H2 → OMA.R_oeis_a282459_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 34359739386
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a282459_R1_H2_R1_H1_R1
