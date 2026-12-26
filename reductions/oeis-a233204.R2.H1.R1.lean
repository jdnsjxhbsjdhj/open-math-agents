import OMAReductions.R_oeis_a233204_R2

/-!
Split H1 interval 3 < n at n = 303.
-/

namespace OMA.R_oeis_a233204_R2_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 303 → Nat.nth Nat.Prime (n - 2) % 5 = 1 →
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧ (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → Nat.nth Nat.Prime (n - 2) % 5 = 1 →
    ∃ k m : ℕ, 0 < k ∧ k < m ∧ k + m = n ∧ (2 ^ k * Nat.nth Nat.Prime (m - 1) + 3).Prime

theorem main : H1 → H2 → OMA.R_oeis_a233204_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a233204_R2_H1_R1
