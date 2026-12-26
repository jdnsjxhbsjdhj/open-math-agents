import OMAReductions.R_mse_4520132_R1

/-!
Split tail 100 < k at k = 400.
-/

namespace OMA.R_mse_4520132_R1_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 100 < k → k ≤ 400 → ∃ m n : ℕ, k ^ (2 ^ m) ≤ Nat.factorial^[n] 4 ∧ Nat.factorial^[n] 4 < (k + 1) ^ (2 ^ m)

def H2 : Prop :=
  ∀ k : ℕ, 400 < k → ∃ m n : ℕ, k ^ (2 ^ m) ≤ Nat.factorial^[n] 4 ∧ Nat.factorial^[n] 4 < (k + 1) ^ (2 ^ m)

theorem main : H1 → H2 → OMA.R_mse_4520132_R1.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 400
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_mse_4520132_R1_H2_R1
