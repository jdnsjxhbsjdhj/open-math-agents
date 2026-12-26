import OMAReductions.R_mse_5097283_R1_H2_R1

/-!
Split tail 5001 ≤ n at n = 6001.
-/

namespace OMA.R_mse_5097283_R1_H2_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, 5001 ≤ n → n ≤ 6001 → let b : ℕ := 2 ^ (n + 1)
    let r := 3 ^ (n + 1) % b
    b ≤ 3 * r → 3 * r < 2 * b → 3 ^ (n + 1) ≤ (2 * b - 3 * r) * b

def H2 : Prop :=
  ∀ n : ℕ, 6001 < n → let b : ℕ := 2 ^ (n + 1)
    let r := 3 ^ (n + 1) % b
    b ≤ 3 * r → 3 * r < 2 * b → 3 ^ (n + 1) ≤ (2 * b - 3 * r) * b

theorem main : H1 → H2 → OMA.R_mse_5097283_R1_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 6001
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mse_5097283_R1_H2_R1_H2_R1
