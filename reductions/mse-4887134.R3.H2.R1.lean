import OMAReductions.R_mse_4887134_R3

/-!
Split tail 1 ≤ k at k = 301.
-/

namespace OMA.R_mse_4887134_R3_H2_R1

def H1 : Prop :=
  ∀ k : ℕ, 1 ≤ k → k ≤ 301 → k % 20 ≠ 3 →
    (2 ^ (3 * 2 ^ k) ≡ 1 [MOD 3 * 2 ^ k + 1]) → (3 * 2 ^ k + 1).Prime

def H2 : Prop :=
  ∀ k : ℕ, 301 < k → k % 20 ≠ 3 →
    (2 ^ (3 * 2 ^ k) ≡ 1 [MOD 3 * 2 ^ k + 1]) → (3 * 2 ^ k + 1).Prime

theorem main : H1 → H2 → OMA.R_mse_4887134_R3.H2 := by
  intro h1 h2 k hlo
  by_cases hle : k ≤ 301
  · exact h1 k hlo hle
  · exact h2 k (by omega)

end OMA.R_mse_4887134_R3_H2_R1
