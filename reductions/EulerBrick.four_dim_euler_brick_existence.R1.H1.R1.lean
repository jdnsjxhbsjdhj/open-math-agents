import OMAReductions.R_EulerBrick_four_dim_euler_brick_existence_R1

/-!
Split H1 (n > 3) at n = 303.
-/

namespace OMA.R_EulerBrick_four_dim_euler_brick_existence_R1_H1_R1

open EulerBrick

def H1 : Prop :=
  ∀ n : ℕ, n > 3 → n ≤ 303 → ∃ sides : Fin n → ℕ+, IsEulerHyperBrick n sides

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → ∃ sides : Fin n → ℕ+, IsEulerHyperBrick n sides

theorem main : H1 → H2 → OMA.R_EulerBrick_four_dim_euler_brick_existence_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_EulerBrick_four_dim_euler_brick_existence_R1_H1_R1
