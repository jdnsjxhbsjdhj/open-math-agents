import OMAReductions.R_SnakeInBox_snake_small_dimensions_R2

/-!
Split H2 at k = 300.
-/

namespace OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1

open SnakeInBox List

def H1 : Prop :=
  ∀ k : ℕ, k ≤ 300 → k < 9 →
    LongestSnakeInTheBox k ≤ ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0

def H2 : Prop :=
  ∀ k : ℕ, 300 < k → k < 9 →
    LongestSnakeInTheBox k ≤ ([0, 1, 2, 4, 7, 13, 26, 50, 98] : List ℕ).getD k 0

theorem main : H1 → H2 → OMA.R_SnakeInBox_snake_small_dimensions_R2.H2 := by
  intro h1 h2 k
  by_cases hle : k ≤ 300
  · exact h1 k hle
  · exact h2 k (by omega)

end OMA.R_SnakeInBox_snake_small_dimensions_R2_H2_R1
