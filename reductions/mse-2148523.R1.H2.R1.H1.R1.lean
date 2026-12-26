import OMAReductions.R_mse_2148523_R1_H2_R1

/-!
Split H1 at n = 300.
-/

namespace OMA.R_mse_2148523_R1_H2_R1_H1_R1

open scoped BigOperators

def H1 : Prop :=
  ∀ n a : ℕ, n ≤ 300 → 7 ≤ n → n + 2 ≤ a → a * (a + 1) ≠ n.factorial

def H2 : Prop :=
  ∀ n a : ℕ, 300 < n → 7 ≤ n → n + 2 ≤ a → a * (a + 1) ≠ n.factorial

theorem main : H1 → H2 → OMA.R_mse_2148523_R1_H2_R1.H1 := by
  intro h1 h2 n a
  by_cases hle : n ≤ 300
  · exact h1 n a hle
  · exact h2 n a (by omega)

end OMA.R_mse_2148523_R1_H2_R1_H1_R1
