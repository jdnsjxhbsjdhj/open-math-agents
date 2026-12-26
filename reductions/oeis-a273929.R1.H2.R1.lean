import OMAReductions.R_oeis_a273929_R1

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a273929_R1_H2_R1

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → Squarefree n → n % 8 = 6 → ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Squarefree n → n % 8 = 6 → ∃ x y : ℚ, y ≠ 0 ∧ y ^ 2 = x ^ 3 - (n : ℚ) ^ 2 * x

theorem main : H1 → H2 → OMA.R_oeis_a273929_R1.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a273929_R1_H2_R1
