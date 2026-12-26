import OMAReductions.R_oeis_a291123_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_oeis_a291123_R1_H4_R1

open OMA.S_oeis_a291123

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ x y z : ℕ, (2 * x + 1).Prime ∧ 2 * x ^ 2 + y ^ 2 + z ^ 2 = 4 * n + 3

theorem main : H1 → H2 → OMA.R_oeis_a291123_R1.H4 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a291123_R1_H4_R1
