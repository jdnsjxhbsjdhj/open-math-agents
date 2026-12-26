import OMAReductions.R_oeis_a260418_R1

/-!
Split H4 at n = 300.
-/

namespace OMA.R_oeis_a260418_R1_H4_R1

open OMA.S_oeis_a260418

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 24 * n + 13 = 3 * x ^ 4 + 9 * y ^ 2 + z ^ 2

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧ 24 * n + 13 = 3 * x ^ 4 + 9 * y ^ 2 + z ^ 2

theorem main : H1 → H2 → OMA.R_oeis_a260418_R1.H4 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a260418_R1_H4_R1
