import OMAReductions.R_oeis_a290472_R1

/-!
Split H3 at n = 300.
-/

namespace OMA.R_oeis_a290472_R1_H3_R1

open OMA.S_oeis_a290472

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → ∃ x y z : ℕ, 0 < y ∧ 2 * x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 = 6 * n + 5

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → ∃ x y z : ℕ, 0 < y ∧ 2 * x ^ 2 + 3 * y ^ 2 + 5 * z ^ 2 = 6 * n + 5

theorem main : H1 → H2 → OMA.R_oeis_a290472_R1.H3 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a290472_R1_H3_R1
