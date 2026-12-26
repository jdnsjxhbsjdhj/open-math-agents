import OMAReductions.R_oeis_a330005_R1

/-!
Split H3 interval 1 < n at n = 301.
-/

namespace OMA.R_oeis_a330005_R1_H3_R1

open OMA.S_oeis_a330005

def H1 : Prop :=
  ∀ n : ℕ, 1 < n → n ≤ 301 → ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ a n ≤ a j + 1

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → ∃ j : ℕ, 1 ≤ j ∧ j < n ∧ a n ≤ a j + 1

theorem main : H1 → H2 → OMA.R_oeis_a330005_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a330005_R1_H3_R1
