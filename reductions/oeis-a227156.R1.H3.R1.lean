import OMAReductions.R_oeis_a227156_R1

/-!
Split H3 interval 4 < n at n = 304.
-/

namespace OMA.R_oeis_a227156_R1_H3_R1

open OMA.S_oeis_a227156

def H1 : Prop :=
  ∀ n : ℕ, 4 < n → n ≤ 304 → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ ∃ k : ℕ, x * y = s k

def H2 : Prop :=
  ∀ n : ℕ, 304 < n → ∃ x y : ℕ, 0 < x ∧ 0 < y ∧ x + y = n ∧ ∃ k : ℕ, x * y = s k

theorem main : H1 → H2 → OMA.R_oeis_a227156_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 304
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a227156_R1_H3_R1
