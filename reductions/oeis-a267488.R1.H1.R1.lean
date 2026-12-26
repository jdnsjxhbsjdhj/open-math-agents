import OMAReductions.R_oeis_a267488_R1

/-!
Split H1 interval 3 < n at n = 303.
-/

namespace OMA.R_oeis_a267488_R1_H1_R1

open OMA.S_oeis_a267488

def H1 : Prop :=
  ∀ n : ℕ, 3 < n → n ≤ 303 → a n = 3 ^ n - 1

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → a n = 3 ^ n - 1

theorem main : H1 → H2 → OMA.R_oeis_a267488_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a267488_R1_H1_R1
