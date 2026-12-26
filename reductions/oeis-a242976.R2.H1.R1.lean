import OMAReductions.R_oeis_a242976_R2

/-!
Split H1 interval 2 < n at n = 302.
-/

namespace OMA.R_oeis_a242976_R2_H1_R1

open OMA.S_oeis_a242976

def H1 : Prop :=
  ∀ n : ℕ, 2 < n → n ≤ 302 → Even n → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 302 < n → Even n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a242976_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 302
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a242976_R2_H1_R1
