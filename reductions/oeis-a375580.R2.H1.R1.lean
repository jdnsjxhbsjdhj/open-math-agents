import OMAReductions.R_oeis_a375580_R2

/-!
Split H1 interval 176 < n at n = 476.
-/

namespace OMA.R_oeis_a375580_R2_H1_R1

open OMA.S_oeis_a375580

def H1 : Prop :=
  ∀ n : ℕ, 176 < n → n ≤ 476 → Even n → 0 < a n

def H2 : Prop :=
  ∀ n : ℕ, 476 < n → Even n → 0 < a n

theorem main : H1 → H2 → OMA.R_oeis_a375580_R2.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 476
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a375580_R2_H1_R1
