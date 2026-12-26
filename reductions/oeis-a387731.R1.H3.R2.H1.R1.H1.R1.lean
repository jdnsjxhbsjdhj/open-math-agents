import OMAReductions.R_oeis_a387731_R1_H3_R2_H1_R1

/-!
Split H1 interval 0 < n at n = 300.
-/

namespace OMA.R_oeis_a387731_R1_H3_R2_H1_R1_H1_R1

open OMA.S_oeis_a387731

def H1 : Prop :=
  ∀ n : ℕ, 0 < n → n ≤ 300 → Even n → a n % 2 = n % 2

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → Even n → a n % 2 = n % 2

theorem main : H1 → H2 → OMA.R_oeis_a387731_R1_H3_R2_H1_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 300
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a387731_R1_H3_R2_H1_R1_H1_R1
