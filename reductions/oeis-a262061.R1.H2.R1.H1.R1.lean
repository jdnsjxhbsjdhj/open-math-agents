import OMAReductions.R_oeis_a262061_R1_H2_R1

/-!
Split H1 interval 1 ≤ n at n = 301.
-/

namespace OMA.R_oeis_a262061_R1_H2_R1_H1_R1

def H1 : Prop :=
  ∀ n : ℕ, 1 ≤ n → n ≤ 301 → OMA.S_oeis_a262061.prime (n + 1) ^ n < OMA.S_oeis_a262061.prime n ^ (n + 1)

def H2 : Prop :=
  ∀ n : ℕ, 301 < n → OMA.S_oeis_a262061.prime (n + 1) ^ n < OMA.S_oeis_a262061.prime n ^ (n + 1)

theorem main : H1 → H2 → OMA.R_oeis_a262061_R1_H2_R1.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 301
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a262061_R1_H2_R1_H1_R1
