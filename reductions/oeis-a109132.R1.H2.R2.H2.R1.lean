import OMAReductions.R_oeis_a109132_R1_H2_R2

/-!
Split tail 700 < n at n = 1000.
-/

namespace OMA.R_oeis_a109132_R1_H2_R2_H2_R1

open OMA.S_oeis_a109132

def H1 : Prop :=
  ∀ n : ℕ, 700 < n → n ≤ 1000 → ¬ (n + 1).Prime → ¬ IsFactorialChenPrime (n.factorial + 1)

def H2 : Prop :=
  ∀ n : ℕ, 1000 < n → ¬ (n + 1).Prime → ¬ IsFactorialChenPrime (n.factorial + 1)

theorem main : H1 → H2 → OMA.R_oeis_a109132_R1_H2_R2.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 1000
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a109132_R1_H2_R2_H2_R1
