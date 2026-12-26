import OMAReductions.R_oeis_a109132_R1_H2_R1

/-!
Split H3 interval 500 < n at n = 800.
-/

namespace OMA.R_oeis_a109132_R1_H2_R1_H3_R1

open OMA.S_oeis_a109132

def H1 : Prop :=
  ∀ n : ℕ, 500 < n → n ≤ 800 → ¬ (n + 1).Prime → IsFactorialChenPrime (n.factorial + 1) → n ≤ 77

def H2 : Prop :=
  ∀ n : ℕ, 800 < n → ¬ (n + 1).Prime → IsFactorialChenPrime (n.factorial + 1) → n ≤ 77

theorem main : H1 → H2 → OMA.R_oeis_a109132_R1_H2_R1.H3 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 800
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a109132_R1_H2_R1_H3_R1
