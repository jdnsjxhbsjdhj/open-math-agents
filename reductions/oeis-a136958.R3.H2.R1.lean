import OMAReductions.R_oeis_a136958_R3

/-!
Split H2 at n = 300.
-/

namespace OMA.R_oeis_a136958_R3_H2_R1

open OMA.S_oeis_a136958

def H1 : Prop :=
  ∀ n : ℕ, n ≤ 300 → 10 ^ 21 ≤ n → n % 10 ≠ 0 → ¬ IsTerm n

def H2 : Prop :=
  ∀ n : ℕ, 300 < n → 10 ^ 21 ≤ n → n % 10 ≠ 0 → ¬ IsTerm n

theorem main : H1 → H2 → OMA.R_oeis_a136958_R3.H2 := by
  intro h1 h2 n
  by_cases hle : n ≤ 300
  · exact h1 n hle
  · exact h2 n (by omega)

end OMA.R_oeis_a136958_R3_H2_R1
