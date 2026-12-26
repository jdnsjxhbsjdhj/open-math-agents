import OMAReductions.R_oeis_a005259_R3

/-!
Split H1 interval 3 ≤ n at n = 303.
-/

namespace OMA.R_oeis_a005259_R3_H1_R1

open Polynomial Finset OMA.S_oeis_a005259

def H1 : Prop :=
  ∀ n : ℕ, 3 ≤ n → n ≤ 303 → Odd n → ¬ n.Prime → Irreducible (aperyPoly n)

def H2 : Prop :=
  ∀ n : ℕ, 303 < n → Odd n → ¬ n.Prime → Irreducible (aperyPoly n)

theorem main : H1 → H2 → OMA.R_oeis_a005259_R3.H1 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 303
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_oeis_a005259_R3_H1_R1
