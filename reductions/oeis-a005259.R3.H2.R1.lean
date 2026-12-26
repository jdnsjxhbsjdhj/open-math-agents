import OMAReductions.R_oeis_a005259_R3

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a005259_R3_H2_R1

open Polynomial Finset OMA.S_oeis_a005259

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 3 ≤ p → 2^(p-1) ≡ 1 [MOD p^2] → p ≠ 1093 → p ≠ 3511 → ∀ x : ℚ, ¬ (aperyPoly p).IsRoot x

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 3 ≤ p → 2^(p-1) ≡ 1 [MOD p^2] → p ≠ 1093 → p ≠ 3511 → ∀ x : ℚ, ¬ (aperyPoly p).IsRoot x

theorem main : H1 → H2 → OMA.R_oeis_a005259_R3.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a005259_R3_H2_R1
