import OMAReductions.R_mo_383495_R2_H2_R1

/-!
Split tail 7 ≤ n at n = 307.
-/

namespace OMA.R_mo_383495_R2_H2_R1_H2_R1

open Polynomial

def H1 : Prop :=
  ∀ n : ℕ, 7 ≤ n → n ≤ 307 → Odd n → ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

def H2 : Prop :=
  ∀ n : ℕ, 307 < n → Odd n → ∃ p : ℕ, p.Prime ∧ 2 * p < n * (n + 3) ∧
    Irreducible (X ^ n - X - 1 : (ZMod p)[X])

theorem main : H1 → H2 → OMA.R_mo_383495_R2_H2_R1.H2 := by
  intro h1 h2 n hlo
  by_cases hle : n ≤ 307
  · exact h1 n hlo hle
  · exact h2 n (by omega)

end OMA.R_mo_383495_R2_H2_R1_H2_R1
