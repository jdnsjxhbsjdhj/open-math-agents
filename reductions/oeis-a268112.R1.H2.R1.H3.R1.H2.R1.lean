import OMAReductions.R_oeis_a268112_R1_H2_R1_H3_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H2_R1

open Finset OMA.S_oeis_a268112

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 3511 < p → 2^(p-1) ≡ 1 [MOD p^3] →
    48*((2:ZMod (p^5))^(p-1)-1) ≠
      7*(p:ZMod (p^5))^3*(∑ i ∈ Icc 1 ((p-1)/2), ((i:ZMod (p^5))⁻¹)^3)

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 3511 < p → 2^(p-1) ≡ 1 [MOD p^3] →
    48*((2:ZMod (p^5))^(p-1)-1) ≠
      7*(p:ZMod (p^5))^3*(∑ i ∈ Icc 1 ((p-1)/2), ((i:ZMod (p^5))⁻¹)^3)

theorem main : H1 → H2 → OMA.R_oeis_a268112_R1_H2_R1_H3_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a268112_R1_H2_R1_H3_R1_H2_R1
