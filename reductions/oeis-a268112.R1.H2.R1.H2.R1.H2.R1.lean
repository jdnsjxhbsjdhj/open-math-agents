import OMAReductions.R_oeis_a268112_R1_H2_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_oeis_a268112_R1_H2_R1_H2_R1_H2_R1

open Finset OMA.S_oeis_a268112

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 11 ≤ p → p ≠ 16843 → p ≠ 2124679 →
    ¬ (p:ℤ)^3 ∣ (∑ i ∈ Icc 1 (p-1), ((i:ℚ)^2)⁻¹).num

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 11 ≤ p → p ≠ 16843 → p ≠ 2124679 →
    ¬ (p:ℤ)^3 ∣ (∑ i ∈ Icc 1 (p-1), ((i:ℚ)^2)⁻¹).num

theorem main : H1 → H2 → OMA.R_oeis_a268112_R1_H2_R1_H2_R1.H2 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a268112_R1_H2_R1_H2_R1_H2_R1
