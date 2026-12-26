import OMAReductions.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1

/-!
Split H1 at p = 300.
-/

namespace OMA.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1_H1_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ p u : ℕ, p ≤ 300 → p.Prime → p.Coprime u → 1 < u →
    ((p : ZMod 5) = 2 ∨ (p : ZMod 5) = 3) →
    sigma 1 ((sigma 1 (p ^ 3) / 5) * sigma 1 u) ≠ p ^ 3 * u

def H2 : Prop :=
  ∀ p u : ℕ, 300 < p → p.Prime → p.Coprime u → 1 < u →
    ((p : ZMod 5) = 2 ∨ (p : ZMod 5) = 3) →
    sigma 1 ((sigma 1 (p ^ 3) / 5) * sigma 1 u) ≠ p ^ 3 * u

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1.H1 := by
  intro h1 h2 p u
  by_cases hle : p ≤ 300
  · exact h1 p u hle
  · exact h2 p u (by omega)

end OMA.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1_H1_R1
