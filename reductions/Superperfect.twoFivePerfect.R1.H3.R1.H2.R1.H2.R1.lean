import OMAReductions.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1

/-!
Split H2 at p = 300.
-/

namespace OMA.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1_H2_R1

open ArithmeticFunction

def H1 : Prop :=
  ∀ p e u : ℕ, p ≤ 300 → p.Prime → p.Coprime u → 1 < u →
    ((p : ZMod 5) = 2 ∨ (p : ZMod 5) = 3) → 7 ≤ e → 4 ∣ e + 1 →
    sigma 1 ((sigma 1 (p ^ e) / 5) * sigma 1 u) ≠ p ^ e * u

def H2 : Prop :=
  ∀ p e u : ℕ, 300 < p → p.Prime → p.Coprime u → 1 < u →
    ((p : ZMod 5) = 2 ∨ (p : ZMod 5) = 3) → 7 ≤ e → 4 ∣ e + 1 →
    sigma 1 ((sigma 1 (p ^ e) / 5) * sigma 1 u) ≠ p ^ e * u

theorem main : H1 → H2 → OMA.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1.H2 := by
  intro h1 h2 p e u
  by_cases h : p ≤ 300
  · exact h1 p e u h
  · exact h2 p e u (Nat.lt_of_not_ge h)

end OMA.R_Superperfect_twoFivePerfect_R1_H3_R1_H2_R1_H2_R1
