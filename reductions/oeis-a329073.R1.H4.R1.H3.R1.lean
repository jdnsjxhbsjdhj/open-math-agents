import OMAReductions.R_oeis_a329073_R1_H4_R1

/-!
Split H3 at p = 300.
-/

namespace OMA.R_oeis_a329073_R1_H4_R1_H3_R1

open OMA.S_oeis_a329073

def H1 : Prop :=
  ∀ p : ℕ, p ≤ 300 → p.Prime → 5 < p → CongSq (S0 (-6) p) ((jacobiSym 3 p : ℚ) * S0 (-50) p) p

def H2 : Prop :=
  ∀ p : ℕ, 300 < p → p.Prime → 5 < p → CongSq (S0 (-6) p) ((jacobiSym 3 p : ℚ) * S0 (-50) p) p

theorem main : H1 → H2 → OMA.R_oeis_a329073_R1_H4_R1.H3 := by
  intro h1 h2 p
  by_cases hle : p ≤ 300
  · exact h1 p hle
  · exact h2 p (by omega)

end OMA.R_oeis_a329073_R1_H4_R1_H3_R1
