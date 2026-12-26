import OMAReductions.R_oeis_a120334_R1

/-!
Split H1 interval 17 ≤ p at p = 317.
-/

namespace OMA.R_oeis_a120334_R1_H1_R1

open OMA.S_oeis_a120334

def H1 : Prop :=
  ∀ p : ℕ, 17 ≤ p → p ≤ 317 → p.Prime →
    OMA.S_oeis_a120334.IsNearPower p →
    OMA.S_oeis_a120334.MersenneExp p →
    OMA.S_oeis_a120334.WagstaffExp p

def H2 : Prop :=
  ∀ p : ℕ, 317 < p → p.Prime →
    OMA.S_oeis_a120334.IsNearPower p →
    OMA.S_oeis_a120334.MersenneExp p →
    OMA.S_oeis_a120334.WagstaffExp p

theorem main : H1 → H2 → OMA.R_oeis_a120334_R1.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 317
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a120334_R1_H1_R1
