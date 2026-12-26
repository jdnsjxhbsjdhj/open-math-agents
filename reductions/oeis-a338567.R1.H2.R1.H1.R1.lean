import OMAReductions.R_oeis_a338567_R1_H2_R1

/-!
Split H1 interval 18361375334787046697 < p at p = 18361375334787047697.
-/

namespace OMA.R_oeis_a338567_R1_H2_R1_H1_R1

open OMA.S_oeis_a338567

def H1 : Prop :=
  ∀ p : ℕ, 18361375334787046697 < p → p ≤ 18361375334787047697 → p.Prime → p % 4 = 1 →
    2 * (nextPrime p - p) < Nat.sqrt p

def H2 : Prop :=
  ∀ p : ℕ, 18361375334787047697 < p → p.Prime → p % 4 = 1 →
    2 * (nextPrime p - p) < Nat.sqrt p

theorem main : H1 → H2 → OMA.R_oeis_a338567_R1_H2_R1.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 18361375334787047697
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a338567_R1_H2_R1_H1_R1
