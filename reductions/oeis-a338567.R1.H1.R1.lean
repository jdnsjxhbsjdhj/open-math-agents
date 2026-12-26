import OMAReductions.R_oeis_a338567_R1

/-!
Split H1 interval 199 < p at p = 9180687667393523448.
-/

namespace OMA.R_oeis_a338567_R1_H1_R1

open OMA.S_oeis_a338567

def H1 : Prop :=
  ∀ p : ℕ, 199 < p → p ≤ 9180687667393523448 → p ≤ 18361375334787046697 → p.Prime →
    (nextPrime p - p) * (nextPrime (nextPrime p) - p) < p

def H2 : Prop :=
  ∀ p : ℕ, 9180687667393523448 < p → p ≤ 18361375334787046697 → p.Prime →
    (nextPrime p - p) * (nextPrime (nextPrime p) - p) < p

theorem main : H1 → H2 → OMA.R_oeis_a338567_R1.H1 := by
  intro h1 h2 p hlo
  by_cases hle : p ≤ 9180687667393523448
  · exact h1 p hlo hle
  · exact h2 p (by omega)

end OMA.R_oeis_a338567_R1_H1_R1
