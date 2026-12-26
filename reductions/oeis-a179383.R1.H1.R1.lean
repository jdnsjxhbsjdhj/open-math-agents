import OMAReductions.R_oeis_a179383_R1

/-!
Split H1 interval 5 ≤ d at d = 305.
-/

namespace OMA.R_oeis_a179383_R1_H1_R1

open OMA.S_oeis_a179383 Finset Function

def H1 : Prop :=
  ∀ d : ℕ, 5 ≤ d → d ≤ 305 → Odd d → ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧
    orderOf (2 : ZMod q) = q-1 ∧ d.totient/2 + d/4 ≤ q ∧ q ≤ d

def H2 : Prop :=
  ∀ d : ℕ, 305 < d → Odd d → ∃ q : ℕ, q.Prime ∧ 3 ≤ q ∧
    orderOf (2 : ZMod q) = q-1 ∧ d.totient/2 + d/4 ≤ q ∧ q ≤ d

theorem main : H1 → H2 → OMA.R_oeis_a179383_R1.H1 := by
  intro h1 h2 d hlo
  by_cases hle : d ≤ 305
  · exact h1 d hlo hle
  · exact h2 d (by omega)

end OMA.R_oeis_a179383_R1_H1_R1
