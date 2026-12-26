import OMAReductions.R_oeis_a279142_R1_H2_R1_H2_R1

/-!
Split H3 interval 12 ≤ t at t = 312.
-/

namespace OMA.R_oeis_a279142_R1_H2_R1_H2_R1_H3_R1

open OMA.S_oeis_a279142

def H1 : Prop :=
  ∀ t : ℕ, 12 ≤ t → t ≤ 312 → t % 3 = 0 → cell 137 t 9 0 = false

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in

def H2 : Prop :=
  ∀ t : ℕ, 312 < t → t % 3 = 0 → cell 137 t 9 0 = false

set_option maxHeartbeats 6000000 in
set_option maxRecDepth 8192 in

theorem main : H1 → H2 → OMA.R_oeis_a279142_R1_H2_R1_H2_R1.H3 := by
  intro h1 h2 t hlo
  by_cases hle : t ≤ 312
  · exact h1 t hlo hle
  · exact h2 t (by omega)

end OMA.R_oeis_a279142_R1_H2_R1_H2_R1_H3_R1
