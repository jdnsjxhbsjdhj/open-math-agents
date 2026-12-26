import OMAReductions.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1

-- Step oeis-a284760.R1.H3.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a284760.R1.H3.R1.H3.R1.H2.R1
-- Credit: @justinehler

theorem OMA.solution : OMA.R_oeis_a284760_R1_H3_R1_H3_R1_H2_R1.H1 := by
  intro n h1 h301 _ hnp _ _ hall _
  have hp : n.minFac.Prime := Nat.minFac_prime (by omega)
  have hsq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hnp
  have hge : 37 ≤ n.minFac := by
    rcases (hall n.minFac hp (Nat.minFac_dvd n)).1 with h | ⟨h, _⟩ <;> omega
  have hlb : 37 ^ 2 ≤ n.minFac ^ 2 := Nat.pow_le_pow_left hge 2
  omega
