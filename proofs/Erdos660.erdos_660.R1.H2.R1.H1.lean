import OMAReductions.R_Erdos660_erdos_660_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos660_erdos_660_R1_H2_R1.H1 := by
  intro S m c
  calc
    _ ≤ ∑ r ∈ S, (c + (m r - c)) := Finset.sum_le_sum fun r _ => by omega
    _ = _ := by rw [Finset.sum_add_distrib, Finset.sum_const, smul_eq_mul, Nat.mul_comm]
