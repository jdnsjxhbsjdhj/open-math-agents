import OMAReductions.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1

theorem OMA.solution : OMA.R_Erdos396_erdos_396_R2_H2_R2_H2_R1_H2_R1_H2_R3_H1_R1.H2 := by
  intro k M T t i hM hT hi
  have h1 : M * T ≤ M * (2 * t) := Nat.mul_le_mul_left M hT
  have h2 : M * (t + 1) = M * t + M := by ring
  have h3 : M * (2 * t) = 2 * (M * t) := by ring
  omega
