import OMAReductions.R_Erdos1003_erdos_1003_R1_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos1003_erdos_1003_R1_H2_R2_H2_R1.H1 := by
  intro A S a b D p g u v hg hp hd he hu hv
  apply Nat.eq_of_mul_eq_mul_left hg
  suffices h : g * (A * p * v + 1) + S * a = g * (S * u) + S * a from Nat.add_right_cancel h
  calc
    g * (A * p * v + 1) + S * a = A * (g * v) * p + (S * a + g) := by ring
    _ = (A * b + D) * p := by rw [← hv, ← he, add_mul]
    _ = S * a * ((p - 1) + 1) := by rw [← hd, Nat.sub_add_cancel hp]
    _ = S * (a * (p - 1)) + S * a := by ring
    _ = g * (S * u) + S * a := by rw [hu]; ring
