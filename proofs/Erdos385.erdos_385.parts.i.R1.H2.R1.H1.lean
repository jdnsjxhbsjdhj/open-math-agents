import OMAReductions.R_Erdos385_erdos_385_parts_i_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos385_erdos_385_parts_i_R1_H2_R1.H1 := by
  intro n hn hmod h7
  by_contra! hle
  have hlo := (Nat.minFac_prime (show n - 7 ≠ 1 by omega)).two_le
  have hd := Nat.minFac_dvd (n - 7)
  generalize (n - 7).minFac = p at hlo hle hd
  interval_cases p <;> omega
