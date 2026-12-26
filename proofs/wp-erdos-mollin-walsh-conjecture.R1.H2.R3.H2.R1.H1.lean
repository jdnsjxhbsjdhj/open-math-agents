import OMAReductions.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3_H2_R1

-- Step wp-erdos-mollin-walsh-conjecture.R1.H2.R3.H2.R1.H1: hypothesis H1 of reduction wp-erdos-mollin-walsh-conjecture.R1.H2.R3.H2.R1
-- vacuous: 0 < 2*j+1 ≤ 601 cannot be divisible by the 26-digit modulus

theorem OMA.solution : OMA.R_wp_erdos_mollin_walsh_conjecture_R1_H2_R3_H2_R1.H1 := by
  intro j hj hd
  exfalso
  have h1 : 63099718248586895676354911 ≤ 2*j+1 := Nat.le_of_dvd (Nat.succ_pos _) hd
  clear hd
  omega
