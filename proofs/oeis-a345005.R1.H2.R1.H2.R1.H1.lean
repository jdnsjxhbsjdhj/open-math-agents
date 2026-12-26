import OMAReductions.R_oeis_a345005_R1_H2_R1_H2_R1

-- Credit: @wholien
theorem OMA.solution : OMA.R_oeis_a345005_R1_H2_R1_H2_R1.H1 := by
  rintro k lo hi _ _ _ rfl he
  have hd : 3 ^ 12 ∣ k :=
    ((by norm_num : Nat.Prime 3).pow_dvd_iff_le_factorization (by omega)).mpr he
  have h := Nat.le_of_dvd (by omega : 0 < k) hd
  norm_num at h
  omega
