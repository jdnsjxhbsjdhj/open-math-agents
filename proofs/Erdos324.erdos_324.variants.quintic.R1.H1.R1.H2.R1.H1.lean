import OMAReductions.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos324_erdos_324_variants_quintic_R1_H1_R1_H2_R1.H1 := by
  intro A P Q hA hPQ hsum hprod
  by_contra! h
  have hP : 0 ≤ P := by omega
  have hQ : A ≤ Q := by omega
  have hsmall : 5 * P < A := by
    apply lt_of_mul_lt_mul_right _ hA.le
    calc
      5 * P * A ≤ 5 * P * Q := mul_le_mul_of_nonneg_left hQ (by omega)
      _ < A * A := by simpa [pow_two] using hprod
  have hlarge : 9 * A ≤ 5 * Q := by omega
  linarith [mul_le_mul_of_nonneg_left hlarge hP, mul_le_mul_of_nonneg_right h hA.le]
