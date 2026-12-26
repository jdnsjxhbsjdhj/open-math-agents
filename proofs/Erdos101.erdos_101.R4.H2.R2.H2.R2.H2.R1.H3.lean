import OMAReductions.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R2_H2_R2_H2_R1.H3 := by
  intro F P Q hF hF3 hP hQ hP2 hQ2 hPF hQF
  obtain ⟨R, rfl⟩ := hQF
  have hR := right_ne_zero_of_mul hF
  rw [MvPolynomial.totalDegree_mul_of_isDomain hQ.ne_zero hR] at hF3
  constructor
  · obtain ⟨T, hT⟩ := hPF
    have ht := hF
    rw [hT] at ht
    have hd := congrArg MvPolynomial.totalDegree hT
    rw [MvPolynomial.totalDegree_mul_of_isDomain hQ.ne_zero hR,
      MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero (right_ne_zero_of_mul ht)] at hd
    omega
  · rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hP).dvd_or_dvd hPF with h | ⟨T, rfl⟩
    · exact h
    · rw [MvPolynomial.totalDegree_mul_of_isDomain hP.ne_zero (right_ne_zero_of_mul hR)] at hF3
      omega
