import OMAReductions.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R1_H2_R4_H2_R2_H2_R2.H2 := by
  intro A B C hA hB hC hAC hBC hAB
  rcases hBC with ⟨E, rfl⟩
  rcases (UniqueFactorizationMonoid.irreducible_iff_prime.mp hA).dvd_or_dvd hAC with h | ⟨D, rfl⟩
  · exact absurd (hA.associated_of_dvd hB h) hAB
  · simpa only [MvPolynomial.totalDegree_mul_of_isDomain hA.ne_zero hB.ne_zero] using
      MvPolynomial.totalDegree_le_of_dvd_of_isDomain
        (show A * B ∣ B * (A * D) from ⟨D, by ring⟩) hC
