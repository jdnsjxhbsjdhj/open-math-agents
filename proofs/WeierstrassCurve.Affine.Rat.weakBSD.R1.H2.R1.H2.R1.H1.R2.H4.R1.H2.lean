import OMAReductions.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1

-- Credit: @eltociear
-- Take B = |A|. If p > |A| is prime and p • x = 0, the additive order of x divides both p and |A|;
-- it cannot be p (p > |A|), so it is 1 and x = 0.

theorem OMA.solution : OMA.R_WeierstrassCurve_Affine_Rat_weakBSD_R1_H2_R1_H2_R1_H1_R2_H4_R1.H2 := by
  intro A _ _
  refine ⟨Nat.card A, fun p hp hB x hx => ?_⟩
  rcases (Nat.dvd_prime hp).mp (addOrderOf_dvd_of_nsmul_eq_zero hx) with h | h
  · exact AddMonoid.addOrderOf_eq_one_iff.mp h
  · have hcard := Nat.le_of_dvd Nat.card_pos (h ▸ addOrderOf_dvd_natCard x)
    omega
