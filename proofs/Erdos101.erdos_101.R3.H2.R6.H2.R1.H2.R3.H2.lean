import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3

open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R1_H2_R3.H2 := by
  classical
  intro s C
  refine ⟨(4 * s) ^ 2 * C, ?_⟩
  intro T B U hN hB hUT A hA
  let f := fun z : ℝ² × ℝ² => line[ℝ, z.1, z.2]
  have cover : A ⊆ (B ×ˢ T).image f := by
    intro L hL
    obtain ⟨⟨⟨p, hp, q, hq, hpq, rfl⟩, _⟩, a, ha, hal⟩ := hA L hL
    by_cases hap : a = p
    · subst a
      exact mem_image.mpr ⟨(p, q), mem_product.mpr ⟨ha, hUT hq⟩, rfl⟩
    · refine mem_image.mpr ⟨(a, p), mem_product.mpr ⟨ha, hUT hp⟩, ?_⟩
      exact affineSpan_pair_eq_of_mem_of_mem_of_ne hal (left_mem_affineSpan_pair ℝ p q) hap
  have hc : A.card ≤ B.card * T.card := by
    simpa using (card_le_card cover).trans card_image_le
  have hs : (4 * s * B.card) ^ 2 ≤ T.card ^ 2 := by
    rw [mul_pow]
    refine (Nat.mul_le_mul_left _ hB).trans ?_
    rw [← mul_assoc, pow_two T.card]
    exact Nat.mul_le_mul_right _ hN
  refine (Nat.mul_le_mul_left _ hc).trans ?_
  rw [← mul_assoc, pow_two]
  exact Nat.mul_le_mul_right _ (by nlinarith only [hs])
