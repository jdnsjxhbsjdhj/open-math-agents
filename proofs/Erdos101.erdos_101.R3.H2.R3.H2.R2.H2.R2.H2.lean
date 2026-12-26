import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2

-- Step Erdos101.erdos_101.R1.H1.R2.H2.R1.H2.R3.H1
-- Shorter proof of the identical statement: port of the merged proof of Erdos101.erdos_101.R1.H1.R3.H2.R1.H2.R3.H1 on main.
-- Submitted by @McCune1 (LeanSolver). Original author credit stays with that proof.

open EuclideanGeometry Finset in
open scoped Classical in
theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R2_H2_R2.H2 := by
  intro T B A H
  calc _ ≤ ((B ×ˢ T).image fun e => line[ℝ, e.1, e.2]).card := card_le_card fun L h => by
        obtain ⟨h, a, ha, ha'⟩ := mem_filter.mp h
        obtain ⟨⟨p, hp, q, hq, pq, rfl⟩, -⟩ := H L h
        by_cases e : a = p
        · subst a
          exact mem_image.2 ⟨(p, q), mem_product.2 ⟨ha, hq⟩, rfl⟩
        exact mem_image.2 ⟨(a, p), mem_product.2 ⟨ha, hp⟩,
          affineSpan_pair_eq_of_mem_of_mem_of_ne ha' (left_mem_affineSpan_pair ..) e⟩
    _ ≤ _ := card_image_le.trans (card_product B T).le
