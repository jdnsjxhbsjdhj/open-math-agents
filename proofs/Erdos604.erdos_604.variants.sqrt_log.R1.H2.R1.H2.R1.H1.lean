import OMAReductions.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H2_R1

open scoped EuclideanGeometry

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_sqrt_log_R1_H2_R1_H2_R1.H1 := by
  classical
  intro T hT x r
  by_contra! h
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
  obtain ⟨haT, har⟩ := Finset.mem_filter.mp ha
  obtain ⟨hbT, hbr⟩ := Finset.mem_filter.mp hb
  obtain ⟨hcT, hcr⟩ := Finset.mem_filter.mp hc
  have hcol : Collinear ℝ ({a, b, c} : Set ℝ²) := by
    apply hT.subset
    simp [Set.insert_subset_iff, haT, hbT, hcT]
  have hmid : Sbtw ℝ a b c :=
    ⟨hcol.wbtw_of_dist_eq_of_dist_le har hbr.le hcr hac, hab.symm, hbc⟩
  simpa [har, hbr, hcr] using hmid.dist_lt_max_dist x
