import OMAReductions.R_Erdos604_erdos_604_variants_average_R3_H2_R1

open scoped EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos604_erdos_604_variants_average_R3_H2_R1.H1 := by
  classical
  intro B hB hs
  obtain ⟨x, hx⟩ := Finset.card_pos.mp (show 0 < #B by omega)
  refine ⟨x, hx, ?_⟩
  let f := fun y : ℝ² => dist y x
  have bound (d : ℝ) : #((B.erase x).filter fun y => f y = d) ≤ 2 := by
    by_contra! h
    obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp h
    simp only [Finset.mem_filter, Finset.mem_erase, f] at ha hb hc
    rcases hs with hl | ⟨o, r, ho⟩
    · have ht : Collinear ℝ ({a, b, c} : Set ℝ²) := by
        apply hl.subset
        simp [Set.insert_subset_iff, ha.1.2, hb.1.2, hc.1.2]
      have hw : Sbtw ℝ a b c :=
        ⟨ht.wbtw_of_dist_eq_of_dist_le ha.2 hb.2.le hc.2 hac, hab.symm, hbc⟩
      have hlt := hw.dist_lt_max_dist x
      simp [ha.2, hb.2, hc.2] at hlt
    · have hxo : x ≠ o := by
        rintro rfl
        exact ha.1.1 (dist_eq_zero.mp (by rw [dist_comm, ho a ha.1.2, ← ho x hx, dist_self]))
      have hr (y : ℝ²) (hy : y ∈ B) : dist y o = r := (dist_comm _ _).trans (ho y hy)
      exact (EuclideanGeometry.eq_of_dist_eq_of_dist_eq_of_finrank_eq_two
        (by simp) hxo hab ha.2 hb.2 hc.2 (hr a ha.1.2) (hr b hb.1.2) (hr c hc.1.2)).elim
        hac.symm hbc.symm
  have hcount : #(B.erase x) ≤ distinctDistancesFrom B x * 2 := by
    calc
      _ = ∑ d ∈ (B.erase x).image f, #((B.erase x).filter fun y => f y = d) :=
        Finset.card_eq_sum_card_image f _
      _ ≤ ∑ _d ∈ (B.erase x).image f, 2 := Finset.sum_le_sum fun d _ => bound d
      _ = _ := by rw [Finset.sum_const, smul_eq_mul, distinctDistancesFrom]; congr 1; apply congrArg Finset.card; ext; simp [f]
  rw [Finset.card_erase_of_mem hx] at hcount
  omega
