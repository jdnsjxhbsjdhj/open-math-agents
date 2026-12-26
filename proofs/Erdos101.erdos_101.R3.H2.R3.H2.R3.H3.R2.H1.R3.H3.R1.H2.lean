import OMAReductions.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1

/-! Cardinality bounds for the three line pencils of a shared-anchor slice. -/

open EuclideanGeometry Finset

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R3_H2_R3_H3_R2_H1_R3_H3_R1.H2 := by
  classical
  intro T B S W v w a hc hB hS ha H
  have pencil (t : ℝ²) (h : ∀ u ∈ S, ∀ p ∈ T \ B, ∀ q ∈ T \ B,
      p ≠ q → p ∈ line[ℝ, t, u] → q ∈ line[ℝ, t, u] → Disjoint (W p) (W q)) :
      (S.image (fun u => line[ℝ, t, u])).card = S.card := by
    apply card_image_of_injOn
    intro p hp q hq e
    by_contra ne
    apply disjoint_left.mp (h p hp p (hS hp) q (hS hq) ne
      (right_mem_affineSpan_pair ℝ t p) _) (H p hp).1 (H q hq).1
    change line[ℝ, t, p] = line[ℝ, t, q] at e
    rw [e]
    exact right_mem_affineSpan_pair ℝ t q
  refine ⟨pencil v (fun u hu => (H u hu).2.2.1),
    pencil w (fun u hu => (H u hu).2.2.2), ?_⟩
  apply card_le_mul_card_image
  intro L hL
  obtain ⟨u, hu, rfl⟩ := mem_image.mp hL
  obtain ⟨b, hb, ne, hm⟩ := (H u hu).2.1
  have e := affineSpan_pair_eq_of_right_mem_of_ne hm
    (show u ≠ a from fun e => (mem_sdiff.mp (hS hu)).2 (e ▸ ha))
  by_contra! h
  obtain ⟨X, hx, h3⟩ := exists_subset_card_eq (show 3 ≤ _ from h)
  have hs : X ⊆ T \ B := hx.trans ((filter_subset _ S).trans hS)
  have out (p) (hp : p ∈ B) : p ∉ X := fun h => (mem_sdiff.mp (hs h)).2 hp
  let Z := insert b (insert a X)
  have ht : Z ⊆ T := insert_subset (hB hb) (insert_subset (hB ha) (hs.trans sdiff_subset))
  apply hc (Z : Set ℝ²) (coe_subset.mpr ht) Z.finite_toSet
    (by simp [Z, ne, out a ha, out b hb, h3])
  apply (collinear_iff_exists_forall_eq_smul_vadd (Z : Set ℝ²)).mpr
  refine ⟨a, b -ᵥ a, ?_⟩
  intro p hp
  have hm : p ∈ line[ℝ, a, b] := by
    simp only [Z, mem_coe, mem_insert] at hp
    rcases hp with h | h | hp
    · exact h ▸ right_mem_affineSpan_pair ℝ a b
    · exact h ▸ left_mem_affineSpan_pair ℝ a b
    · have f : line[ℝ, a, p] = line[ℝ, a, u] := (mem_filter.mp (hx hp)).2
      rw [← e, ← f]
      exact right_mem_affineSpan_pair ℝ a p
  obtain ⟨r, hr⟩ := mem_affineSpan_pair_iff_exists_lineMap_eq.mp hm
  exact ⟨r, hr.symm⟩
