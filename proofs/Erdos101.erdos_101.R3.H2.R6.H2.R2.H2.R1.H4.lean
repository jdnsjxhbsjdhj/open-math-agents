import OMAReductions.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1

-- Credit: @zy32tang
/-
Transport a four-point line by mapping two of its generators. Its intersection
with the new point set is exactly the image of its old intersection. Recovering
the generators proves injectivity on lines, independently of the marking.
-/

open EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R3_H2_R6_H2_R2_H2_R1.H4 := by
  intro T U f P G sub inj inc rich keep marks
  have gen (M : AffineSubspace ℝ ℝ²) (hM : M ∈ G) :
      ∃ a ∈ U, ∃ b ∈ U, a ≠ b ∧ line[ℝ,a,b] = M := by
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := (rich hM).1
    exact ⟨a, keep _ hM a ha (left_mem_affineSpan_pair ..),
      b, keep _ hM b hb (right_mem_affineSpan_pair ..), hab, rfl⟩
  have tr (M : AffineSubspace ℝ ℝ²) (hM : M ∈ G) :
      ∃ N ∈ linesWithPointsFor 4 (↑(U.image f) : Set ℝ²), ∀ x ∈ U, f x ∈ N ↔ x ∈ M := by
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := gen M hM
    let N := line[ℝ,f a,f b]
    have h := inc a ha b hb
    refine ⟨N, ⟨⟨f a, Finset.mem_image_of_mem f ha, f b, Finset.mem_image_of_mem f hb,
      fun e => hab (inj ha hb e), rfl⟩, ?_⟩, h⟩
    have r : (line[ℝ,a,b] : Set ℝ²) ∩ T ⊆ (U : Set ℝ²) :=
      fun x hx => keep _ hM x hx.2 hx.1
    have t : (N : Set ℝ²) ∩ ↑(U.image f) = f '' ((line[ℝ,a,b] : Set ℝ²) ∩ T) := by
      rw [Finset.coe_image]
      ext y
      constructor
      · rintro ⟨hy, x, hx, rfl⟩
        exact ⟨x, ⟨(h x hx).mp hy, sub hx⟩, rfl⟩
      · rintro ⟨x, hx, rfl⟩
        exact ⟨(h x (r hx)).mpr hx.1, x, r hx, rfl⟩
    rw [t, (inj.mono r).ncard_image]
    exact (rich hM).2
  choose! g hg using tr
  refine ⟨G.image g, Finset.card_image_of_injOn ?_, ?_, ?_⟩
  · intro M hM N hN e
    have s (x : ℝ²) (hx : x ∈ U) (hxM : x ∈ M) : x ∈ N := by
      rw [← (hg N hN).2 x hx, ← e]
      exact ((hg M hM).2 x hx).mpr hxM
    obtain ⟨a, ha, b, hb, hab, rfl⟩ := gen M hM
    obtain ⟨c, _, d, _, _, rfl⟩ := gen N hN
    exact affineSpan_pair_eq_of_mem_of_mem_of_ne
      (s a ha (left_mem_affineSpan_pair ..))
      (s b hb (right_mem_affineSpan_pair ..)) hab
  · rw [Finset.coe_image]
    rintro _ ⟨M, hM, rfl⟩
    exact (hg M hM).1
  · rw [Finset.forall_mem_image]
    intro M hM
    refine (marks M hM).trans (Finset.card_le_card_of_injOn f ?_ ?_)
    · intro x hx
      obtain ⟨hu, hL, hp⟩ := Finset.mem_filter.mp hx
      exact Finset.mem_filter.mpr
        ⟨Finset.mem_image_of_mem f hu, ((hg M hM).2 x hu).mpr hL, hp⟩
    · exact inj.mono (Finset.coe_subset.mpr (Finset.filter_subset _ _))
