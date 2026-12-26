import OMAReductions.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1

open Finset
-- Step Green3.green_3.R1.H2.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction Green3.green_3.R1.H2.R1.H2.R1.H2.R1

/-!
The three sets `T ∩ [a, u + 2a)`, `(T ∩ [a, u + a)) + e` and `(T ∩ [a, u]) + (d + e)` are pairwise
disjoint and all lie in `[a, u + 2a)`, an interval with `u + a` elements. Since `u ∈ T`, the
third set has one element more than `T ∩ [a, u)`.
-/

theorem OMA.solution : OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1.H1 := by
  unfold OMA.R_Green3_green_3_R1_H2_R1_H2_R1_H2_R1.H1
  intro T a u d e hT hu he hde h1 h2 h3
  have hAB : Disjoint (T.filter (fun x => x < u + 2 * a))
      ((T.filter (fun x => x < u + a)).image (fun x => x + e)) := by
    rw [disjoint_left]
    intro z hz hz2
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz2
    exact h2 x (mem_filter.1 hx).1 (mem_filter.1 hx).2 (mem_filter.1 hz).1
  have hAC : Disjoint (T.filter (fun x => x < u + 2 * a))
      ((T.filter (fun x => x ≤ u)).image (fun x => x + (d + e))) := by
    rw [disjoint_left]
    intro z hz hz2
    obtain ⟨x, hx, rfl⟩ := mem_image.1 hz2
    exact h3 x (mem_filter.1 hx).1 (mem_filter.1 hx).2 (mem_filter.1 hz).1
  have hBC : Disjoint ((T.filter (fun x => x < u + a)).image (fun x => x + e))
      ((T.filter (fun x => x ≤ u)).image (fun x => x + (d + e))) := by
    rw [disjoint_left]
    intro z hz hz2
    obtain ⟨x, hx, hxz⟩ := mem_image.1 hz
    obtain ⟨y, hy, hyz⟩ := mem_image.1 hz2
    have hxy : x = y + d := by omega
    rw [hxy] at hx
    exact h1 y (mem_filter.1 hy).1 (mem_filter.1 hy).2 (mem_filter.1 hx).1
  have hsub : (T.filter (fun x => x < u + 2 * a) ∪
      (T.filter (fun x => x < u + a)).image (fun x => x + e)) ∪
      (T.filter (fun x => x ≤ u)).image (fun x => x + (d + e)) ⊆ Ico a (u + 2 * a) := by
    intro z hz
    rw [mem_Ico]
    rcases mem_union.1 hz with hz1 | hz3
    · rcases mem_union.1 hz1 with hzA | hzB
      · obtain ⟨hzT, hzlt⟩ := mem_filter.1 hzA
        exact ⟨hT z hzT, hzlt⟩
      · obtain ⟨x, hx, hxz⟩ := mem_image.1 hzB
        obtain ⟨hxT, hxlt⟩ := mem_filter.1 hx
        have := hT x hxT
        omega
    · obtain ⟨x, hx, hxz⟩ := mem_image.1 hz3
      obtain ⟨hxT, hxle⟩ := mem_filter.1 hx
      have := hT x hxT
      omega
  have hcard := card_le_card hsub
  rw [Nat.card_Ico, card_union_of_disjoint (disjoint_union_left.2 ⟨hAC, hBC⟩),
    card_union_of_disjoint hAB,
    card_image_of_injective _ (add_left_injective e),
    card_image_of_injective _ (add_left_injective (d + e))] at hcard
  have hlt : (T.filter (fun x => x < u)).card < (T.filter (fun x => x ≤ u)).card := by
    apply card_lt_card
    rw [ssubset_iff_of_subset]
    · exact ⟨u, mem_filter.2 ⟨hu, le_refl u⟩, fun h => lt_irrefl u (mem_filter.1 h).2⟩
    · intro x hx
      obtain ⟨hxT, hxlt⟩ := mem_filter.1 hx
      exact mem_filter.2 ⟨hxT, hxlt.le⟩
  omega
