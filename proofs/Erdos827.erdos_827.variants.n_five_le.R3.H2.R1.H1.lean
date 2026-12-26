import OMAReductions.R_Erdos827_erdos_827_variants_n_five_le_R3_H2_R1

-- Credit: @GusEllerm

/-!
# Shared-Edge Double Counting for Erdős 827 (`n_5 ≤ 37`)

Proves `OMA.R_Erdos827_erdos_827_variants_n_five_le_R3_H2_R1.H1`: in any 37-point set `X`,
every bad 5-subset containing two distinct 3-subsets with equal circumradius sharing an edge
contains their 4-element union (a bad 4-subset `Q ⊆ X`), and each such `Q` lies in at most
`|X \ Q| = 33` five-subsets of `X`.
-/

open Finset EuclideanGeometry
open scoped Classical

theorem OMA.solution : OMA.R_Erdos827_erdos_827_variants_n_five_le_R3_H2_R1.H1 := by
  intro X hX _hgp
  set Bad5 := (X.powersetCard 5).filter (fun Y =>
    ∃ T ∈ Y.powersetCard 3, ∃ T' ∈ Y.powersetCard 3,
      T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
        Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r)
  set Bad4 := (X.powersetCard 4).filter (fun Q =>
    ∃ T ∈ Q.powersetCard 3, ∃ T' ∈ Q.powersetCard 3,
      T ≠ T' ∧ (T ∩ T').card = 2 ∧ ∃ r : ℝ,
        Erdos827.OnCircleOfRadius T r ∧ Erdos827.OnCircleOfRadius T' r)
  have hsub : Bad5 ⊆ Bad4.biUnion (fun Q => (X \ Q).image (fun x => insert x Q)) := by
    intro Y hY
    rw [mem_filter, mem_powersetCard] at hY
    rcases hY with ⟨⟨hYX, hYcard⟩, T, hT, T', hT', hne, hinter, r, hTr, hT'r⟩
    rw [mem_powersetCard] at hT hT'
    set Q := T ∪ T'
    have hQsubY : Q ⊆ Y := union_subset hT.1 hT'.1
    have hQcard : Q.card = 4 := by
      have h : Q.card + (T ∩ T').card = T.card + T'.card := card_union_add_card_inter T T'
      omega
    have hQBad4 : Q ∈ Bad4 := by
      rw [mem_filter, mem_powersetCard]
      refine ⟨⟨hQsubY.trans hYX, hQcard⟩, T, ?_, T', ?_, hne, hinter, r, hTr, hT'r⟩
      · exact mem_powersetCard.mpr ⟨subset_union_left, hT.2⟩
      · exact mem_powersetCard.mpr ⟨subset_union_right, hT'.2⟩
    have hdiff_card : (Y \ Q).card = 1 := by
      rw [card_sdiff_of_subset hQsubY, hYcard, hQcard]
    obtain ⟨x, hx⟩ := card_eq_one.mp hdiff_card
    have hxY : x ∈ Y := by
      have hmem : x ∈ Y \ Q := by rw [hx]; exact mem_singleton_self x
      exact (mem_sdiff.mp hmem).1
    have hxnotQ : x ∉ Q := by
      have hmem : x ∈ Y \ Q := by rw [hx]; exact mem_singleton_self x
      exact (mem_sdiff.mp hmem).2
    have hYeq : insert x Q = Y := by
      ext z
      constructor
      · intro hz
        rcases mem_insert.mp hz with rfl | hzQ
        · exact hxY
        · exact hQsubY hzQ
      · intro hzY
        by_cases hzQ : z ∈ Q
        · exact mem_insert_of_mem hzQ
        · have hmem : z ∈ Y \ Q := mem_sdiff.mpr ⟨hzY, hzQ⟩
          rw [hx, mem_singleton] at hmem
          exact hmem ▸ mem_insert_self x Q
    exact mem_biUnion.mpr ⟨Q, hQBad4, mem_image.mpr ⟨x, mem_sdiff.mpr ⟨hYX hxY, hxnotQ⟩, hYeq⟩⟩
  calc Bad5.card
      ≤ (Bad4.biUnion (fun Q => (X \ Q).image (fun x => insert x Q))).card := card_le_card hsub
    _ ≤ ∑ Q ∈ Bad4, ((X \ Q).image (fun x => insert x Q)).card := card_biUnion_le
    _ ≤ ∑ Q ∈ Bad4, 33 := by
        refine sum_le_sum fun Q hQ => ?_
        have hQ' := (mem_powersetCard.mp (mem_filter.mp hQ).1)
        calc ((X \ Q).image (fun x => insert x Q)).card
            ≤ (X \ Q).card := card_image_le
          _ = X.card - Q.card := card_sdiff_of_subset hQ'.1
          _ = 33 := by omega
    _ = 33 * Bad4.card := by simp [mul_comm]
