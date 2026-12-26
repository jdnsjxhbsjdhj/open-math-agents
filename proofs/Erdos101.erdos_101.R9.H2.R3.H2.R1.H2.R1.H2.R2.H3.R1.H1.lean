import OMAReductions.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2_H3_R1

-- Step Erdos101.erdos_101.R9.H2.R3.H2.R1.H2.R1.H2.R2.H3.R1.H1: hypothesis H1 of reduction Erdos101.erdos_101.R9.H2.R3.H2.R1.H2.R1.H2.R2.H3.R1
-- H1 := non-collinear pairwise linked corners (a, b, c) in T number at most
-- 12 alpha |S|^3 + 12 |richBases| |S|.
-- Proof: for a corner, a and b lie on a line l of L, a != b and c is off l (non-collinear), so c is
-- in the set R l of points linked to two points of l; charge the corner to (l, (a, b), c). A line
-- has 4 points of S, so at most 12 ordered pairs (a, b). Rich lines have |R l| <= |S|; the others
-- have |R l| < alpha |S|, and |L| <= |S|^2 because a line is determined by two of its points.

open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R9_H2_R3_H2_R1_H2_R1_H2_R2_H3_R1.H1 := by
  intro α hα S L D onL F linked T corners richBases hF4
  let R := fun l => T.filter fun r => ∃ p ∈ T, ∃ q ∈ T,
    p ≠ q ∧ onL l p ∧ onL l q ∧ ¬ onL l r ∧ linked p r ∧ linked q r
  have hsub : corners ⊆ L.biUnion (fun l => ((F l).offDiag ×ˢ R l).image
      (fun w => (w.1.1, (w.1.2, w.2)))) := by
    intro z hz
    obtain ⟨hzT, ⟨l, hl, hal, hbl⟩, hac, hbc, hdet⟩ := Finset.mem_filter.1 hz
    obtain ⟨ha, hbc'⟩ := Finset.mem_product.1 hzT
    obtain ⟨hb, hc⟩ := Finset.mem_product.1 hbc'
    have hne : z.1 ≠ z.2.1 := by
      intro h
      apply hdet
      rw [← h]
      ring
    have hcl : ¬ onL l z.2.2 := by
      intro h
      apply hdet
      dsimp only [onL] at hal hbl h
      rw [hal, hbl, h]
      ring
    rw [Finset.mem_biUnion]
    refine ⟨l, hl, Finset.mem_image.2 ⟨((z.1, z.2.1), z.2.2), Finset.mem_product.2
      ⟨Finset.mem_offDiag.2 ⟨Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ha).1, hal⟩,
        Finset.mem_filter.2 ⟨(Finset.mem_filter.1 hb).1, hbl⟩, hne⟩,
        Finset.mem_filter.2 ⟨hc, z.1, ha, z.2.1, hb, hne, hal, hbl, hcl, hac, hbc⟩⟩, rfl⟩⟩
  have hcount : corners.card ≤ ∑ l ∈ L, 12 * (R l).card := by
    refine (Finset.card_le_card hsub).trans (Finset.card_biUnion_le.trans
      (Finset.sum_le_sum fun l hl => Finset.card_image_le.trans ?_))
    rw [Finset.card_product, Finset.offDiag_card, hF4 l hl]
  have hLS : L.card ≤ S.card ^ 2 := by
    have hsubL : L ⊆ S.offDiag.image (fun pq =>
        ((pq.2.2 - pq.1.2) / (pq.2.1 - pq.1.1),
          pq.1.2 - (pq.2.2 - pq.1.2) / (pq.2.1 - pq.1.1) * pq.1.1)) := by
      intro l hl
      have h1 : 1 < (F l).card := by rw [hF4 l hl]; norm_num
      obtain ⟨p, hp, q, hq, hpq⟩ := Finset.one_lt_card.1 h1
      obtain ⟨hpS, hpl⟩ := Finset.mem_filter.1 hp
      obtain ⟨hqS, hql⟩ := Finset.mem_filter.1 hq
      dsimp only [onL] at hpl hql
      have hx : q.1 - p.1 ≠ 0 := sub_ne_zero.mpr fun h =>
        hpq (Prod.ext h.symm (by rw [hpl, hql, h]))
      refine Finset.mem_image.2 ⟨(p, q), Finset.mem_offDiag.2 ⟨hpS, hqS, hpq⟩, ?_⟩
      have hm : (q.2 - p.2) / (q.1 - p.1) = l.1 := by
        rw [div_eq_iff hx, hpl, hql]
        ring
      dsimp only
      rw [hm, hpl, add_sub_cancel_left]
    exact (Finset.card_le_card hsubL).trans (Finset.card_image_le.trans
      (by rw [Finset.offDiag_card, sq]; exact Nat.sub_le _ _))
  have hcountR : (corners.card : ℝ) ≤ ∑ l ∈ L, 12 * ((R l).card : ℝ) := by
    exact_mod_cast hcount
  rw [← Finset.sum_filter_add_sum_filter_not L
    (fun l => α * (S.card : ℝ) ≤ ((R l).card : ℝ))] at hcountR
  refine hcountR.trans ?_
  rw [add_comm (12 * α * _)]
  apply add_le_add
  · calc
      _ ≤ ∑ _ ∈ richBases, 12 * (S.card : ℝ) := by
        apply Finset.sum_le_sum
        intro l _
        have h : (R l).card ≤ S.card :=
          (Finset.card_filter_le _ _).trans (Finset.card_filter_le _ _)
        exact mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by norm_num)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]; ring
  · calc
      _ ≤ ∑ _ ∈ L.filter (fun l => ¬ α * (S.card : ℝ) ≤ ((R l).card : ℝ)),
          12 * (α * S.card) := Finset.sum_le_sum fun l hl =>
            mul_le_mul_of_nonneg_left (le_of_not_ge (Finset.mem_filter.1 hl).2) (by norm_num)
      _ = _ := by rw [Finset.sum_const, nsmul_eq_mul]
      _ ≤ ((S.card : ℝ) ^ 2) * (12 * (α * S.card)) :=
        mul_le_mul_of_nonneg_right
          (by exact_mod_cast (Finset.card_filter_le _ _).trans hLS) (by positivity)
      _ = _ := by ring
