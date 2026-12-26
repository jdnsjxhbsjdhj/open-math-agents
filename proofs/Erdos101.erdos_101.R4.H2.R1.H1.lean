import OMAReductions.R_Erdos101_erdos_101_R4_H2_R1

open EuclideanGeometry Finset
open scoped Classical

theorem OMA.solution : OMA.R_Erdos101_erdos_101_R4_H2_R1.H1 := by
  intro η hη
  let e : ℝ := min η 1
  have he : 0 < e := lt_min hη one_pos
  have heη : e ≤ η := min_le_left _ _
  have he1 : e ≤ 1 := min_le_right _ _
  refine ⟨e ^ 3 / 2, by positivity, ⌈2 / e⌉₊, ?_⟩
  intro V V0 _ V2 _ hN _ h0 _ _ _ _ _ _ _ _ _ _ _ hc2 _ Q hQ hi hd
  have hn2 : 2 ≤ e * (V.card : ℝ) := by
    rw [mul_comm, ← div_le_iff₀ he]
    exact (Nat.le_ceil _).trans (by exact_mod_cast hN)
  have hn : 0 < (V.card : ℝ) := by nlinarith
  have hm := mul_le_mul_of_nonneg_right heη hn.le
  have h2 := hm.trans hc2
  let B w := (Q.filter fun q => q.2.2.1 = w).image Prod.fst
  have hs w : B w ⊆ V0 := fun x hx => by
    obtain ⟨q, hq, rfl⟩ := mem_image.mp hx
    exact (hQ q (mem_filter.mp hq).1).1
  have hc w : (B w).card = (Q.filter fun q => q.2.2.1 = w).card :=
    card_image_of_injOn fun q hq r hr h =>
      hi q (mem_filter.mp hq).1 r (mem_filter.mp hr).1 h ((mem_filter.mp hq).2.trans (mem_filter.mp hr).2.symm)
  let R (w : ℝ²) (p : ℝ² × ℝ²) := p.1 ∈ B w ∧ p.2 ∈ B w
  have hr w (hw : w ∈ V2) : (e * V.card) ^ 2 / 2 ≤ ((V0.offDiag.bipartiteAbove R w).card : ℝ) := by
    have heq : V0.offDiag.bipartiteAbove R w = (B w).offDiag := by
      ext ⟨a, b⟩
      simp only [bipartiteAbove, mem_filter, mem_offDiag, R]
      exact ⟨fun ⟨⟨_, _, h⟩, ha, hb⟩ => ⟨ha, hb, h⟩, fun ⟨ha, hb, h⟩ => ⟨⟨hs w ha, hs w hb, h⟩, ha, hb⟩⟩
    have hb : e * V.card ≤ ((B w).card : ℝ) := by
      rw [hc]
      exact hm.trans (hd w hw)
    rw [heq, offDiag_card, Nat.cast_sub (Nat.le_mul_self _)]
    push_cast
    nlinarith
  have hne : V0.offDiag.Nonempty := by
    obtain ⟨w, hw⟩ := card_pos.mp (show 0 < V2.card by exact_mod_cast (by linarith : (0 : ℝ) < V2.card))
    exact (card_pos.mp (by exact_mod_cast lt_of_lt_of_le (by positivity : (0 : ℝ) < (e * V.card) ^ 2 / 2) (hr w hw))).mono (filter_subset _ _)
  obtain ⟨⟨u, v⟩, huv, hmax⟩ := exists_max_image V0.offDiag (fun p => (V2.bipartiteBelow R p).card) hne
  let W := V2.bipartiteBelow R (u, v)
  have ha := card_nsmul_le_card_nsmul (R := ℝ) R hr
    (show ∀ p ∈ V0.offDiag, ((V2.bipartiteBelow R p).card : ℝ) ≤ W.card from fun p hp => by exact_mod_cast hmax p hp)
  simp only [nsmul_eq_mul] at ha
  have ho : (V0.offDiag.card : ℝ) ≤ (V.card : ℝ) ^ 2 := by
    have := card_le_card h0
    rw [offDiag_card, sq]
    exact_mod_cast (Nat.sub_le _ _).trans (Nat.mul_le_mul this this)
  obtain ⟨hu, hv, h⟩ := mem_offDiag.mp huv
  refine ⟨u, hu, v, hv, h, W, filter_subset _ _, ?_, fun w hw => ?_⟩
  · apply le_of_mul_le_mul_right _ (pow_pos hn 2)
    nlinarith [mul_le_mul_of_nonneg_right ho (Nat.cast_nonneg W.card), mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ (e * V.card) ^ 2 / 2)]
  obtain ⟨hw2, huw, hvw⟩ := mem_filter.mp hw
  obtain ⟨q, hq, hqu⟩ := mem_image.mp huw
  obtain ⟨r, hr, hrv⟩ := mem_image.mp hvw
  exact ⟨⟨q, (mem_filter.mp hq).1, hqu, (mem_filter.mp hq).2⟩,
    ⟨r, (mem_filter.mp hr).1, hrv, (mem_filter.mp hr).2⟩,
    (mul_le_mul_of_nonneg_right (by nlinarith [sq_nonneg e, mul_pos he he] : e ^ 3 / 2 ≤ e) hn.le).trans
      (hm.trans (hd w hw2))⟩
