import OMAReductions.R_Erdos1154_erdos_1154_parts_i_R1_H2_R1_H2_R1

open Set MeasureTheory MeasureTheory.Measure Metric Filter
open scoped ENNReal NNReal Topology

theorem OMA.solution : OMA.R_Erdos1154_erdos_1154_parts_i_R1_H2_R1_H2_R1.H1 := by
  intro d E h
  by_cases hd : (d : ℝ) = 0
  · rw [hd] at h
    have he : E = ∅ := by
      by_contra hn
      have hh := one_le_hausdorffMeasure_zero_of_nonempty (nonempty_iff_ne_empty.mpr hn)
      simp [h] at hh
    exact ⟨∅, he.le, isOpen_empty.isGδ, measure_empty⟩
  rw [hausdorffMeasure_apply] at h
  obtain ⟨r, _, hr, ht⟩ := exists_seq_strictAnti_tendsto' (show (0 : ℝ≥0∞) < ∞ from ENNReal.zero_lt_top)
  have covers (n : ℕ) : ∃ U : ℕ → Set ℝ, (∀ i, IsOpen (U i)) ∧ E ⊆ ⋃ i, U i ∧
      (∀ i, ediam (U i) ≤ r n) ∧ (∑' i, ediam (U i) ^ (d : ℝ)) ≤ r n + r n := by
    obtain ⟨a, ha, har⟩ := exists_between (hr n).1
    have hh := (iSup₂_le_iff.mp h.le a ha).trans_lt (hr n).1
    simp only [iInf_lt_iff] at hh
    obtain ⟨t, he, hb, hs⟩ := hh
    have eq (i : ℕ) : (⨆ _ : (t i).Nonempty, ediam (t i) ^ (d : ℝ)) =
        ediam (t i) ^ (d : ℝ) := by
      rcases (t i).eq_empty_or_nonempty with hi | hi
      · simp [hi, ENNReal.zero_rpow_of_pos (lt_of_le_of_ne d.coe_nonneg (Ne.symm hd))]
      · simp [hi]
    simp only [eq] at hs
    obtain ⟨δ, hp, hdlt⟩ := ENNReal.exists_pos_sum_of_countable (hr n).1.ne' ℕ
    have enlarge (i : ℕ) : ∃ V : Set ℝ, IsOpen V ∧ t i ⊆ V ∧ ediam V ≤ r n ∧
        ediam V ^ (d : ℝ) ≤ ediam (t i) ^ (d : ℝ) + δ i := by
      obtain ⟨u, _, hu, hul⟩ := exists_seq_strictAnti_tendsto (0 : ℝ≥0)
      have hl : Tendsto (fun k => ediam (t i) + 2 * (u k : ℝ≥0∞)) atTop
          (𝓝 (ediam (t i))) := by
        simpa using (tendsto_const_nhds (x := ediam (t i))).add
          (show Tendsto (fun k => 2 * (u k : ℝ≥0∞)) atTop (𝓝 0) by
            simp only [two_mul]
            have hl0 := ENNReal.continuous_coe.continuousAt.tendsto.comp hul
            simpa using hl0.add hl0)
      have hf := (ENNReal.le_tsum (f := fun j => ediam (t j) ^ (d : ℝ)) i).trans_lt
        (hs.trans (hr n).2)
      obtain ⟨k, hk, hk'⟩ := ((hl.eventually (gt_mem_nhds ((hb i).trans_lt har))).and
        (((ENNReal.continuous_rpow_const (y := (d : ℝ))).tendsto _ |>.comp hl).eventually
          (gt_mem_nhds (ENNReal.lt_add_right hf.ne (ENNReal.coe_pos.mpr (hp i)).ne')))).exists
      have b := ediam_thickening_le (s := t i) (u k)
      exact ⟨_, isOpen_thickening, self_subset_thickening (hu k) _, b.trans hk.le,
        (ENNReal.rpow_le_rpow b d.coe_nonneg).trans hk'.le⟩
    choose U ho hu hb' hc using enlarge
    refine ⟨U, ho, he.trans (iUnion_mono hu), hb', (ENNReal.tsum_le_tsum hc).trans ?_⟩
    rw [ENNReal.tsum_add]
    exact add_le_add hs.le hdlt.le
  choose U ho he hb hc using covers
  refine ⟨⋂ n, ⋃ i, U n i, subset_iInter he,
    IsGδ.iInter_of_isOpen fun n => isOpen_iUnion (ho n), le_zero_iff.mp ?_⟩
  refine (hausdorffMeasure_le_liminf_tsum _ _ r ht U (Eventually.of_forall hb)
    (Eventually.of_forall fun n => iInter_subset _ n)).trans ?_
  have ht' : Tendsto (fun n => r n + r n) atTop (𝓝 0) := by simpa using ht.add ht
  exact (liminf_le_liminf (Eventually.of_forall hc)).trans ht'.liminf_eq.le
