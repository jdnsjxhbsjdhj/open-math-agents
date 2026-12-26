import OMAReductions.R_arxiv_2010_14320_R1
import Mathlib
section
open MeasureTheory Filter Finset Metric
open scoped ENNReal Topology

theorem OMA.solution : OMA.R_arxiv_2010_14320_R1.H3 := by
  classical
  intro μ hμ c mc δ hδ
  let P := Measure.infinitePi (fun _ : ℕ => μ)
  let T := fun n (z : ℕ → ℂ) =>
    (range n).filter fun i => dist (z i) (c n i (Function.update z i 0)) < (n+1:ℝ)⁻¹
  let A := fun n : ℕ => {z : ℕ → ℂ | δ*n ≤ ((T n z).image z).card}
  show Tendsto (fun n => P (A n)) _ _
  rw [← ENNReal.tendsto_toReal_zero_iff (fun n => measure_ne_top P (A n)), Metric.tendsto_nhds]
  intro ε hε
  have h0 := (ENNReal.ofReal_pos.mpr (by positivity : 0 < ε*δ/4)).ne'
  obtain ⟨K, _, hk, hm⟩ := MeasurableSet.univ.exists_isCompact_sdiff_lt (measure_ne_top μ _) h0
  choose U hu ho _ hU using fun x : ℂ =>
    (measurableSet_singleton x).exists_isOpen_sdiff_lt (measure_ne_top μ _) h0
  obtain ⟨S, hS⟩ := hk.elim_finite_subcover U ho fun x _ => Set.mem_iUnion.2 ⟨x, hu x rfl⟩
  obtain ⟨d, hd, hb⟩ := lebesgue_number_lemma_of_metric hk (fun j : ↥S => ho j)
    fun x hx => by simpa using hS hx
  have hc (x : ℂ) : μ (ball x (d/2) \ S) ≤ ENNReal.ofReal (ε*δ/4) := by
    by_cases h : ∃ y ∈ K, dist x y < d/2
    · obtain ⟨y, hy, h⟩ := h
      obtain ⟨j, hj⟩ := hb y hy
      exact le_trans (measure_mono (Set.sdiff_subset_sdiff
        ((ball_subset_ball' (by linarith)).trans hj) (Set.singleton_subset_iff.2 j.2))) (hU j).le
    · refine le_trans (measure_mono fun u h' => ?_) hm.le
      exact ⟨trivial, fun hu => h ⟨u, hu, mem_ball'.1 h'.1⟩⟩
  filter_upwards [(tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).eventually_lt_const
    (half_pos hd), (tendsto_natCast_atTop_atTop.const_mul_atTop hδ).eventually_gt_atTop
    (2*S.card)] with n hn hs
  rw [one_div] at hn
  have np : 0 < δ*n := lt_of_le_of_lt (by positivity) hs
  let E := fun i : ℕ => {z : ℕ → ℂ |
    dist (z i) (c n i (Function.update z i 0)) < (n+1:ℝ)⁻¹ ∧ z i ∉ S}
  let Y := fun z : ℕ → ℂ => ∑ i ∈ range n, (E i).indicator (1 : (ℕ → ℂ) → ℝ) z
  have sub : A n ⊆ {z | δ*n/2 ≤ Y z} := fun z hz => by
    let V := (range n).filter fun i => z ∈ E i
    have hu : (T n z).image z ⊆ S ∪ V.image z := image_subset_iff.2 fun i hi =>
      mem_union.2 (or_iff_not_imp_left.2 fun h =>
        mem_image_of_mem z (mem_filter.2 ((mem_filter.1 hi).imp_right (⟨·, h⟩))))
    have hh : (((T n z).image z).card : ℝ) ≤ S.card + V.card := by
      exact_mod_cast (card_le_card hu).trans ((card_union_le _ _).trans
        (Nat.add_le_add_left card_image_le _))
    have he : Y z = V.card := by simp [Y, V, sum_indicator_eq_sum_filter]
    show δ*n/2 ≤ Y z
    linarith [hz.out]
  have me (i) : MeasurableSet (E i) :=
    (measurableSet_lt ((measurable_pi_apply i).dist ((mc n i).comp measurable_update_left))
      measurable_const).inter (S.measurableSet.compl.preimage (measurable_pi_apply i))
  have small (i : ℕ) : P.real (E i) ≤ ε*δ/4 := by
    have hp : MeasurePreserving (fun p : (ℕ → ℂ) × ℂ => Function.update p.1 i p.2)
        (P.prod μ) P := by
      refine ⟨by fun_prop, Measure.eq_infinitePi _ fun s t ht => ?_⟩
      rw [Measure.map_apply (by fun_prop) (.pi s.countable_toSet fun j _ => ht j),
        show _ ⁻¹' _ = Set.pi ↑(s.erase i) t ×ˢ (if i ∈ s then t i else .univ) from ?_,
        Measure.prod_prod, Measure.infinitePi_pi _ fun j _ => ht j]
      · split
        · exact prod_erase_mul _ _ ‹_›
        · simp [erase_eq_of_notMem ‹_›]
      refine Set.ext fun p => ⟨fun h => ⟨fun j hj => ?_, ?_⟩, fun h j hj => ?_⟩
      · simpa [Function.update_of_ne (mem_erase.1 hj).1] using h j (mem_erase.1 hj).2
      · split
        · simpa using h i ‹_›
        · trivial
      · obtain rfl | hne := eq_or_ne j i
        · simpa [mem_coe.1 hj] using h.2
        · simpa [Function.update_of_ne hne] using h.1 j (mem_erase.2 ⟨hne, hj⟩)
    refine ENNReal.toReal_le_of_le_ofReal (by positivity) ?_
    rw [← hp.measure_preimage (me i).nullMeasurableSet, Measure.prod_apply (hp.measurable (me i))]
    refine (lintegral_mono fun z => (measure_mono fun u hu => ?_).trans
      (hc (c n i (Function.update z i 0)))).trans (by simp [P])
    simp [E] at hu
    exact ⟨hu.1.trans hn, hu.2⟩
  have integ (i : ℕ) : Integrable ((E i).indicator (1 : (ℕ → ℂ) → ℝ)) P :=
    (integrable_const (1:ℝ)).indicator (me i)
  have hi : Integrable Y P := integrable_finsetSum _ fun i _ => integ i
  have key : ∫ z, Y z ∂P ≤ n * (ε*δ/4) := by
    simp only [Y, integral_finsetSum _ fun i _ => integ i, integral_indicator_one (me _)]
    simpa using sum_le_sum fun i (_ : i ∈ range n) => small i
  have hlim := mul_meas_ge_le_integral_of_nonneg (f := Y) (ae_of_all _ fun z =>
    sum_nonneg fun i _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _) hi (δ*n/2)
  rw [Real.dist_0_eq_abs, abs_of_nonneg ENNReal.toReal_nonneg]
  exact (measureReal_mono sub).trans_lt (by nlinarith [mul_pos hε np])
end
