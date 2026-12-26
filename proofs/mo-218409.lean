import OMAStatements.S_mo_218409

open OMA.S_mo_218409

theorem OMA.solution : type_of% @OMA.S_mo_218409.main := by
  intro X E _ _ _ x U hU hx
  obtain ⟨s, b, hs, hb, hxs, hzb, hsub⟩ := isOpen_prod_iff.mp hU x 0 hx
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hb 0 hzb
  refine ⟨s ×ˢ Metric.ball 0 r, hs.prod Metric.isOpen_ball, ⟨hxs, Metric.mem_ball_self hr⟩,
    Set.Subset.trans (Set.prod_mono (Set.Subset.refl s) hball) hsub,
    fun p => (p.2.1, (1 - p.1) • p.2.2), by fun_prop, ?_, ?_⟩
  · intro z _
    simp
  · intro t ht z hz
    refine ⟨⟨hz.1, ?_⟩, fun h => by apply Prod.ext <;> simp [h]⟩
    have h : ‖z.2‖ < r := by simpa using hz.2
    change (1 - t) • z.2 ∈ Metric.ball (0 : E) r
    rw [Metric.mem_ball, dist_zero_right, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (sub_nonneg.mpr ht.2)]
    exact lt_of_le_of_lt (mul_le_of_le_one_left (norm_nonneg _) (sub_le_self _ ht.1)) h
