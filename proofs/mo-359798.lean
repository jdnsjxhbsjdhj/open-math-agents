import OMAStatements.S_mo_359798

open OMA.S_mo_359798 in
theorem OMA.solution : type_of% @OMA.S_mo_359798.main := by
  intro m m₁ m₂ S₁ S₂ a b hab hd hm hc
  have ho : IsOpen upperHalfPlane := isOpen_lt continuous_const Complex.continuous_im
  have hz : (⟨(a + b) / 2, 1⟩ : ℂ) ∈ upperHalfPlane ∩ Complex.re ⁻¹' Set.Ioo a b :=
    ⟨by simp [upperHalfPlane], (⟨by linarith, by linarith⟩ : a < (a + b) / 2 ∧ (a + b) / 2 < b)⟩
  refine (hm.analyticOnNhd ho).eqOn_zero_of_preconnected_of_eventuallyEq_zero
    (convex_halfSpace_im_gt 0).isPreconnected hz.1 ?_
  filter_upwards [(ho.inter (isOpen_Ioo.preimage Complex.continuous_re)).mem_nhds hz] with z h
  have := Set.disjoint_left.1 hd h.2
  simp only [Set.mem_union, not_or] at this
  simp [hc z h.1, Set.indicator, this]
