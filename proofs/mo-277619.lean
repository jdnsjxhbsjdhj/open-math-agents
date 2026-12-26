import OMAStatements.S_mo_277619

open Filter Topology
theorem OMA.solution : type_of% @OMA.S_mo_277619.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro K A B C _ _ _ _ _ _ _ _ _ _ f g hf hg hfg
    have hdim := LinearMap.finrank_range_add_finrank_ker g
    rw [LinearMap.range_eq_top.mpr hg, finrank_top, ← hfg,
      LinearMap.finrank_range_of_inj hf, add_comm] at hdim
    exact ⟨hdim.symm, by rw [← hdim]; omega⟩
  · intro f hconst hzero hcont x hx
    have hcl : (0 : ℝ) ∈ closure (Set.Ioo (0 : ℝ) 1) := by
      rw [closure_Ioo (by norm_num : (0 : ℝ) ≠ 1)]
      exact ⟨le_rfl, by norm_num⟩
    have ht : Filter.Tendsto f (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (f 0)) :=
      hcont.continuousWithinAt
    have hn : NeBot (𝓝[Set.Ioo (0 : ℝ) 1] (0 : ℝ)) :=
      mem_closure_iff_nhdsWithin_neBot.mp hcl
    have he : f =ᶠ[𝓝[Set.Ioo (0 : ℝ) 1] 0] (fun _ => f x) :=
      (eventually_mem_nhdsWithin).mono fun y hy =>
        hconst y ⟨hy.1.le, hy.2.le⟩ x hx hy
    have ht' : Filter.Tendsto f (𝓝[Set.Ioo (0 : ℝ) 1] 0) (𝓝 (f x)) :=
      Tendsto.congr' he.symm tendsto_const_nhds
    exact (tendsto_nhds_unique ht' ht).trans hzero
  · refine ⟨fun _ => 1, ?_, 1 / 2, ?_, ?_⟩
    · intros
      rfl
    · constructor <;> norm_num
    · norm_num
