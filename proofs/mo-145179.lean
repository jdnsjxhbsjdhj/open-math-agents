import OMAStatements.S_mo_145179
open MeasureTheory Set Filter Manifold Bundle OMA.S_mo_145179
open scoped ENNReal ContDiff Topology

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_145179.main) := by
  intro h
  specialize h ℝ ℝ
  have hv : dvol ℝ ℝ = volume := by
    simp [dvol, Real.volume_ball, hausdorffMeasure_real]
    rw [ENNReal.div_self (by norm_num) (by norm_num), one_smul]
  rw [hv] at h
  obtain ⟨i, B, _, good⟩ := h
  obtain ⟨K, hK, f, hf, hge, _⟩ := good.tight 1 zero_lt_one
  have hc : MemLp (fun _ : ℝ => (1 : ℝ)) 2 (volume.restrict Kᶜ) :=
    ((good.subL2 f hf).restrict _).mono' aestronglyMeasurable_const (by
      simpa using hge)
  rw [memLp_const_iff (by norm_num) (by norm_num), Measure.restrict_apply_univ] at hc
  have hfin := hc.resolve_left one_ne_zero
  obtain ⟨b, hb⟩ := hK.bddAbove
  have hs : Ioi b ⊆ Kᶜ := fun x hx hmem => (not_lt_of_ge (hb hmem)) hx
  have hlt := lt_of_le_of_lt (measure_mono hs) hfin
  rw [Real.volume_Ioi] at hlt
  exact lt_irrefl _ hlt
