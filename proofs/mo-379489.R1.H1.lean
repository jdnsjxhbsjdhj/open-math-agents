import OMAReductions.R_mo_379489_R1
import Mathlib

open MeasureTheory Filter Topology
open scoped ENNReal

theorem OMA.solution : OMA.R_mo_379489_R1.H1 := by
  intro n hn c hc
  set μ : Measure (OMA.S_mo_379489.Direction n) :=
    (volume : Measure (OMA.S_mo_379489.Space n)).toSphere
  have : Nontrivial (OMA.S_mo_379489.Space n) := by
    have h0 : 0 < n := by omega
    have : Nonempty (Fin n) := ⟨⟨0, h0⟩⟩
    infer_instance
  have hμ_ne_zero : μ ≠ 0 :=
    Measure.toSphere_ne_zero (volume : Measure (OMA.S_mo_379489.Space n))
  have hμ_pos : 0 < μ Set.univ :=
    pos_iff_ne_zero.mpr (mt Measure.measure_univ_eq_zero.mp hμ_ne_zero)
  have hμ_ne_top : μ Set.univ ≠ ∞ := measure_ne_top μ Set.univ
  have hμ_real_pos : 0 < (μ Set.univ).toReal := ENNReal.toReal_pos hμ_pos.ne' hμ_ne_top
  set g := hc.aestronglyMeasurable.mk c
  have hg_sm : StronglyMeasurable g := hc.aestronglyMeasurable.stronglyMeasurable_mk
  have hcg : c =ᵐ[μ] g := hc.aestronglyMeasurable.ae_eq_mk
  have hg_memLp : MemLp g 1 μ := (memLp_one_iff_integrable.mpr hc).ae_eq hcg
  have happrox : ∀ k : ℕ, ∃ f : OMA.S_mo_379489.Direction n → OMA.S_mo_379489.Space n,
      Continuous f ∧ eLpNorm (g - f) 1 μ ≤ ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
    intro k
    have hpos : (0 : ℝ≥0∞) < ENNReal.ofReal (1 / ((k : ℝ) + 1)) := by
      rw [ENNReal.ofReal_pos]
      positivity
    obtain ⟨f, hf_norm, -⟩ :=
      hg_memLp.exists_boundedContinuous_eLpNorm_sub_le (by norm_num : (1 : ℝ≥0∞) ≠ ∞) hpos.ne'
    exact ⟨f, f.continuous, hf_norm⟩
  choose f hf_cont hf_norm using happrox
  have h_eLp_zero : Tendsto (fun k => eLpNorm (f k - g) 1 μ) atTop (𝓝 0) := by
    have h0 : Tendsto (fun k : ℕ => ENNReal.ofReal (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      rw [← ENNReal.ofReal_zero]
      exact ENNReal.tendsto_ofReal tendsto_one_div_add_atTop_nhds_zero_nat
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h0 (fun _ => zero_le) (fun k => ?_)
    have heq : f k - g = -(g - f k) := by ext x; simp [sub_eq_add_neg, add_comm]
    rw [heq, eLpNorm_neg]
    exact hf_norm k
  have h_in_meas : TendstoInMeasure μ f atTop g :=
    tendstoInMeasure_of_tendsto_eLpNorm (by norm_num : (1 : ℝ≥0∞) ≠ 0)
      (fun k => (hf_cont k).aestronglyMeasurable) hg_sm.aestronglyMeasurable h_eLp_zero
  obtain ⟨φ, -, hφ_ae⟩ := h_in_meas.exists_seq_tendsto_ae
  set ε : ℝ := (μ Set.univ).toReal / 2
  have hε_pos : 0 < ε := by positivity
  obtain ⟨t, ht_meas, ht_le, hunif⟩ :=
    tendstoUniformlyOn_of_ae_tendsto' (fun k => (hf_cont (φ k)).stronglyMeasurable) hg_sm hφ_ae hε_pos
  obtain ⟨N, hN_sub, hN_meas, hN_zero⟩ := exists_measurable_superset_of_null (ae_iff.mp hcg)
  set A : Set (OMA.S_mo_379489.Direction n) := (t ∪ N)ᶜ
  have hA_meas : MeasurableSet A := (ht_meas.union hN_meas).compl
  have hμ_tN : μ (t ∪ N) ≤ ENNReal.ofReal ε := by
    calc μ (t ∪ N) ≤ μ t + μ N := measure_union_le t N
      _ = μ t := by rw [hN_zero, add_zero]
      _ ≤ ENNReal.ofReal ε := ht_le
  have hε_lt : ENNReal.ofReal ε < μ Set.univ := by
    rw [← ENNReal.ofReal_toReal hμ_ne_top]
    exact (ENNReal.ofReal_lt_ofReal_iff hμ_real_pos).mpr (half_lt_self hμ_real_pos)
  have hμA_pos : 0 < μ A := by
    have hsplit : μ A + μ (t ∪ N) = μ Set.univ := by
      rw [add_comm, measure_add_measure_compl (ht_meas.union hN_meas)]
    by_contra h0
    push Not at h0
    have hA0 : μ A = 0 := le_antisymm h0 zero_le
    rw [hA0, zero_add] at hsplit
    exact (hμ_tN.trans_lt hε_lt).ne hsplit
  have hδ_pos : (0 : ℝ≥0∞) < μ A / 2 := ENNReal.half_pos hμA_pos.ne'
  obtain ⟨E, hEA, hE_compact, hE_diff⟩ :=
    hA_meas.exists_isCompact_sdiff_lt (measure_ne_top μ A) hδ_pos.ne'
  have hE_pos : 0 < μ E := by
    by_contra h0
    push Not at h0
    have hE0 : μ E = 0 := le_antisymm h0 zero_le
    have hle : μ A ≤ μ (A \ E) + μ E := by
      calc μ A ≤ μ ((A \ E) ∪ E) := measure_mono (fun x hx => by by_cases h : x ∈ E <;> simp [hx, h])
        _ ≤ μ (A \ E) + μ E := measure_union_le _ _
    rw [hE0, add_zero] at hle
    have hlt : μ A < μ A / 2 := hle.trans_lt hE_diff
    exact (lt_of_lt_of_le hlt ENNReal.half_le_self).false
  have hg_contE : ContinuousOn g E :=
    (hunif.mono (hEA.trans (fun x hx hxt => hx (Or.inl hxt)))).continuousOn
      (Eventually.of_forall (fun k => (hf_cont (φ k)).continuousOn)).frequently
  have hc_contE : ContinuousOn c E := by
    refine hg_contE.congr fun x hx => ?_
    have hxN : x ∉ N := fun h => hEA hx (Or.inr h)
    by_contra hne
    exact hxN (hN_sub hne)
  exact ⟨E, hE_compact, hE_pos, hc_contE⟩
