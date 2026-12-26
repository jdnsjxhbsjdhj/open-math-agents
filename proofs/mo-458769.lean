import OMAStatements.S_mo_458769

open MeasureTheory ProbabilityTheory Filter Topology

open OMA.S_mo_458769

instance : IsProbabilityMeasure γ := by unfold γ; infer_instance

theorem p_lt (M : ℝ) : gaussianReal 0 1 (Set.Icc (-M) M) < 1 := by
  refine lt_of_le_of_ne prob_le_one (fun h => ?_)
  have hc : gaussianReal 0 1 (Set.Icc (-M) M)ᶜ = 0 :=
    (prob_compl_eq_zero_iff measurableSet_Icc).2 h
  have hv := (gaussianReal_absolutelyContinuous' 0 (one_ne_zero)) hc
  have hsub : Set.Ioi M ⊆ (Set.Icc (-M) M)ᶜ := by
    intro x hx hmem
    exact absurd hmem.2 (not_le.2 hx)
  have := measure_mono_null hsub hv
  rw [Real.volume_Ioi] at this
  exact ENNReal.top_ne_zero this

theorem tail (M : ℝ) (N : ℕ) : γ {x | ∀ n, N ≤ n → |x n| ≤ M} = 0 := by
  have h : ∀ k : ℕ, γ {x | ∀ n, N ≤ n → |x n| ≤ M}
      ≤ (gaussianReal 0 1 (Set.Icc (-M) M)) ^ k := by
    intro k
    have hsub : {x : ℕ → ℝ | ∀ n, N ≤ n → |x n| ≤ M}
        ⊆ Set.pi (Finset.Ico N (N+k) : Set ℕ) (fun _ => Set.Icc (-M) M) := by
      intro x hx n hn
      rw [Finset.coe_Ico] at hn
      exact abs_le.1 (hx n hn.1)
    refine (measure_mono hsub).trans (le_of_eq ?_)
    unfold γ
    rw [Measure.infinitePi_pi _ (fun _ _ => measurableSet_Icc), Finset.prod_const,
      Nat.card_Ico, Nat.add_sub_cancel_left]
  have ht := ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one (p_lt M)
  exact le_antisymm (ge_of_tendsto' ht h) bot_le

theorem bdd : γ {x | ∃ M : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → |x n| ≤ M} = 0 := by
  have hsub : {x : ℕ → ℝ | ∃ M : ℝ, ∃ N : ℕ, ∀ n, N ≤ n → |x n| ≤ M}
      ⊆ ⋃ M : ℕ, ⋃ N : ℕ, {x | ∀ n, N ≤ n → |x n| ≤ (M:ℝ)} := by
    rintro x ⟨M, N, h⟩
    obtain ⟨K, hK⟩ := exists_nat_ge M
    simp only [Set.mem_iUnion]
    exact ⟨K, N, fun n hn => (h n hn).trans hK⟩
  exact measure_mono_null hsub
    (measure_iUnion_null fun M => measure_iUnion_null fun N => tail _ _)

theorem tz : γ {x | Tendsto x atTop (𝓝 0)} = 0 := by
  refine measure_mono_null ?_ bdd
  intro x hx
  have := (Metric.tendsto_atTop.1 hx) 1 one_pos
  obtain ⟨N, hN⟩ := this
  refine ⟨1, N, fun n hn => ?_⟩
  have := hN n hn
  rw [Real.dist_eq, sub_zero] at this
  exact this.le


theorem OMA.solution : type_of% @OMA.S_mo_458769.main := by
  refine ⟨measure_univ, bdd, tz, ?_, ?_, ?_⟩
  · refine measure_mono_null ?_ tz
    intro x hx
    have h := (Summable.tendsto_atTop_zero hx).sqrt
    rw [Real.sqrt_zero] at h
    simp only [Real.sqrt_sq_eq_abs] at h
    exact (tendsto_zero_iff_abs_tendsto_zero x).2 h
  · refine measure_mono_null ?_ bdd
    intro x hx
    obtain ⟨C, hC⟩ := hx 0
    exact ⟨C, 0, fun n _ => by simpa using hC n⟩
  · refine measure_mono_null ?_ bdd
    rintro x ⟨N, h⟩
    exact ⟨0, N, fun n hn => by rw [h n hn, abs_zero]⟩
