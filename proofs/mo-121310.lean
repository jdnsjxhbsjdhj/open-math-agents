import OMAStatements.S_mo_121310

theorem OMA.solution : type_of% @OMA.S_mo_121310.main := by
  intro X Z h m low
  constructor
  · intro small
    choose x hx using fun n => small n (1 / ((n : ℝ) + 1)) (by positivity)
    have lim : Filter.Tendsto (fun n => h (x n)) Filter.atTop (nhds m) := by
      have up := tendsto_const_nhds (x := m) |>.add
        (tendsto_one_div_add_atTop_nhds_zero_nat)
      rw [add_zero] at up
      exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds up
        (fun n => low _) (fun n => (hx n).2.le)
    refine ⟨x, fun i => ?_, lim, ?_⟩
    · filter_upwards [Filter.eventually_ge_atTop i] with n hn
      exact (hx n).1 i hn
    · rintro ⟨δ, hd, gap⟩
      filter_upwards [lim.eventually (gt_mem_nhds (lt_add_of_pos_right m hd))] with n hn
      exact (gap _).resolve_right (not_le.mpr hn)
  · rintro ⟨x, avoid, lim, _⟩ n ε he
    have ev : ∀ᶠ k in Filter.atTop, ∀ i ∈ Finset.range (n+1), x k ∉ Z i :=
      (Finset.eventually_all _).mpr fun i _ => avoid i
    obtain ⟨k, hk, hl⟩ := (ev.and (lim.eventually
      (gt_mem_nhds (lt_add_of_pos_right m he)))).exists
    exact ⟨x k, fun i hi => hk i (Finset.mem_range.mpr (by omega)), hl⟩
