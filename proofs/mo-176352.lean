import OMAStatements.S_mo_176352

open Filter MeasureTheory
open scoped Topology ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_176352.main := by
  intro Ω E _ _ μ _ u lam h
  constructor
  · intro hlam
    have hu : ∀ᵐ ω ∂μ, Tendsto (fun t : ℝ => u t ω) atTop (𝓝 0) := by
      filter_upwards [h] with ω hω
      rw [tendsto_zero_iff_norm_tendsto_zero]
      have he : Tendsto (fun t : ℝ => Real.exp ((lam / 2) * t)) atTop (𝓝 0) :=
        Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg (by linarith))
      refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ he
      filter_upwards [eventually_gt_atTop (0 : ℝ),
        hω.2.eventually (gt_mem_nhds (show lam < lam / 2 by linarith))] with t ht hlog
      change Real.log ‖u t ω‖ / t < lam / 2 at hlog
      have hle := (div_lt_iff₀ ht).mp hlog
      simpa only [Real.exp_log (hω.1 t ht.le)] using (Real.exp_lt_exp.mpr hle).le
    refine ⟨hu, ?_⟩
    intro f C hf hC hm
    have hi : Tendsto (fun t : ℝ => ∫ ω, f (u t ω) ∂μ) atTop
        (𝓝 (∫ _ : Ω, f 0 ∂μ)) := by
      refine tendsto_integral_filter_of_dominated_convergence (fun _ => C)
        (Eventually.of_forall hm) ?_ (integrable_const C) ?_
      · exact Eventually.of_forall fun t => Eventually.of_forall fun ω => hC (u t ω)
      · filter_upwards [hu] with ω hω
        exact (hf.continuousAt (x := 0)).tendsto.comp hω
    simpa using hi
  · intro htight
    by_contra! hlam
    obtain ⟨M, hM⟩ := htight (1 / 2) (by norm_num)
    have hlarge : ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, M < ‖u (n : ℝ) ω‖ := by
      filter_upwards [h] with ω hω
      have he : Tendsto (fun t : ℝ => Real.exp ((lam / 2) * t)) atTop atTop :=
        Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop (by linarith))
      have hreal : ∀ᶠ t : ℝ in atTop, M < ‖u t ω‖ := by
        filter_upwards [eventually_gt_atTop (0 : ℝ), he.eventually_gt_atTop M,
          hω.2.eventually (lt_mem_nhds (show lam / 2 < lam by linarith))] with t ht hMt hlog
        change lam / 2 < Real.log ‖u t ω‖ / t at hlog
        have hle := (lt_div_iff₀ ht).mp hlog
        have hExp := Real.exp_lt_exp.mpr hle
        rw [Real.exp_log (hω.1 t ht.le)] at hExp
        exact hMt.trans hExp
      exact (tendsto_natCast_atTop_atTop (R := ℝ)).eventually hreal
    let s (n : ℕ) : Set Ω := {ω | ∀ m : ℕ, n ≤ m → M < ‖u (m : ℝ) ω‖}
    have hs : Monotone s := fun i j hij ω hw m hjm => hw m (hij.trans hjm)
    have hbound (n : ℕ) : μ (s n) ≤ 1 / 2 :=
      (measure_mono (show s n ⊆ {ω : Ω | M < ‖u (n : ℝ) ω‖} from
        fun ω hw => hw n le_rfl)).trans (hM n (Nat.cast_nonneg n))
    have hfull : μ (⋃ n, s n) = 1 := by
      calc
        μ (⋃ n, s n) = μ Set.univ := by
          apply measure_congr
          filter_upwards [hlarge] with ω hw
          obtain ⟨n, hn⟩ := eventually_atTop.1 hw
          have hmem : ω ∈ ⋃ n, s n := Set.mem_iUnion.2 ⟨n, hn⟩
          apply propext
          change (ω ∈ ⋃ n, s n) ↔ ω ∈ Set.univ
          simp [hmem]
        _ = 1 := measure_univ
    have hhalf : μ (⋃ n, s n) ≤ 1 / 2 :=
      le_of_tendsto (tendsto_measure_iUnion_atTop hs) (Eventually.of_forall hbound)
    rw [hfull] at hhalf
    norm_num at hhalf
