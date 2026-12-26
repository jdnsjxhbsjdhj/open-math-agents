import OMAStatements.S_mo_407489

open OMA.S_mo_407489
open Filter MeasureTheory
open scoped Topology BigOperators

theorem OMA.solution : type_of% @OMA.S_mo_407489.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro f s0 r s hf
    have ha : HasDerivAt (fun x : ℝ => s0 + r * x) r s := by
      simpa using ((hasDerivAt_id s).const_mul r).const_add s0
    exact ⟨by simpa [Function.comp_def, mul_comm] using (hf.hasDerivAt.comp s ha).deriv,
      fun hr => by rw [mul_inv_cancel₀ (ne_of_gt hr), one_pow]⟩
  · intro g s0 r a b hr hg
    rw [intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_comp_mul_left (fun x => g (s0 + x)) hr]
    rw [intervalIntegral.integral_comp_add_left]
    simp only [smul_eq_mul, ← mul_assoc, mul_inv_cancel₀ hr, one_mul]
  · intro t_seq r_seq t0 h0 h1 ht hr hp t
    have h : Tendsto (fun n => t_seq n + r_seq n * t) atTop (𝓝 t0) := by
      simpa using ht.add (hr.mul_const t)
    filter_upwards [h.eventually (eventually_gt_nhds h0),
      h.eventually (eventually_lt_nhds h1)] with n hn hn'
    exact ⟨hn.le, hn'.le⟩
  · intro t_seq r_seq c hp ht hr hc
    constructor
    · intro t hct
      have ht' : Tendsto (fun n => t_seq n + r_seq n * t) atTop (𝓝 0) := by
        simpa using ht.add (hr.mul_const t)
      filter_upwards [hc.eventually (eventually_gt_nhds (show -t < c by linarith)),
        ht'.eventually (eventually_lt_nhds (show (0 : ℝ) < 1 by norm_num))] with n hn hn'
      have hn'' := (lt_div_iff₀ (hp n)).mp hn
      exact ⟨by linarith, hn'.le⟩
    · intro t hct
      filter_upwards [hc.eventually (eventually_lt_nhds (show c < -t by linarith))] with n hn
      have hn' := (div_lt_iff₀ (hp n)).mp hn
      linarith
  · intro e E0 M hM he hi hb
    let I (k : ℕ) := ∫ x in (k : ℝ)..((k + 1 : ℕ) : ℝ), e x
    have hs (N : ℕ) :
        (∑ k ∈ Finset.range N, I k) = (∫ x in (0 : ℝ)..(N : ℝ), e x) ∧
          IntervalIntegrable e volume (0 : ℝ) (N : ℝ) := by
      induction N with
      | zero => simp
      | succ N ih =>
        refine ⟨?_, ih.2.trans (hi N)⟩
        rw [Finset.sum_range_succ, ih.1]
        exact intervalIntegral.integral_add_adjacent_intervals ih.2 (hi N)
    by_contra! hn
    have hx : (∑ k ∈ Finset.range M, E0 / (M : ℝ)) < ∑ k ∈ Finset.range M, I k := by
      apply Finset.sum_lt_sum
      · intro k hk
        exact (hn k (Finset.mem_range.mp hk)).le
      · exact ⟨0, Finset.mem_range.mpr hM, hn 0 hM⟩
    rw [(hs M).1] at hx
    have hMn : (M : ℝ) ≠ 0 := by exact_mod_cast (ne_of_gt hM)
    simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hx
    rw [mul_div_cancel₀ _ hMn] at hx
    exact (not_lt_of_ge (hb M)) hx
