import OMAStatements.S_mo_297890

open OMA.S_mo_297890
open Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_297890.main := by
  refine ⟨fun a t => ?_, fun e he hlim a => ⟨?_, ?_⟩⟩
  · show HasDerivAt (fun t => a * t) a t
    simpa using (hasDerivAt_id t).const_mul a
  · intro u hu c hc
    by_cases ha : |a| ≤ 1
    · have hc' : c < a ^ 2 := by
        have h0 := hc
        simp only [cost, path, mul_one, add_zero, ha, if_true] at h0
        exact_mod_cast h0
      have h2 : Tendsto (fun n => u n ^ 2) atTop (𝓝 (a ^ 2)) := hu.pow 2
      filter_upwards [h2.eventually (lt_mem_nhds hc')] with n hn
      unfold cost
      split_ifs
      · exact_mod_cast hn
      · exact WithTop.coe_lt_top c
    · rw [not_le] at ha
      have h1 : Tendsto (fun n => |u n| - e n) atTop (𝓝 (|a| - 0)) :=
        ((continuous_abs.tendsto a).comp hu).sub hlim
      rw [sub_zero] at h1
      filter_upwards [h1.eventually (lt_mem_nhds ha)] with n hn
      have h3 : ¬ |path (u n) 1| ≤ 1 + e n := by
        simp only [path, mul_one]
        linarith
      simp [cost, h3]
  · refine ⟨fun _ => a, tendsto_const_nhds, ?_⟩
    by_cases ha : |a| ≤ 1
    · filter_upwards with n
      have h2 : |path a 1| ≤ 1 + e n := by
        simp only [path, mul_one]
        linarith [he n]
      have h3 : |path a 1| ≤ 1 + 0 := by
        simp only [path, mul_one]
        linarith
      simp only [cost, h2, h3, if_true]
    · rw [not_le] at ha
      have h4 : ∀ᶠ n in atTop, e n < |a| - 1 := hlim.eventually (gt_mem_nhds (by linarith))
      filter_upwards [h4] with n hn
      have h2 : ¬ |path a 1| ≤ 1 + e n := by
        simp only [path, mul_one]
        linarith
      have h3 : ¬ |path a 1| ≤ 1 + 0 := by
        simp only [path, mul_one]
        linarith
      simp only [cost, h2, h3, if_false]
