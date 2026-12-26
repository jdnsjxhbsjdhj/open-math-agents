import OMAStatements.S_mo_69276
import Mathlib

-- ID: mo-69276
-- UTC: 2026-12-25T09:41:50Z
-- SHA: a2631c86286db9a52674d55c157ab7b8241e2937
-- Model: GPT-6

open OMA.S_mo_69276 Filter Topology

theorem OMA.solution : type_of% @OMA.S_mo_69276.main := by
  intro m hm
  let f : ℝ → ℝ := fun t => (t ^ m) ^ 2
  have hf : ContinuousAt f 0 := by unfold f; fun_prop
  have f0 : f 0 = 0 := by simp [f, zero_pow hm.ne']
  have eq : ∀ t : ℝ, t ≠ 0 → raw m t * f t = 1 := by
    intro t ht
    simp [raw, ht, f]
  have jump : ∀ b : ℝ → ℝ, ContinuousAt b 0 → 0 < b 0 →
      ¬ ContinuousAt (metric m 0 b) 0 := by
    intro b hb hpos hc
    have lim := (hc.mul hf).continuousWithinAt (s := ({0} : Set ℝ)ᶜ)
    have h : Tendsto b (𝓝[≠] (0 : ℝ)) (𝓝 (metric m 0 b 0 * f 0)) := by
      apply lim.tendsto.congr'
      filter_upwards [self_mem_nhdsWithin] with t ht
      change t ≠ 0 at ht
      change metric m 0 b t * f t = b t
      simp only [metric, pow_zero, mul_one]
      rw [mul_right_comm, eq t ht, one_mul]
    have e := tendsto_nhds_unique h (hb.tendsto.mono_left nhdsWithin_le_nhds)
    rw [f0, mul_zero] at e
    exact hpos.ne e
  constructor
  · simpa [metric, show metric m 0 (fun _ => 1) = raw m by ext; simp [metric]] using
      jump (fun _ => 1) continuousAt_const zero_lt_one
  intro b hb hpos
  have one : metric m 1 b = b := by
    funext t
    by_cases ht : t = 0
    · simp [ht, metric, raw, small]
    · simp only [metric, pow_one, small, if_neg ht]
      rw [eq t ht, one_mul]
  refine ⟨one, by rw [one]; exact hb, ?_⟩
  intro k
  constructor
  · intro hc
    cases k with
    | zero => exact (jump b hb.continuous.continuousAt (hpos 0) hc).elim
    | succ n =>
      by_cases hn : n = 0
      · simp [hn]
      have h : Tendsto (metric m (n+1) b) (𝓝[≠] (0 : ℝ)) (𝓝 (f 0 ^ n * b 0)) := by
        apply (((hf.pow n).mul hb.continuous.continuousAt).tendsto.mono_left nhdsWithin_le_nhds).congr'
        filter_upwards [self_mem_nhdsWithin] with t ht
        change t ≠ 0 at ht
        change f t ^ n * b t = metric m (n+1) b t
        simp only [metric, small, if_neg ht]
        rw [pow_succ' _ n, ← mul_assoc, eq t ht, one_mul]
      have e := tendsto_nhds_unique h (hc.tendsto.mono_left nhdsWithin_le_nhds)
      simp [f0, zero_pow hn, metric, small, raw] at e
      exact ((hpos 0).ne e).elim
  · rintro rfl
    rw [one]
    exact hb.continuous.continuousAt
