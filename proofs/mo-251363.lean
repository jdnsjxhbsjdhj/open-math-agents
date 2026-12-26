import OMAStatements.S_mo_251363
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_251363.main := by
  show OMA.S_mo_251363.conclusion
  unfold OMA.S_mo_251363.conclusion
  have h1 : OMA.S_mo_251363.xOne = fun _ => (1:ℝ) := rfl
  have h2 : OMA.S_mo_251363.xTwo = fun x => 2 * x := rfl
  have h3 : OMA.S_mo_251363.chosen = fun _ => (2:ℝ) := rfl
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [h1]; exact contDiff_const
  · rw [h2]; exact contDiff_const.mul contDiff_id
  · rw [h3]; exact contDiff_const
  · intro x _
    refine ⟨fun v => ⟨v, 0, ?_⟩, fun v => ⟨v/2, ?_⟩⟩
    · simp [OMA.S_mo_251363.xOne]
    · simp [OMA.S_mo_251363.chosen]
  · intro x _
    constructor
    · simp [OMA.S_mo_251363.bracket, h1, h2, h3, deriv_const_mul_field]
    · simp [OMA.S_mo_251363.bracket, h3]
  · intro C ε hC hε
    obtain ⟨r, hr0, hrε, hr1, hrC⟩ : ∃ r : ℝ, 0 < r ∧ r < ε ∧ r ≤ 1 ∧ r * (4 * C^2) ≤ 1 := by
      have hC2 : 0 < 4 * C^2 := by positivity
      refine ⟨min (min (ε/2) 1) (1/(4*C^2)), ?_, ?_, ?_, ?_⟩
      · exact lt_min (lt_min (by linarith) one_pos) (by positivity)
      · exact lt_of_le_of_lt ((min_le_left _ _).trans (min_le_left _ _)) (by linarith)
      · exact (min_le_left _ _).trans (min_le_right _ _)
      · have := min_le_right (min (ε/2) 1) (1/(4*C^2))
        rwa [le_div_iff₀ hC2] at this
    refine ⟨r, r/2, hr0, hrε, ?_, ?_⟩
    · refine ⟨r/2, by linarith, by linarith, fun t => t, fun _ => 1, fun _ => 0, ?_, ?_, rfl, rfl, ?_⟩
      · exact (LipschitzWith.id.lipschitzOnWith).absolutelyContinuousOnInterval
      · intro t ht
        have h := ht.1
        have h' := ht.2
        exact ⟨by linarith, by linarith⟩
      · refine Filter.Eventually.of_forall (fun t _ => ?_)
        simp [OMA.S_mo_251363.xOne]
    · rintro ⟨δ, hδ0, hδ, γ, a, hac, _, h0, h1', hae⟩
      have hint := hac.integral_deriv_eq_sub
      rw [h0, h1', sub_zero] at hint
      have hb : ‖∫ t in (0:ℝ)..1, deriv γ t‖ ≤ (2 * δ^2) * |(1:ℝ) - 0| := by
        apply intervalIntegral.norm_integral_le_of_norm_le_const_ae
        filter_upwards [hae] with t ht htm
        rw [Set.uIoc_of_le zero_le_one] at htm
        obtain ⟨e, he⟩ := ht htm
        rw [e, Real.norm_eq_abs, abs_mul]
        have : |OMA.S_mo_251363.chosen (γ t)| = 2 := by simp [OMA.S_mo_251363.chosen]
        rw [this]; linarith
      rw [hint, Real.norm_eq_abs, abs_of_pos (by linarith : (0:ℝ) < r/2)] at hb
      simp at hb
      have : δ^2 < (C*r)^2 := by
        exact pow_lt_pow_left₀ hδ hδ0.le two_ne_zero
      have : (C*r)^2 * 4 ≤ r := by
        have := mul_le_mul_of_nonneg_left hrC hr0.le
        nlinarith
      linarith
