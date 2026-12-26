import OMAStatements.S_mo_146209
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_146209.main := by
  intro E F _ _ _ _ _ f hf hinj hder
  have hcd : ∀ y ∈ Metric.ball (0 : E) 1, ContDiffAt ℝ (⊤ : ℕ∞) f y := fun y hy =>
    hf.contDiffAt (Metric.isOpen_ball.mem_nhds hy)
  have hd : ∀ y ∈ Metric.ball (0 : E) 1, HasFDerivAt f (fderiv ℝ f y) y := fun y hy =>
    ((hcd y hy).differentiableAt (by simp)).hasFDerivAt
  have h0 : (0 : E) ∈ Metric.ball (0 : E) 1 := by simp
  have hmem : ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ x ∈ Metric.ball (0 : E) 1,
      t • x ∈ Metric.ball (0 : E) 1 := by
    intro t ht x hx
    rw [mem_ball_zero_iff] at hx ⊢
    rw [norm_smul, Real.norm_of_nonneg ht.1]
    nlinarith [norm_nonneg x, ht.1, ht.2]
  refine ⟨fun t x => if t = 0 then fderiv ℝ f 0 x else t⁻¹ • (f (t • x) - f 0),
    fun x => by simp, fun x => by simp, ?_, ?_, ?_⟩
  · rintro ⟨t, x⟩ ⟨ht, hx⟩
    apply ContinuousAt.continuousWithinAt
    by_cases h : t = 0
    · subst h
      have hs : Filter.Tendsto (fun p : ℝ × E => p.1 • p.2) (nhds ((0 : ℝ), x)) (nhds 0) := by
        have : Continuous (fun p : ℝ × E => p.1 • p.2) := by fun_prop
        simpa using this.tendsto ((0 : ℝ), x)
      have hx1 : ∀ᶠ p : ℝ × E in nhds ((0 : ℝ), x), ‖p.2‖ < 1 := by
        have : Continuous (fun p : ℝ × E => ‖p.2‖) := by fun_prop
        exact this.continuousAt.eventually_lt continuousAt_const (by simpa using hx)
      have key : Filter.Tendsto (fun p : ℝ × E =>
          (if p.1 = 0 then fderiv ℝ f 0 p.2 else p.1⁻¹ • (f (p.1 • p.2) - f 0))
            - fderiv ℝ f 0 p.2) (nhds ((0 : ℝ), x)) (nhds 0) := by
        rw [Metric.tendsto_nhds]
        intro ε hε
        have hb := hs.eventually ((hd 0 h0).isLittleO.def (half_pos hε))
        filter_upwards [hb, hx1] with p hp hp1
        rw [dist_zero_right]
        by_cases h : p.1 = 0
        · simpa [h] using hε
        · rw [if_neg h]
          have e : p.1⁻¹ • (f (p.1 • p.2) - f 0) - fderiv ℝ f 0 p.2
              = p.1⁻¹ • (f (p.1 • p.2) - f 0 - fderiv ℝ f 0 (p.1 • p.2 - 0)) := by
            rw [sub_zero, map_smul, smul_sub _ (f (p.1 • p.2) - f 0), inv_smul_smul₀ h]
          rw [e, norm_smul, norm_inv]
          rw [sub_zero, norm_smul] at hp
          have hpos : 0 < ‖p.1‖ := norm_pos_iff.2 h
          rw [inv_mul_lt_iff₀ hpos]
          rw [sub_zero]
          have : ε / 2 * (‖p.1‖ * ‖p.2‖) < ‖p.1‖ * ε := by
            nlinarith [mul_pos hpos hε, mul_lt_mul_of_pos_left hp1 (mul_pos hpos hε)]
          linarith
      have hL : Filter.Tendsto (fun p : ℝ × E => fderiv ℝ f 0 p.2) (nhds ((0 : ℝ), x))
          (nhds (fderiv ℝ f 0 x)) :=
        ((fderiv ℝ f 0).continuous.comp continuous_snd).tendsto ((0 : ℝ), x)
      have := key.add hL
      simpa [ContinuousAt] using this
    · have hc : ContinuousAt (fun p : ℝ × E => p.1⁻¹ • (f (p.1 • p.2) - f 0)) (t, x) := by
        have h1 : ContinuousAt (fun p : ℝ × E => f (p.1 • p.2)) (t, x) :=
          ContinuousAt.comp (g := f) (f := fun p : ℝ × E => p.1 • p.2)
            (hcd _ (hmem t ht x hx)).continuousAt (by fun_prop)
        exact (continuousAt_fst.inv₀ h).smul (h1.sub continuousAt_const)
      refine hc.congr ?_
      filter_upwards [continuousAt_fst.eventually_ne h] with p hp
      exact (if_neg hp).symm
  · have hc : ContinuousOn (fderiv ℝ f) (Metric.ball 0 1) :=
      hf.continuousOn_fderiv_of_isOpen Metric.isOpen_ball (by simp)
    exact hc.comp (f := fun p : ℝ × E => p.1 • p.2) (by fun_prop)
      (fun p hp => hmem p.1 hp.1 p.2 hp.2)
  · intro t ht
    by_cases h : t = 0
    · subst h
      simp only [if_true, zero_smul]
      exact ⟨map_zero _, (fderiv ℝ f 0).contDiff.contDiffOn, (hder 0 h0).injOn,
        fun x _ => (fderiv ℝ f 0).hasFDerivAt⟩
    · simp only [if_neg h]
      refine ⟨by simp, ?_, ?_, ?_⟩
      · have h1 : ContDiffOn ℝ (⊤ : ℕ∞) (fun x : E => f (t • x)) (Metric.ball 0 1) :=
          hf.comp (contDiff_id.const_smul t).contDiffOn (fun x hx => hmem t ht x hx)
        exact (h1.sub contDiffOn_const).const_smul t⁻¹
      · intro x hx y hy hxy
        have h2 := smul_right_injective F (inv_ne_zero h) hxy
        exact smul_right_injective E h
          (hinj (hmem t ht x hx) (hmem t ht y hy) (sub_left_injective h2))
      · intro x hx
        have h1 : HasFDerivAt (fun x : E => t • x) (t • ContinuousLinearMap.id ℝ E) x :=
          (hasFDerivAt_id x).const_smul t
        have h2 := (((hd _ (hmem t ht x hx)).comp x h1).sub_const (f 0)).const_smul t⁻¹
        refine h2.congr_fderiv ?_
        ext v
        simp [h]
