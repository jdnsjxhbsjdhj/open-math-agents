import OMAStatements.S_mo_194860

open MeasureTheory OMA.S_mo_194860

lemma OMA.det_half (A : Plane →L[ℝ] Plane)
    (h : ∀ u v, omega 2 (A u) (A v) = omega 1 u v) : A.det = 1 / 2 := by
  have h1 := h (Pi.single 0 1) (Pi.single 1 1)
  simp [omega] at h1
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix', Matrix.det_fin_two]
  simp only [LinearMap.toMatrix'_apply, ContinuousLinearMap.coe_coe]
  linarith

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_194860.main) := by
  intro H
  have hlag : ∀ T, lag 1 T ↔ lag 2 T := by
    intro T
    unfold lag omega
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u hu v hv => ?_⟩
      have := h2 u hu v hv
      linarith
    · rintro ⟨h1, h2⟩
      refine ⟨h1, fun u hu v hv => ?_⟩
      have := h2 u hu v hv
      linarith
  obtain ⟨f, g, hbij, -, -, -, hf, -, hom⟩ :=
    H (Metric.ball 0 1) Metric.isOpen_ball 1 2 one_pos two_pos hlag
  set U : Set Plane := Metric.ball 0 1
  have hU : IsOpen U := Metric.isOpen_ball
  have hd : ∀ x ∈ U, HasFDerivWithinAt f (fderiv ℝ f x) U x := by
    intro x hx
    have : DifferentiableAt ℝ f x :=
      (hf.differentiableOn (by simp)).differentiableAt (hU.mem_nhds hx)
    exact this.hasFDerivAt.hasFDerivWithinAt
  have key := lintegral_abs_det_fderiv_eq_addHaar_image (μ := (volume : Measure Plane))
    hU.measurableSet hd hbij.injOn
  rw [hbij.image_eq] at key
  have hdet : ∀ x ∈ U, ENNReal.ofReal |(fderiv ℝ f x).det| = ENNReal.ofReal (1/2) := by
    intro x hx
    rw [OMA.det_half _ (hom x hx)]
    norm_num
  rw [setLIntegral_congr_fun hU.measurableSet hdet, setLIntegral_const] at key
  have hpos : volume U ≠ 0 := (Metric.isOpen_ball.measure_ne_zero _ (by simp))
  have hfin : volume U ≠ ⊤ := measure_ball_lt_top.ne
  have : ENNReal.ofReal (1/2) = 1 := by
    have := ENNReal.mul_eq_right ?_ ?_ |>.mp key
    · exact this
    all_goals assumption
  rw [ENNReal.ofReal_eq_one] at this
  norm_num at this
