import OMAStatements.S_mo_356827

open OMA.S_mo_356827 intervalIntegral MeasureTheory Set
open scoped ContDiff

namespace Work356827

section param
variable {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]

theorem partialD {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (G : P × ℝ → F)
    (hG : ContDiff ℝ 1 G) (x : P) (s : ℝ) :
    HasFDerivAt (fun z => G (z, s)) ((fderiv ℝ G (x, s)).comp (ContinuousLinearMap.inl ℝ P ℝ)) x :=
  ((hG.differentiable one_ne_zero) (x, s)).hasFDerivAt.comp x (hasFDerivAt_prodMk_left x s)

theorem diff {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F] (G : P × ℝ → F)
    (hG : ContDiff ℝ 1 G) (x : P) :
    HasFDerivAt (fun z => ∫ s in (0 : ℝ)..1, G (z, s))
      (∫ s in (0 : ℝ)..1, (fderiv ℝ G (x, s)).comp (ContinuousLinearMap.inl ℝ P ℝ)) x := by
  have : ProperSpace P := FiniteDimensional.proper ℝ P
  have cD : Continuous (fun q : P × ℝ => (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ P ℝ)) :=
    (hG.continuous_fderiv one_ne_zero).clm_comp continuous_const
  obtain ⟨C, hC⟩ := ((isCompact_closedBall x 1).prod
    (isCompact_uIcc (a := (0 : ℝ)) (b := 1))).exists_bound_of_continuousOn cD.continuousOn
  have cG : ∀ z : P, Continuous (fun s => G (z, s)) := fun z =>
    hG.continuous.comp (continuous_const.prodMk continuous_id)
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le (F := fun z s => G (z, s))
    (F' := fun z s => (fderiv ℝ G (z, s)).comp (ContinuousLinearMap.inl ℝ P ℝ))
    (bound := fun _ => C) (s := Metric.closedBall x 1)
    (Metric.closedBall_mem_nhds x one_pos) ?_ ?_ ?_ ?_ ?_ ?_
  · exact Filter.Eventually.of_forall (fun z => (cG z).aestronglyMeasurable)
  · exact (cG x).intervalIntegrable _ _
  · exact (cD.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall (fun s hs z hz => hC (z, s) ⟨hz, ?_⟩)
    exact uIoc_subset_uIcc hs
  · exact intervalIntegrable_const
  · exact Filter.Eventually.of_forall (fun s _ z _ => partialD G hG z s)

theorem smoothN (n : ℕ) : ∀ (F : Type) [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    (G : P × ℝ → F), ContDiff ℝ ∞ G → ContDiff ℝ n (fun z => ∫ s in (0 : ℝ)..1, G (z, s)) := by
  induction n with
  | zero =>
    intro F _ _ _ G hG
    apply contDiff_zero.2
    have h1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast le_top)
    exact continuous_iff_continuousAt.2 (fun x => (diff G h1 x).continuousAt)
  | succ n ih =>
    intro F _ _ _ G hG
    have h1 : ContDiff ℝ 1 G := hG.of_le (by exact_mod_cast le_top)
    rw [Nat.cast_add, Nat.cast_one, contDiff_succ_iff_hasFDerivAt]
    refine ⟨fun x => ∫ s in (0 : ℝ)..1, (fderiv ℝ G (x, s)).comp (ContinuousLinearMap.inl ℝ P ℝ),
      ?_, fun x => diff G h1 x⟩
    exact ih (P →L[ℝ] F) (fun q => (fderiv ℝ G q).comp (ContinuousLinearMap.inl ℝ P ℝ))
      ((hG.fderiv_right (by exact_mod_cast le_refl _)).clm_comp contDiff_const)

theorem smooth (G : P × ℝ → ℂ) (hG : ContDiff ℝ ∞ G) :
    ContDiff ℝ ∞ (fun z => ∫ s in (0 : ℝ)..1, G (z, s)) :=
  contDiff_infty.2 (fun n => smoothN n ℂ G hG)

end param

theorem slX {f : ℝ → ℝ → ℂ} (h : Smooth2 f) (y : ℝ) : ContDiff ℝ ∞ (fun u => f u y) :=
  ContDiff.comp (g := fun p : ℝ × ℝ => f p.1 p.2) h (contDiff_id.prodMk contDiff_const)

theorem slY {f : ℝ → ℝ → ℂ} (h : Smooth2 f) (x : ℝ) : ContDiff ℝ ∞ (fun v => f x v) :=
  ContDiff.comp (g := fun p : ℝ × ℝ => f p.1 p.2) h (contDiff_const.prodMk contDiff_id)

theorem dX {f : ℝ → ℝ → ℂ} (h : Smooth2 f) (x y : ℝ) :
    HasDerivAt (fun u => f u y) (deriv (fun u => f u y) x) x :=
  ((slX h y).differentiable (by simp) x).hasDerivAt

theorem dY {f : ℝ → ℝ → ℂ} (h : Smooth2 f) (x y : ℝ) :
    HasDerivAt (fun v => f x v) (deriv (fun v => f x v) y) y :=
  ((slY h x).differentiable (by simp) y).hasDerivAt

theorem smX {f : ℝ → ℝ → ℂ} (h : Smooth2 f) :
    Smooth2 (fun x y => deriv (fun u => f u y) x) := by
  have e : ∀ x y, deriv (fun u => f u y) x =
      fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, y) (1, 0) := by
    intro x y
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) _ (x, y) :=
      (h.differentiable (by simp) (x, y)).hasFDerivAt
    have h2 : HasDerivAt (fun u : ℝ => (u, y)) ((1 : ℝ), (0 : ℝ)) x :=
      (hasDerivAt_id x).prodMk (hasDerivAt_const x y)
    exact (h1.comp_hasDerivAt x h2).deriv
  unfold Smooth2
  simp_rw [e]
  exact (ContDiff.fderiv_right (m := ∞) h (by exact_mod_cast le_refl _)).clm_apply contDiff_const

theorem smY {f : ℝ → ℝ → ℂ} (h : Smooth2 f) :
    Smooth2 (fun x y => deriv (fun v => f x v) y) := by
  have e : ∀ x y, deriv (fun v => f x v) y =
      fderiv ℝ (fun p : ℝ × ℝ => f p.1 p.2) (x, y) (0, 1) := by
    intro x y
    have h1 : HasFDerivAt (fun p : ℝ × ℝ => f p.1 p.2) _ (x, y) :=
      (h.differentiable (by simp) (x, y)).hasFDerivAt
    have h2 : HasDerivAt (fun v : ℝ => (x, v)) ((0 : ℝ), (1 : ℝ)) y :=
      (hasDerivAt_const y x).prodMk (hasDerivAt_id y)
    exact (h1.comp_hasDerivAt y h2).deriv
  unfold Smooth2
  simp_rw [e]
  exact (ContDiff.fderiv_right (m := ∞) h (by exact_mod_cast le_refl _)).clm_apply contDiff_const

/-- Winding integral of a loop. -/
noncomputable def W (g : ℝ → ℂ) : ℂ := ∫ y in (0 : ℝ)..1, deriv g y / g y

noncomputable def lift (g : ℝ → ℂ) (y : ℝ) : ℂ := ∫ t in (0 : ℝ)..y, deriv g t / g t

theorem smDiv {u v : ℝ → ℂ} (hu : ContDiff ℝ ∞ u) (hv : ContDiff ℝ ∞ v) (h : ∀ y, v y ≠ 0) :
    ContDiff ℝ ∞ (fun y => u y / v y) := by
  simp_rw [div_eq_mul_inv]
  exact hu.mul (hv.inv h)

theorem ldSmooth {g : ℝ → ℂ} (h : Clutch g) : ContDiff ℝ ∞ (fun y => deriv g y / g y) :=
  smDiv (contDiff_infty_iff_deriv.1 h.1).2 h.1 h.2.2

theorem derivPer {g : ℝ → ℂ} (h : ∀ y, g (y + 1) = g y) (y : ℝ) : deriv g (y + 1) = deriv g y := by
  rw [← deriv_comp_add_const]
  congr 1
  exact funext h

theorem liftDeriv {g : ℝ → ℂ} (h : Clutch g) (y : ℝ) :
    HasDerivAt (lift g) (deriv g y / g y) y :=
  integral_hasDerivAt_right ((ldSmooth h).continuous.intervalIntegrable _ _)
    (ldSmooth h).continuous.stronglyMeasurable.stronglyMeasurableAtFilter
    (ldSmooth h).continuous.continuousAt

theorem liftSmooth {g : ℝ → ℂ} (h : Clutch g) : ContDiff ℝ ∞ (lift g) := by
  refine contDiff_infty_iff_deriv.2 ⟨fun y => (liftDeriv h y).differentiableAt, ?_⟩
  rw [show deriv (lift g) = fun y => deriv g y / g y from funext fun y => (liftDeriv h y).deriv]
  exact ldSmooth h

theorem liftExp {g : ℝ → ℂ} (h : Clutch g) (y : ℝ) : g y = g 0 * Complex.exp (lift g y) := by
  have hd : ∀ y, HasDerivAt (fun y => g y * Complex.exp (-lift g y)) 0 y := by
    intro y
    have h1 : HasDerivAt g (deriv g y) y := (h.1.differentiable (by simp) y).hasDerivAt
    have h2 := h1.mul ((liftDeriv h y).neg.cexp)
    have h0 := h.2.2 y
    refine h2.congr_deriv ?_
    have h5 : deriv g y / g y * g y = deriv g y := div_mul_cancel₀ _ h0
    linear_combination (-Complex.exp (-lift g y)) * h5
  have h3 := is_const_of_deriv_eq_zero (fun z => (hd z).differentiableAt) (fun z => (hd z).deriv) y 0
  have h4 : lift g 0 = 0 := integral_same
  simp only [h4, neg_zero, Complex.exp_zero, mul_one] at h3
  rw [← h3, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]

theorem liftPer {g : ℝ → ℂ} (h : Clutch g) (y : ℝ) : lift g (y + 1) = lift g y + W g := by
  have hc := (ldSmooth h).continuous
  have hp : Function.Periodic (fun y => deriv g y / g y) 1 := fun y => by
    change deriv g (y + 1) / g (y + 1) = _
    rw [derivPer h.2.1, h.2.1]
  have h1 := hp.intervalIntegral_add_eq y 0
  rw [zero_add] at h1
  unfold lift W
  rw [← h1]
  exact (integral_add_adjacent_intervals (hc.intervalIntegrable _ _)
    (hc.intervalIntegrable _ _)).symm

theorem pi2 : (2 * (Real.pi : ℂ) * Complex.I) ≠ 0 := Complex.two_pi_I_ne_zero

theorem winding {g : ℝ → ℂ} (h : Clutch g) : ∃ k : ℤ, W g = k * (2 * Real.pi * Complex.I) := by
  have h1 := liftExp h 1
  have h2 : g 1 = g 0 := by simpa using h.2.1 0
  rw [h2] at h1
  have h3 : Complex.exp (W g) = 1 := by
    have : g 0 * Complex.exp (lift g 1) = g 0 * 1 := by rw [← h1, mul_one]
    exact mul_left_cancel₀ (h.2.2 0) this
  exact Complex.exp_eq_one_iff.1 h3

theorem Wdiv {g g' : ℝ → ℂ} (h : Clutch g) (h' : Clutch g') :
    Clutch (fun y => g' y / g y) ∧ W (fun y => g' y / g y) = W g' - W g := by
  refine ⟨⟨smDiv h'.1 h.1 h.2.2, fun y => by simp only [h.2.1, h'.2.1],
    fun y => div_ne_zero (h'.2.2 y) (h.2.2 y)⟩, ?_⟩
  unfold W
  rw [← intervalIntegral.integral_sub ((ldSmooth h').continuous.intervalIntegrable _ _)
    ((ldSmooth h).continuous.intervalIntegrable _ _)]
  refine integral_congr fun y _ => ?_
  have h1 : HasDerivAt g (deriv g y) y := (h.1.differentiable (by simp) y).hasDerivAt
  have h2 : HasDerivAt g' (deriv g' y) y := (h'.1.differentiable (by simp) y).hasDerivAt
  have h3 := (h2.div h1 (h.2.2 y)).deriv
  have h4 := h.2.2 y
  have h5 := h'.2.2 y
  change deriv (g' / g) y / (g' y / g y) = _
  rw [h3]
  field_simp

theorem connExists {g : ℝ → ℂ} (h : Clutch g) :
    Conn g (fun _ _ => 0) (fun x y => -(x : ℂ) * (deriv g y / g y)) := by
  refine ⟨contDiff_const, ?_, fun _ _ => rfl, fun x y => ?_, fun _ _ => rfl, fun x y => ?_⟩
  · exact (Complex.ofRealCLM.contDiff.comp contDiff_fst).neg.mul ((ldSmooth h).comp contDiff_snd)
  · simp only [derivPer h.2.1, h.2.1]
  · push_cast; ring

theorem chernW {g : ℝ → ℂ} {a b : ℝ → ℝ → ℂ} (hc : Conn g a b) :
    ∫ x in (0 : ℝ)..1, ∫ y in (0 : ℝ)..1, curv a b x y = - W g := by
  obtain ⟨ha, hb, ha1, hb1, ha2, hb2⟩ := hc
  have cx : Continuous (fun p : ℝ × ℝ => deriv (fun u => b u p.2) p.1) := (smX hb).continuous
  have cy : Continuous (fun p : ℝ × ℝ => deriv (fun v => a p.1 v) p.2) := (smY ha).continuous
  have e1 : ∀ x, ∫ y in (0 : ℝ)..1, curv a b x y =
      ∫ y in (0 : ℝ)..1, deriv (fun u => b u y) x := by
    intro x
    unfold curv
    rw [intervalIntegral.integral_sub]
    · rw [integral_eq_sub_of_hasDerivAt (fun y _ => dY ha x y)
        ((cy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _)]
      have := ha1 x 0
      rw [zero_add] at this
      rw [this, sub_self, sub_zero]
    · exact (cx.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
    · exact (cy.comp (continuous_const.prodMk continuous_id)).intervalIntegrable _ _
  simp_rw [e1]
  rw [intervalIntegral_intervalIntegral_swap]
  · have e2 : ∀ y, ∫ x in (0 : ℝ)..1, deriv (fun u => b u y) x = - (deriv g y / g y) := by
      intro y
      rw [integral_eq_sub_of_hasDerivAt (fun x _ => dX hb x y)
        ((cx.comp (continuous_id.prodMk continuous_const)).intervalIntegrable _ _)]
      have := hb2 0 y
      rw [zero_add] at this
      rw [this]; ring
    simp_rw [e2]
    exact integral_neg
  · exact (cx.continuousOn.integrableOn_compact (isCompact_uIcc.prod isCompact_uIcc)).mono_set
      (prod_mono uIoc_subset_uIcc uIoc_subset_uIcc)

theorem totalW {g : ℝ → ℂ} {a b : ℝ → ℝ → ℂ} (hc : Conn g a b) :
    total (curv a b) = Complex.I / (2 * Real.pi) * (- W g) := by
  unfold total; rw [chernW hc]

theorem unitCalc (z : ℂ) :
    Complex.I / (2 * Real.pi) * (-(z * (2 * Real.pi * Complex.I))) = z := by
  have : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  field_simp
  rw [Complex.I_sq]; ring

theorem totalInj {u v : ℂ} (h : Complex.I / (2 * Real.pi) * (-u) =
    Complex.I / (2 * Real.pi) * (-v)) : u = v := by
  have h1 : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have h2 : Complex.I / (2 * (Real.pi : ℂ)) ≠ 0 :=
    div_ne_zero Complex.I_ne_zero (mul_ne_zero two_ne_zero h1)
  exact neg_injective (mul_left_cancel₀ h2 h)

/-- A continuous integer valued function on the line is constant. -/
theorem intConst (k : ℝ → ℤ) (h : Continuous fun x => (k x : ℝ)) (x y : ℝ) : k x = k y :=
  PreconnectedSpace.constant inferInstance (Int.isClosedEmbedding_coe_real.isInducing.continuous_iff.2 h)

theorem obstruction {g : ℝ → ℂ} (h : Clutch g) :
    (∃ s, Sec g s ∧ ∀ x y, s x y ≠ 0) ↔ W g = 0 := by
  constructor
  · rintro ⟨s, ⟨hs, hs1, hs2⟩, h0⟩
    have hcl : ∀ x, Clutch (s x) := fun x => ⟨slY hs x, hs1 x, h0 x⟩
    choose k hk using fun x => winding (hcl x)
    have hcont : Continuous fun x => W (s x) := by
      refine continuous_parametric_intervalIntegral_of_continuous' (f := fun x y =>
        deriv (s x) y / s x y) ?_ 0 1
      exact (smY hs).continuous.div hs.continuous fun p => h0 p.1 p.2
    have hk' : Continuous fun x => (k x : ℝ) := by
      have : (fun x => (k x : ℝ)) = fun x => (W (s x) / (2 * Real.pi * Complex.I)).re := by
        funext x
        rw [hk x, mul_div_cancel_right₀ _ pi2, Complex.intCast_re]
      rw [this]
      exact Complex.continuous_re.comp (hcont.div_const _)
    have h01 : W (s 1) = W (s 0) := by rw [hk 1, hk 0, intConst k hk' 1 0]
    have h2 := (Wdiv (hcl 0) (hcl 1)).2
    have h3 : (fun y => s 1 y / s 0 y) = g := by
      funext y
      have := hs2 0 y
      rw [zero_add] at this
      rw [this, mul_div_cancel_right₀ _ (h0 0 y)]
    rw [h3, h01, sub_self] at h2
    exact h2
  · intro hW
    refine ⟨fun x y => Complex.exp (x * (Complex.log (g 0) + lift g y)), ⟨?_, ?_, ?_⟩,
      fun _ _ => Complex.exp_ne_zero _⟩
    · exact ((Complex.ofRealCLM.contDiff.comp contDiff_fst).mul
        (contDiff_const.add ((liftSmooth h).comp contDiff_snd))).cexp
    · intro x y
      simp only [liftPer h, hW, add_zero]
    · intro x y
      have : g y = Complex.exp (Complex.log (g 0) + lift g y) := by
        rw [Complex.exp_add, Complex.exp_log (h.2.2 0), ← liftExp h]
      rw [this, ← Complex.exp_add]
      push_cast; ring_nf

theorem isoIff {g g' : ℝ → ℂ} (h : Clutch g) (h' : Clutch g') : Iso g g' ↔ W g = W g' := by
  have h1 := Wdiv h h'
  have h2 := obstruction h1.1
  rw [h1.2, sub_eq_zero] at h2
  rw [eq_comm, ← h2]
  constructor
  · rintro ⟨s, hs, h0, hs1, hs2⟩
    refine ⟨s, ⟨hs, hs1, fun x y => ?_⟩, h0⟩
    have := hs2 x y
    have h4 := h.2.2 y
    field_simp
    linear_combination this
  · rintro ⟨s, ⟨hs, hs1, hs2⟩, h0⟩
    refine ⟨s, hs, h0, hs1, fun x y => ?_⟩
    have := hs2 x y
    have h4 := h.2.2 y
    rw [this]
    field_simp

noncomputable def model (k : ℤ) (y : ℝ) : ℂ := Complex.exp (k * (2 * Real.pi * Complex.I) * y)

theorem modelClutch (k : ℤ) : Clutch (model k) ∧
    ∀ y, deriv (model k) y / model k y = k * (2 * Real.pi * Complex.I) := by
  refine ⟨⟨?_, ?_, fun _ => Complex.exp_ne_zero _⟩, ?_⟩
  · exact (contDiff_const.mul Complex.ofRealCLM.contDiff).cexp
  · intro y
    unfold model
    push_cast
    rw [mul_add, Complex.exp_add, mul_one, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  · intro y
    have h1 : HasDerivAt (fun y : ℝ => (y : ℂ)) 1 y := Complex.ofRealCLM.hasDerivAt
    have h2 : HasDerivAt (model k) _ y := (h1.const_mul (k * (2 * Real.pi * Complex.I))).cexp
    rw [h2.deriv]
    unfold model
    rw [mul_one, mul_div_cancel_left₀ _ (Complex.exp_ne_zero _)]

theorem modelW (k : ℤ) : W (model k) = k * (2 * Real.pi * Complex.I) := by
  unfold W
  simp_rw [(modelClutch k).2]
  simp

/-- Prequantization: solve for a connection with prescribed curvature. -/
theorem quantize (K : ℝ → ℝ → ℂ) (hK : Smooth2 K) (h1 : ∀ x y, K (x + 1) y = K x y)
    (h2 : ∀ x y, K x (y + 1) = K x y) (k : ℤ) (hk : total K = k) :
    ∃ a b, Conn (model k) a b ∧ ∀ x y, curv a b x y = K x y := by
  let h : ℝ → ℂ := fun x => ∫ t in (0 : ℝ)..1, K x t
  have hs : ContDiff ℝ ∞ h := smooth (P := ℝ) (fun p => K p.1 p.2) hK
  have hp : ∀ x, h (x + 1) = h x := fun x => by simp only [h, h1]
  have hJ : ∫ x in (0 : ℝ)..1, h x = -(k * (2 * Real.pi * Complex.I)) := by
    have e : total K = Complex.I / (2 * Real.pi) * (-(-∫ x in (0 : ℝ)..1, h x)) := by
      rw [neg_neg]; rfl
    rw [e, ← unitCalc (k : ℂ)] at hk
    rw [← totalInj hk, neg_neg]
  let b : ℝ → ℝ → ℂ := fun x _ => ∫ t in (0 : ℝ)..x, h t
  let a : ℝ → ℝ → ℂ := fun x y => -((∫ t in (0 : ℝ)..y, K x t) - y * h x)
  have db : ∀ x y, HasDerivAt (fun u => b u y) (h x) x := fun x y =>
    integral_hasDerivAt_right (hs.continuous.intervalIntegrable _ _)
      hs.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hs.continuous.continuousAt
  have cK : ∀ x, Continuous (K x) := fun x => (slY hK x).continuous
  have da : ∀ x y, HasDerivAt (fun v => a x v) (-(K x y - h x)) y := by
    intro x y
    have e1 : HasDerivAt (fun v => ∫ t in (0 : ℝ)..v, K x t) (K x y) y :=
      integral_hasDerivAt_right ((cK x).intervalIntegrable _ _)
        (cK x).stronglyMeasurable.stronglyMeasurableAtFilter (cK x).continuousAt
    have e2 : HasDerivAt (fun v : ℝ => (v : ℂ) * h x) (1 * h x) y :=
      (Complex.ofRealCLM.hasDerivAt (x := y)).mul_const (h x)
    rw [one_mul] at e2
    exact (e1.sub e2).neg
  have sa : Smooth2 a := by
    have e : ∀ x y : ℝ, ∫ t in (0 : ℝ)..y, K x t = (y : ℂ) * ∫ s in (0 : ℝ)..1, K x (y * s) := by
      intro x y
      have := smul_integral_comp_mul_left (a := 0) (b := 1) (fun t => K x t) y
      rw [mul_zero, mul_one] at this
      rw [← this, Complex.real_smul]
    have e3 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => ∫ s in (0 : ℝ)..1, K p.1 (p.2 * s)) := by
      refine smooth (P := ℝ × ℝ) (fun q => K q.1.1 (q.1.2 * q.2)) ?_
      exact ContDiff.comp (g := fun p : ℝ × ℝ => K p.1 p.2) hK
        ((contDiff_fst.comp contDiff_fst).prodMk
          ((contDiff_snd.comp contDiff_fst).mul contDiff_snd))
    have e4 : ContDiff ℝ ∞ (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    change ContDiff ℝ ∞ (fun p : ℝ × ℝ => -((∫ t in (0 : ℝ)..p.2, K p.1 t) - p.2 * h p.1))
    simp_rw [e]
    exact ((e4.mul e3).sub (e4.mul (hs.comp contDiff_fst))).neg
  have sb1 : ContDiff ℝ ∞ (fun x => ∫ t in (0 : ℝ)..x, h t) := by
    refine contDiff_infty_iff_deriv.2 ⟨fun x => (db x 0).differentiableAt, ?_⟩
    rw [show deriv (fun x => ∫ t in (0 : ℝ)..x, h t) = h from funext fun x => (db x 0).deriv]
    exact hs
  have per : ∀ (f : ℝ → ℂ), Continuous f → (∀ x, f (x + 1) = f x) → ∀ y,
      ∫ t in (0 : ℝ)..(y + 1), f t = (∫ t in (0 : ℝ)..y, f t) + ∫ t in (0 : ℝ)..1, f t := by
    intro f hf hfp y
    have e := (show Function.Periodic f 1 from hfp).intervalIntegral_add_eq y 0
    rw [zero_add] at e
    rw [← e, integral_add_adjacent_intervals (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)]
  refine ⟨a, b, ⟨sa, sb1.comp contDiff_fst, ?_, fun _ _ => rfl, ?_, ?_⟩, ?_⟩
  · intro x y
    simp only [a]
    rw [per (K x) (cK x) (h2 x) y]
    push_cast
    change -(_ + h x - _) = _
    ring
  · intro x y
    simp only [a, hp, h1]
  · intro x y
    simp only [b]
    rw [per h hs.continuous hp x, hJ, (modelClutch k).2]
    ring
  · intro x y
    unfold curv
    rw [(db x y).deriv, (da x y).deriv]
    ring

end Work356827

open Work356827

theorem OMA.solution : type_of% @OMA.S_mo_356827.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro g h
    refine ⟨⟨_, _, connExists h⟩, ?_⟩
    rintro a b s ⟨ha, hb, ha1, hb1, ha2, hb2⟩ ⟨hs, hs1, hs2⟩
    refine ⟨⟨(smX hs).add (ContDiff.mul ha hs), ?_, ?_⟩, ⟨(smY hs).add (ContDiff.mul hb hs), ?_, ?_⟩⟩
    · intro x y
      simp only [hs1, ha1]
    · intro x y
      have e : deriv (fun u => s u y) (x + 1) = g y * deriv (fun u => s u y) x := by
        rw [← deriv_comp_add_const, ← deriv_const_mul_field]
        congr 1
        exact funext fun u => hs2 u y
      simp only [e, ha2, hs2]; ring
    · intro x y
      have e : deriv (fun v => s x v) (y + 1) = deriv (fun v => s x v) y := derivPer (hs1 x) y
      simp only [e, hs1, hb1]
    · intro x y
      have h1 : HasDerivAt g (deriv g y) y := (h.1.differentiable (by simp) y).hasDerivAt
      have e : deriv (fun v => g v * s x v) y =
          deriv g y * s x y + g y * deriv (fun v => s x v) y := (h1.mul (dY hs x y)).deriv
      have h0 := h.2.2 y
      simp only [hs2, e, hb2]
      field_simp
      ring
  · intro g h
    obtain ⟨k, hk⟩ := winding h
    refine ⟨k, fun a b hc => ?_, ?_⟩
    · rw [totalW hc, hk, unitCalc]
    · rw [obstruction h, hk, mul_eq_zero, or_iff_left pi2, Int.cast_eq_zero]
  · intro k
    refine ⟨model k, (modelClutch k).1, fun a b hc => ?_⟩
    rw [totalW hc, modelW, unitCalc]
  · intro g g' h h'
    rw [isoIff h h']
    constructor
    · intro e a b a' b' hc hc'
      rw [totalW hc, totalW hc', e]
    · intro e
      have := e _ _ _ _ (connExists h) (connExists h')
      rw [totalW (connExists h), totalW (connExists h')] at this
      exact totalInj this
  · intro K hK h1 h2
    constructor
    · rintro ⟨g, a, b, h, hc, e⟩
      obtain ⟨k, hk⟩ := winding h
      refine ⟨k, ?_⟩
      rw [show K = curv a b from funext fun x => funext fun y => (e x y).symm, totalW hc, hk,
        unitCalc]
    · rintro ⟨k, hk⟩
      obtain ⟨a, b, hc, e⟩ := quantize K hK h1 h2 k hk
      exact ⟨model k, a, b, (modelClutch k).1, hc, e⟩
