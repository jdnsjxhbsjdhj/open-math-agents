import OMAReductions.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

open MeasureTheory MeasureTheory.Measure Metric Set
open scoped ENNReal

private theorem window_decay {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (W : SchwartzMap E ℂ) (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ x, (1 + ‖x‖) ^ m * ‖W x‖ ≤ C := by
  obtain ⟨a, ha, h0⟩ := W.decay 0 0
  obtain ⟨b, hb, hm⟩ := W.decay m 0
  simp only [norm_iteratedFDeriv_zero, pow_zero, one_mul] at h0 hm
  refine ⟨2 ^ m * (a + b), by positivity, fun x => ?_⟩
  by_cases hx : ‖x‖ ≤ 1
  · exact (mul_le_mul (pow_le_pow_left₀ (by positivity) (by linarith : 1 + ‖x‖ ≤ 2) m)
      (h0 x) (norm_nonneg _) (by positivity)).trans (by gcongr; linarith)
  · have h : (1 + ‖x‖) ^ m ≤ (2 * ‖x‖) ^ m :=
      pow_le_pow_left₀ (by positivity) (by linarith) m
    calc
      _ ≤ (2 * ‖x‖) ^ m * ‖W x‖ := mul_le_mul_of_nonneg_right h (norm_nonneg _)
      _ = 2 ^ m * (‖x‖ ^ m * ‖W x‖) := by rw [mul_pow, mul_assoc]
      _ ≤ _ := by gcongr; linarith [hm x]

private theorem localized_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (r : ℝ≥0∞) (hr1 : 1 < r) (hr2 : r < 2)
    (W : SchwartzMap E ℂ) :
    ∃ A : ℝ, 0 < A ∧ ∀ R : ℝ, 1 ≤ R →
      ∀ f : E → ℂ, Measurable f →
        eLpNorm (fun x => W (R⁻¹ • x) * f x) r μ ≤ ENNReal.ofReal A *
          (⨆ y : E, eLpNorm f r (μ.restrict (ball y R))) := by
  have hr0 : r ≠ 0 := (zero_lt_one.trans hr1).ne'
  have hrt : r ≠ ⊤ := (hr2.trans (by norm_num)).ne
  have hrs : 0 < r.toReal := ENNReal.toReal_pos hr0 hrt
  have hsr : 1 ≤ r.toReal := by
    simpa using ENNReal.toReal_mono hrt hr1.le
  let m := Module.finrank ℝ E + 1
  let D : E → ℝ≥0∞ := fun y => ENNReal.ofReal ((1 + ‖y‖) ^ (-(m : ℝ)))
  have hD : Measurable D := by fun_prop
  have hDle (y : E) : D y ≤ 1 := by
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_one_of_one_le_of_nonpos (by linarith [norm_nonneg y])
      (neg_nonpos.mpr (Nat.cast_nonneg _)))
  have hDfin : (∫⁻ y, D y ∂μ) < ⊤ := by
    have hi : Integrable (fun y : E => (1 + ‖y‖) ^ (-(m : ℝ))) μ :=
      integrable_one_add_norm (by dsimp [m]; push_cast; linarith)
    exact hi.lintegral_lt_top
  obtain ⟨C, hC, hdecay⟩ := window_decay W m
  let P : ℝ≥0∞ := ENNReal.ofReal (C * 2 ^ m) ^ r.toReal
  let v : ℝ≥0∞ := μ (ball (0 : E) 1)
  have hv : v ≠ 0 := (measure_ball_pos μ 0 zero_lt_one).ne'
  have hvt : v ≠ ⊤ := measure_ball_lt_top.ne
  let Q : ℝ≥0∞ := P * (∫⁻ y, D y ∂μ) / v
  have hQ : Q ≠ ⊤ := by
    dsimp [Q]
    rw [div_eq_mul_inv]
    exact ENNReal.mul_ne_top
      (ENNReal.mul_ne_top (ENNReal.rpow_lt_top_of_nonneg hrs.le ENNReal.ofReal_ne_top).ne hDfin.ne)
      (ENNReal.inv_ne_top.mpr hv)
  have hQA : Q ^ (1 / r.toReal) ≤ ENNReal.ofReal ((Q ^ (1 / r.toReal)).toReal + 1) := by
    calc
      _ = ENNReal.ofReal ((Q ^ (1 / r.toReal)).toReal) :=
        (ENNReal.ofReal_toReal (ENNReal.rpow_lt_top_of_nonneg (by positivity) hQ).ne).symm
      _ ≤ _ := ENNReal.ofReal_le_ofReal (by linarith)
  refine ⟨(Q ^ (1 / r.toReal)).toReal + 1, by positivity, fun R hR f hf => ?_⟩
  have hRp : 0 < R := zero_lt_one.trans_le hR
  let w : E → ℝ≥0∞ := fun y => D (R⁻¹ • y)
  have hw : Measurable w := hD.comp (measurable_const_smul _)
  let scale : ℝ≥0∞ := ENNReal.ofReal (R ^ Module.finrank ℝ E)
  have hscale : scale ≠ 0 := (ENNReal.ofReal_pos.mpr (by positivity)).ne'
  have hst : scale ≠ ⊤ := ENNReal.ofReal_ne_top
  have hvol (x : E) : μ (ball x R) = scale * v := addHaar_ball_of_pos μ x hRp
  have hwint : (∫⁻ y, w y ∂μ) = scale * ∫⁻ y, D y ∂μ := by
    rw [show (∫⁻ y, w y ∂μ) = ∫⁻ y, D y ∂(Measure.map (R⁻¹ • ·) μ) by
      exact (lintegral_map hD (measurable_const_smul _)).symm]
    rw [map_addHaar_smul μ (inv_ne_zero hRp.ne'), lintegral_smul_measure, inv_pow, inv_inv,
      abs_of_pos (pow_pos hRp _)]
    rfl
  let F : E → ℝ≥0∞ := fun x => ‖f x‖ₑ ^ r.toReal
  have hF : Measurable F := hf.enorm.pow_const _
  let L : ℝ≥0∞ := ⨆ y : E, ∫⁻ x in ball y R, F x ∂μ
  let t : ℝ≥0∞ := scale * v
  have ht : t ≠ 0 := mul_ne_zero hscale hv
  have htt : t ≠ ⊤ := ENNReal.mul_ne_top hst hvt
  have hpt (x y : E) (hy : y ∈ ball x R) :
      ‖W (R⁻¹ • x)‖ₑ ^ r.toReal ≤ P * w y := by
    have hd : ‖R⁻¹ • y - R⁻¹ • x‖ < 1 := by
      rw [mem_ball, dist_eq_norm] at hy
      rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hRp),
        inv_mul_lt_iff₀ hRp, mul_one]
      exact hy
    have htri : ‖R⁻¹ • y‖ ≤ ‖R⁻¹ • y - R⁻¹ • x‖ + ‖R⁻¹ • x‖ := norm_le_norm_sub_add _ _
    have hm : (1 + ‖R⁻¹ • y‖) ^ m ≤ 2 ^ m * (1 + ‖R⁻¹ • x‖) ^ m := by
      rw [← mul_pow]
      exact pow_le_pow_left₀ (by positivity) (by linarith [norm_nonneg (R⁻¹ • x)]) m
    have hb : ‖W (R⁻¹ • x)‖ ≤ C * 2 ^ m * (1 + ‖R⁻¹ • y‖) ^ (-(m : ℝ)) := by
      rw [Real.rpow_neg (by positivity : 0 ≤ 1 + ‖R⁻¹ • y‖), Real.rpow_natCast, ← div_eq_mul_inv,
        le_div_iff₀ (by positivity)]
      calc
        _ ≤ (2 ^ m * (1 + ‖R⁻¹ • x‖) ^ m) * ‖W (R⁻¹ • x)‖ := by
          rw [mul_comm ‖W (R⁻¹ • x)‖]
          exact mul_le_mul_of_nonneg_right hm (norm_nonneg _)
        _ = 2 ^ m * ((1 + ‖R⁻¹ • x‖) ^ m * ‖W (R⁻¹ • x)‖) := mul_assoc ..
        _ ≤ _ := by rw [mul_comm C]; gcongr; exact hdecay _
    have heb : ‖W (R⁻¹ • x)‖ₑ ≤ ENNReal.ofReal (C * 2 ^ m) * w y := by
      rw [← ofReal_norm, ← ENNReal.ofReal_mul (by positivity)]
      exact ENNReal.ofReal_le_ofReal hb
    refine (ENNReal.rpow_le_rpow heb hrs.le).trans ?_
    rw [ENNReal.mul_rpow_of_nonneg _ _ hrs.le]
    refine mul_le_mul_right ?_ _
    calc
      w y ^ r.toReal ≤ w y ^ (1 : ℝ) := ENNReal.rpow_le_rpow_of_exponent_ge (hDle _) hsr
      _ = w y := ENNReal.rpow_one _
  have havg (x : E) :
      ‖W (R⁻¹ • x)‖ₑ ^ r.toReal ≤ P / t * ∫⁻ y in ball x R, w y ∂μ := by
    have h := lintegral_mono_ae (μ := μ.restrict (ball x R)) (f := fun _ => ‖W (R⁻¹ • x)‖ₑ ^ r.toReal)
      (g := fun y => P * w y) ((ae_restrict_mem isOpen_ball.measurableSet).mono fun y hy => hpt x y hy)
    rw [setLIntegral_const, lintegral_const_mul P hw, hvol] at h
    change ‖W (R⁻¹ • x)‖ₑ ^ r.toReal * t ≤ P * (∫⁻ y in ball x R, w y ∂μ) at h
    have hh := mul_le_mul_left h t⁻¹
    rw [ENNReal.mul_inv_cancel_right ht htt] at hh
    simpa only [div_eq_mul_inv, mul_right_comm P] using hh
  let J : E → E → ℝ≥0∞ := fun x y =>
    ({z : E × E | dist z.1 z.2 < R} : Set (E × E)).indicator
      (fun z => F z.1 * w z.2) (x, y)
  have hJ : Measurable (Function.uncurry J) :=
    ((hF.comp measurable_fst).mul (hw.comp measurable_snd)).indicator
      (isOpen_lt (continuous_fst.dist continuous_snd) continuous_const).measurableSet
  have hJx (x : E) : ∫⁻ y, J x y ∂μ = F x * ∫⁻ y in ball x R, w y ∂μ := by
    change (∫⁻ y, J x y ∂μ) = _
    have he : J x = (ball x R).indicator (fun y => F x * w y) := by
      funext y
      by_cases hy : y ∈ ball x R <;> simp_all [J, mem_ball, dist_comm]
    rw [he, lintegral_indicator isOpen_ball.measurableSet, lintegral_const_mul _ hw]
  have hJy (y : E) : ∫⁻ x, J x y ∂μ = (∫⁻ x in ball y R, F x ∂μ) * w y := by
    have he : (fun x => J x y) = (ball y R).indicator (fun x => F x * w y) := by
      funext x
      by_cases hx : x ∈ ball y R <;> simp_all [J, mem_ball]
    rw [he, lintegral_indicator isOpen_ball.measurableSet, lintegral_mul_const _ hF]
  have hJint : (∫⁻ x, ∫⁻ y, J x y ∂μ ∂μ) ≤ L * ∫⁻ y, w y ∂μ := by
    rw [lintegral_lintegral_swap hJ.aemeasurable, ← lintegral_const_mul L hw]
    exact lintegral_mono fun y => (hJy y).le.trans (mul_le_mul_left (le_iSup
      (fun z : E => ∫⁻ x in ball z R, F x ∂μ) y) _)
  have hcoef : P / t * (∫⁻ y, w y ∂μ) = Q := by
    rw [hwint, div_eq_mul_inv, show t = scale * v by rfl,
      ENNReal.mul_inv (Or.inl hscale) (Or.inl hst)]
    rw [show P * (scale⁻¹ * v⁻¹) * (scale * ∫⁻ y, D y ∂μ) =
      (scale⁻¹ * scale) * (P * (∫⁻ y, D y ∂μ) * v⁻¹) by ac_rfl,
      ENNReal.inv_mul_cancel hscale hst, one_mul]
    rfl
  have hmass : (∫⁻ x, ‖W (R⁻¹ • x) * f x‖ₑ ^ r.toReal ∂μ) ≤ Q * L := by
    calc
      _ ≤ ∫⁻ x, P / t * ∫⁻ y, J x y ∂μ ∂μ := lintegral_mono fun x => by
        rw [enorm_mul, ENNReal.mul_rpow_of_nonneg _ _ hrs.le, hJx, ← mul_assoc, mul_right_comm (P / t)]
        exact mul_le_mul_left (havg x) _
      _ = P / t * (∫⁻ x, ∫⁻ y, J x y ∂μ ∂μ) :=
        lintegral_const_mul _ hJ.lintegral_prod_right'
      _ ≤ P / t * (L * ∫⁻ y, w y ∂μ) := mul_le_mul_right hJint _
      _ = _ := by rw [mul_left_comm, hcoef, mul_comm]
  let Z : ℝ≥0∞ := ⨆ y : E, eLpNorm f r (μ.restrict (ball y R))
  have hL : L ≤ Z ^ r.toReal := by
    refine iSup_le fun y => ?_
    have hy := ENNReal.rpow_le_rpow
      (le_iSup (fun z => eLpNorm f r (μ.restrict (ball z R))) y) hrs.le
    rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrt, ← ENNReal.rpow_mul,
      one_div, inv_mul_cancel₀ hrs.ne', ENNReal.rpow_one] at hy
    exact hy
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal hr0 hrt]
  change _ ≤ _ * Z
  refine (ENNReal.rpow_le_rpow (hmass.trans (mul_le_mul_right hL Q)) (by positivity)).trans ?_
  rw [ENNReal.mul_rpow_of_nonneg _ _ (by positivity), ← ENNReal.rpow_mul,
    one_div, mul_inv_cancel₀ hrs.ne', ENNReal.rpow_one]
  simpa only [one_div] using mul_le_mul_left hQA Z

theorem OMA.solution : OMA.R_mo_294500_R1_H4_R1_H4_R1_H3_R1_H3_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro n
  exact localized_bound (volume : Measure (OMA.S_mo_294500.Space n))
