import OMAStatements.S_arxiv_2310_09288
import Mathlib

namespace OMA_H_O
open MeasureTheory Real

variable {α : Type} [MeasurableSpace α] (μ : Measure α)

lemma nrm (f : α → ℝ) (r : ℝ) (hr : 0 < r) :
    eLpNorm f (ENNReal.ofReal r) μ = (∫⁻ x, ‖f x‖ₑ ^ r ∂μ) ^ (1 / r) := by
  rw [eLpNorm_eq_lintegral_rpow_enorm_toReal (by simpa) ENNReal.ofReal_ne_top, ENNReal.toReal_ofReal hr.le]

lemma nrm2 (f : α → ℝ) :
    eLpNorm f 2 μ ^ 2 = ∫⁻ x, ‖f x‖ₑ ^ 2 ∂μ := by
  simpa using eLpNorm_nnreal_pow_eq_lintegral (μ := μ) (f := f) (p := 2) two_ne_zero

lemma alg {N W G P : ENNReal} {e M C θ u : ℝ} (hM : 0 ≤ M) (hC : 0 < C) (hu : 0 < u)
    (h0 : 0 < θ) (hN : N ≠ ⊤)
    (hsm : u ^ 2 + M * (C * u ^ θ) ^ 2 < e)
    (hP : P ≤ ENNReal.ofReal C * N ^ (1 - θ) * G ^ θ)
    (h : ENNReal.ofReal e * N ^ 2 ≤ W ^ 2 + ENNReal.ofReal M * P ^ 2) :
    N ≤ ENNReal.ofReal u⁻¹ * (W + G) := by
  by_contra! hcon
  have hX : W + G ≤ ENNReal.ofReal u * N := by
    calc W + G = ENNReal.ofReal u * (ENNReal.ofReal u⁻¹ * (W + G)) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul hu.le, mul_inv_cancel₀ hu.ne']; simp
      _ ≤ _ := by gcongr
  have hNpos := zero_le.trans_lt hcon
  have hP2 : P ≤ ENNReal.ofReal (C * u ^ θ) * N := by
    calc P ≤ ENNReal.ofReal C * N ^ (1 - θ) * (ENNReal.ofReal u * N) ^ θ := by
          refine hP.trans ?_
          gcongr
          exact le_add_self.trans hX
      _ = _ := by
          rw [ENNReal.mul_rpow_of_nonneg _ _ h0.le, mul_mul_mul_comm, ← ENNReal.rpow_add _ _ hNpos.ne' hN,
            sub_add_cancel, ENNReal.rpow_one, ENNReal.ofReal_mul hC.le, ENNReal.ofReal_rpow_of_pos hu]
  have h3 : ENNReal.ofReal e * N ^ 2 ≤ ENNReal.ofReal (u ^ 2 + M * (C * u ^ θ) ^ 2) * N ^ 2 := by
    calc _ ≤ (ENNReal.ofReal u * N) ^ 2 + ENNReal.ofReal M * (ENNReal.ofReal (C * u ^ θ) * N) ^ 2 := by
          refine h.trans ?_
          gcongr
          exact le_self_add.trans hX
      _ = _ := by
          rw [ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_mul hM,
            ENNReal.ofReal_pow hu.le, ENNReal.ofReal_pow (by positivity)]
          ring
  have h4 := (ENNReal.mul_le_mul_iff_left (pow_ne_zero 2 hNpos.ne') (ENNReal.pow_ne_top hN)).1 h3
  rw [ENNReal.ofReal_le_ofReal_iff (by positivity)] at h4
  linarith

lemma ex (e M C θ : ℝ) (he : 0 < e) (h0 : 0 < θ) :
    ∃ u : ℝ, 0 < u ∧ u ^ 2 + M * (C * u ^ θ) ^ 2 < e := by
  have hc : Continuous (fun u : ℝ => u ^ 2 + M * (C * u ^ θ) ^ 2) := by
    have := Real.continuous_rpow_const h0.le
    fun_prop
  refine (hc.continuousAt.eventually_lt continuousAt_const ?_).exists_gt
  simpa [Real.zero_rpow h0.ne'] using he

end OMA_H_O

open MeasureTheory Real OMA_H_O in
theorem OMA.solution : type_of% @OMA.S_arxiv_2310_09288.main := by
  constructor
  · intro d hd p e C M hp he hC hM
    have hd2 : (2:ℝ) ≤ d := by obtain rfl | rfl := hd <;> norm_num
    have hp1 : 1 < p := by linarith
    have h0 : 0 < (d:ℝ) / (2 * p) := by positivity
    obtain ⟨u, hu, hsm⟩ := ex e M C _ he h0
    refine ⟨u⁻¹, by positivity, fun α _ μ η z G hη hz hnn hc2 hfin hGN => alg hM hC hu h0 hfin hsm hGN ?_⟩
    have hηm := hη.aemeasurable
    have hzm := hz.aemeasurable
    have hpm := sub_pos.2 hp1
    have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ (q := p / (p - 1)) (.conjExponent hp1)
      (f := fun x => ‖max (e - η x) 0‖ₑ) (g := fun x => ‖z x‖ₑ ^ 2) (by fun_prop) (by fun_prop)
    have hzz : (∫⁻ x, (‖z x‖ₑ ^ 2) ^ (p / (p - 1)) ∂μ) ^ (1 / (p / (p - 1)))
        = eLpNorm z (ENNReal.ofReal (2 * p / (p - 1))) μ ^ 2 := by
      rw [nrm μ z _ (by positivity)]
      simp_rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul]
      ring_nf
    rw [← nrm μ _ p (by linarith), hzz] at hH
    rw [nrm2 μ z, nrm2 μ, ← lintegral_const_mul'' _ (by fun_prop)]
    calc _ ≤ ∫⁻ x, (‖√(η x) * z x‖ₑ ^ 2 + ‖max (e - η x) 0‖ₑ * ‖z x‖ₑ ^ 2) ∂μ := by
          refine lintegral_mono_ae (hnn.mono fun x hx => ?_)
          rw [enorm_mul, mul_pow, Real.enorm_of_nonneg (Real.sqrt_nonneg _),
            ← ENNReal.ofReal_pow (Real.sqrt_nonneg _), Real.sq_sqrt hx,
            Real.enorm_of_nonneg (le_max_right _ _), ← add_mul,
            ← ENNReal.ofReal_add hx (le_max_right _ _)]
          gcongr
          linarith [le_max_left (e - η x) 0]
      _ = _ := lintegral_add_left' (by fun_prop) _
      _ ≤ _ := by
          gcongr
          exact hH.trans (by gcongr)
  · intro δ C M hδ hC hM
    refine ⟨C * (√M + 1 / √δ + 1), by positivity, ?_⟩
    intro α _ μ η z G hη hz hnn hpos hc1 hLe
    have hηm := hη.aemeasurable
    have hzm := hz.aemeasurable
    have hA : eLpNorm (fun x => if η x ≥ δ then z x else 0) 2 μ ≤
            ENNReal.ofReal (1 / √δ) * eLpNorm (fun x => √(η x) * z x) 2 μ := by
      refine eLpNorm_le_mul_eLpNorm_of_ae_le_mul (ae_of_all _ fun x => ?_) _
      split_ifs with h
      · rw [norm_mul, Real.norm_of_nonneg (Real.sqrt_nonneg _), one_div, le_inv_mul_iff₀ (by positivity)]
        gcongr
      · rw [norm_zero]; positivity
    have hB : eLpNorm (fun x => if η x < δ then z x else 0) 1 μ ≤
            eLpNorm (fun x => √(η x) * z x) 2 μ * ENNReal.ofReal √M := by
      rw [eLpNorm_one_eq_lintegral_enorm] at hc1 ⊢
      have hH := ENNReal.lintegral_mul_le_Lp_mul_Lq μ Real.HolderConjugate.two_two
        (f := fun x => ‖√(η x) * z x‖ₑ) (g := fun x => ENNReal.ofReal √(if η x < δ then (η x)⁻¹ else 0))
        (by fun_prop) ((measurable_inv.ite measurableSet_Iio measurable_const :
          Measurable fun t : ℝ => if t < δ then t⁻¹ else 0).comp_aemeasurable hηm).sqrt.ennreal_ofReal
      rw [← nrm μ _ 2 (by norm_num), show ENNReal.ofReal 2 = 2 by simp] at hH
      refine le_trans ?_ (hH.trans ?_)
      · refine lintegral_mono_ae (hpos.mono fun x hx => ?_)
        simp only [Pi.mul_apply]
        split_ifs with h
        · have := hx h
          rw [← Real.enorm_of_nonneg (Real.sqrt_nonneg _), ← enorm_mul, Real.sqrt_inv]
          apply le_of_eq
          congr 1
          field_simp
        · simp
      · gcongr
        rw [Real.sqrt_eq_rpow, ← ENNReal.ofReal_rpow_of_nonneg hM (by norm_num)]
        gcongr
        refine le_trans (lintegral_mono_ae ?_) hc1
        filter_upwards [hnn] with x hx
        have hi : 0 ≤ (if η x < δ then (η x)⁻¹ else 0) := by split_ifs <;> positivity
        rw [Real.enorm_of_nonneg hi, ENNReal.ofReal_rpow_of_nonneg (Real.sqrt_nonneg _) (by norm_num),
          Real.rpow_two, Real.sq_sqrt hi]
    refine ⟨hA, hB, hLe.trans ?_⟩
    rw [ENNReal.ofReal_mul hC.le, mul_assoc, ENNReal.ofReal_add (by positivity) (by positivity),
      ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_one]
    gcongr
    set W := eLpNorm (fun x => √(η x) * z x) 2 μ
    calc _ ≤ W * ENNReal.ofReal √M + ENNReal.ofReal (1 / √δ) * W + G +
          (W + (ENNReal.ofReal √M + ENNReal.ofReal (1 / √δ)) * G) := le_add_right (by gcongr)
      _ = _ := by ring
