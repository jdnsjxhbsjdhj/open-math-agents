import OMAStatements.S_mo_146837
import Mathlib

namespace OMA_Helpers
open OMA.S_mo_146837 Filter Topology MeasureTheory

lemma ii {F : ℝ → ℝ} {k₀ : ℝ} (hF : Forcing F k₀) (a b : ℝ) : IntervalIntegrable F volume a b :=
  (hF.2.2.1 a).symm.trans (hF.2.2.1 b)

lemma flux_split {F : ℝ → ℝ} {k₀ : ℝ} (hF : Forcing F k₀) (a b : ℝ) :
    flux F b = flux F a + ∫ q in a..b, F q :=
  (intervalIntegral.integral_add_adjacent_intervals (ii hF 0 a) (ii hF a b)).symm

lemma flux_mono {F : ℝ → ℝ} {k₀ : ℝ} (hF : Forcing F k₀) : Monotone (flux F) := by
  intro a b hab
  rw [flux_split hF a b]
  have := intervalIntegral.integral_nonneg (μ := volume) hab (fun u _ => hF.2.1 u)
  linarith

lemma flux_pos {F : ℝ → ℝ} {k₀ k : ℝ} (hF : Forcing F k₀) (h : k₀ ≤ k) : 0 < flux F k :=
  hF.2.2.2.trans_le (flux_mono hF h)

lemma rg_eq (C : ℝ) (F : ℝ → ℝ) (h b k : ℝ) (hb : 0 < b) (hk : 0 < k) :
    rg h b (enSpec C F) k
      = b ^ (h - 5 / 3) * (C * flux F (b * k) ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ)) := by
  unfold rg enSpec
  rw [Real.mul_rpow hb.le hk.le, sub_eq_add_neg, Real.rpow_add hb]
  ring

lemma rg_eq' (C : ℝ) (F : ℝ → ℝ) (b k : ℝ) (hb : 0 < b) (hk : 0 < k) :
    rg (5 / 3) b (enSpec C F) k = C * flux F (b * k) ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ) := by
  rw [rg_eq C F _ b k hb hk]; simp

lemma tmul {k : ℝ} (hk : 0 < k) : Tendsto (fun b : ℝ => b * k) atTop atTop :=
  tendsto_id.atTop_mul_const hk

lemma flux_top {F : ℝ → ℝ} {k₀ : ℝ} (hF : Forcing F k₀) (h : ¬ IntegrableOn F (Set.Ioi 0)) :
    Tendsto (flux F) atTop atTop := by
  rcases tendsto_atTop_of_monotone (flux_mono hF) with h1 | ⟨l, hl⟩
  · exact h1
  · exfalso
    apply h
    refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (b := fun x : ℝ => x) l 0
      (fun i => (hF.2.2.1 i).1) tendsto_id ?_
    refine hl.congr fun x => ?_
    unfold flux
    simp only [Real.norm_eq_abs, abs_of_nonneg (hF.2.1 _)]

lemma rg_top {C : ℝ} {F : ℝ → ℝ} {k : ℝ} (hC : 0 < C) (hk : 0 < k)
    (h : Tendsto (flux F) atTop atTop) :
    Tendsto (fun b => C * flux F (b * k) ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ)) atTop atTop := by
  have h1 := (tendsto_rpow_atTop (show (0:ℝ) < 2 / 3 by norm_num)).comp (h.comp (tmul hk))
  exact (h1.const_mul_atTop hC).atTop_mul_const (Real.rpow_pos_of_pos hk _)

lemma run {C : ℝ} {F : ℝ → ℝ} {k₀ k : ℝ} (hC : 0 < C) (hF : Forcing F k₀) (hk : k₀ ≤ k)
    (hc : ContinuousAt F k) : HasDerivAt (fun s => Real.log (enSpec C F (Real.exp s)))
        (-(5 / 3) + 2 / 3 * (k * F k / flux F k)) (Real.log k) := by
  have hk0 : 0 < k := hF.1.trans_le hk
  have hp := flux_pos hF hk
  have hm : StronglyMeasurableAtFilter F (𝓝 k) volume :=
    ⟨Set.Ioc (k - 1) (k + 1), Ioc_mem_nhds (by linarith) (by linarith),
      (ii hF (k - 1) (k + 1)).1.aestronglyMeasurable⟩
  have h1 : HasDerivAt (flux F) (F k) k :=
    intervalIntegral.integral_hasDerivAt_right (hF.2.2.1 k) hm hc
  have h2 : HasDerivAt (fun s => flux F (Real.exp s)) (F k * k) (Real.log k) := by
    have h3 := Real.hasDerivAt_exp (Real.log k)
    rw [Real.exp_log hk0] at h3
    refine HasDerivAt.comp (Real.log k) (h₂ := flux F) ?_ h3
    rw [Real.exp_log hk0]; exact h1
  have h4 := h2.log (by rw [Real.exp_log hk0]; exact hp.ne')
  rw [Real.exp_log hk0] at h4
  have h5 := ((h4.const_mul (2 / 3)).const_add (Real.log C)).add
    ((hasDerivAt_id (Real.log k)).const_mul (-(5 / 3)))
  have h6 : ∀ᶠ s in 𝓝 (Real.log k), 0 < flux F (Real.exp s) :=
    h2.continuousAt.eventually_const_lt (by simpa [Real.exp_log hk0] using hp)
  refine (h5.congr_of_eventuallyEq ?_).congr_deriv ?_
  · filter_upwards [h6] with s hs
    have e := Real.exp_pos s
    unfold enSpec
    rw [Real.log_mul (by positivity) (by positivity), Real.log_mul hC.ne' (by positivity),
      Real.log_rpow hs, Real.log_rpow e, Real.log_exp]
    simp
  · ring

lemma flux_tail {F : ℝ → ℝ} {k₀ a y q : ℝ} (hF : Forcing F k₀)
    (ht : ∀ q, k₀ ≤ q → F q = a * q ^ (-y)) (hq : k₀ ≤ q) :
    flux F q = flux F k₀ + a * ∫ x in k₀..q, x ^ (-y) := by
  rw [flux_split hF k₀ q, ← intervalIntegral.integral_const_mul]
  congr 1
  apply intervalIntegral.integral_congr
  intro x hx
  rw [Set.uIcc_of_le hq] at hx
  exact ht x hx.1

lemma flux_lt {F : ℝ → ℝ} {k₀ a y : ℝ} (hF : Forcing F k₀) (hy : y < 1)
    (ht : ∀ q, k₀ ≤ q → F q = a * q ^ (-y)) :
    Tendsto (fun q => flux F q / q ^ (1 - y)) atTop (𝓝 (a / (1 - y))) := by
  have h1 : Tendsto (fun q : ℝ => (flux F k₀ - a * k₀ ^ (1 - y) / (1 - y)) / q ^ (1 - y)
      + a / (1 - y)) atTop (𝓝 (0 + a / (1 - y))) :=
    ((tendsto_rpow_atTop (by linarith)).const_div_atTop _).add_const _
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop k₀] with q hq
  have hq0 : 0 < q := hF.1.trans_le hq
  have := Real.rpow_pos_of_pos hq0 (1 - y)
  have hy' : 1 - y ≠ 0 := by linarith
  rw [flux_tail hF ht hq, integral_rpow (Or.inl (by linarith)), show -y + 1 = 1 - y by ring]
  field_simp
  ring

lemma flux_log {F : ℝ → ℝ} {k₀ a k : ℝ} (hF : Forcing F k₀) (hk : 0 < k)
    (ht : ∀ q, k₀ ≤ q → F q = a * q ^ (-(1:ℝ))) :
    Tendsto (fun b => flux F (b * k) / Real.log b) atTop (𝓝 a) := by
  have h1 : Tendsto (fun b : ℝ => (flux F k₀ + a * (Real.log k - Real.log k₀)) / Real.log b
      + a) atTop (𝓝 (0 + a)) :=
    (Real.tendsto_log_atTop.const_div_atTop _).add_const _
  rw [zero_add] at h1
  refine h1.congr' ?_
  filter_upwards [(tmul hk).eventually_ge_atTop k₀, eventually_gt_atTop 1] with b hq hb
  have hb0 : 0 < b := by linarith
  have hl := Real.log_pos hb
  have hk0 := hF.1
  rw [flux_tail hF ht hq]
  simp only [Real.rpow_neg_one]
  rw [integral_inv_of_pos hk0 (by positivity), Real.log_div (by positivity) hk0.ne',
    Real.log_mul hb0.ne' hk.ne']
  field_simp
  ring

lemma rg_log {C : ℝ} {F : ℝ → ℝ} {k₀ a k : ℝ} (hF : Forcing F k₀) (hk : 0 < k)
    (ht : ∀ q, k₀ ≤ q → F q = a * q ^ (-(1:ℝ))) :
    Tendsto (fun b => rg (5 / 3) b (enSpec C F) k / Real.log b ^ (2 / 3 : ℝ)) atTop
      (𝓝 (C * a ^ (2 / 3 : ℝ) * k ^ (-(5 / 3) : ℝ))) := by
  have h1 := (((flux_log hF hk ht).rpow_const (p := 2 / 3)
    (Or.inr (by norm_num))).const_mul C).mul_const (k ^ (-(5 / 3) : ℝ))
  refine h1.congr' ?_
  filter_upwards [(tmul hk).eventually_ge_atTop k₀, eventually_gt_atTop 1] with b hq hb
  rw [rg_eq' C F b k (by linarith) hk, Real.div_rpow (flux_pos hF hq).le (Real.log_pos hb).le]
  ring

end OMA_Helpers

open OMA.S_mo_146837 OMA_Helpers Filter Topology MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_146837.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro h b c k E hb hc
    unfold rg
    rw [Real.mul_rpow hb.le hc.le, show c * (b * k) = b * c * k by ring]
    ring
  · intro h E
    constructor
    · intro H k hk
      have h1 := H k 1 hk one_pos
      unfold rg at h1
      have := Real.rpow_pos_of_pos hk h
      rw [← h1, Real.rpow_neg hk.le, mul_one]
      field_simp
    · intro H b k hb hk
      unfold rg
      have := Real.rpow_pos_of_pos hb h
      rw [H _ (mul_pos hb hk), H k hk, Real.mul_rpow hb.le hk.le, Real.rpow_neg hb.le]
      field_simp
  intro C F k₀ hC hF
  refine ⟨fun k hk hc => run hC hF hk hc, ?_, ?_, ?_, ?_, ?_⟩
  · intro k₁ hz b k hb hk h0 h1
    rw [rg_eq' C F b k hb hk, flux_split hF k₁ (b * k)]
    have : ∫ q in k₁..(b * k), F q = 0 := by
      apply intervalIntegral.integral_zero_ae
      refine Eventually.of_forall fun x hx => ?_
      rw [Set.uIoc_of_le h1] at hx
      exact hz x hx.1.le
    rw [this, add_zero]
  · intro hi
    exact hF.2.2.2.trans_le ((flux_mono hF).ge_of_tendsto
      (intervalIntegral_tendsto_integral_Ioi 0 hi tendsto_id) k₀)
  · intro hi k hk
    have h1 := (((intervalIntegral_tendsto_integral_Ioi 0 hi (tmul hk)).rpow_const (p := 2 / 3)
      (Or.inr (by norm_num))).const_mul C).mul_const (k ^ (-(5 / 3) : ℝ))
    refine h1.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [rg_eq' C F b k hb hk, flux]
  · intro hi k hk
    refine (rg_top hC hk (flux_top hF hi)).congr' ?_
    filter_upwards [eventually_gt_atTop 0] with b hb
    rw [rg_eq' C F b k hb hk]
  intro a y ha ht
  refine ⟨?_, ?_, ?_⟩
  · intro hy
    rw [← Set.Ioc_union_Ioi_eq_Ioi hF.1.le]
    refine (hF.2.2.1 k₀).1.union ?_
    refine IntegrableOn.congr_fun (((integrableOn_Ioi_rpow_of_lt (by linarith : -y < -1)
      hF.1)).const_mul a) (fun x hx => (ht x (le_of_lt hx)).symm) measurableSet_Ioi
  · intro hy k hk
    have h1 := ((((flux_lt hF hy ht).comp (tmul hk)).rpow_const (p := 2 / 3)
      (Or.inr (by norm_num))).const_mul C).mul_const (k ^ (-(5 / 3 - 2 / 3 * (1 - y))))
    refine h1.congr' ?_
    filter_upwards [(tmul hk).eventually_ge_atTop k₀, eventually_gt_atTop 0] with b hq hb
    have hbk := mul_pos hb hk
    simp only [Function.comp]
    rw [rg_eq C F _ b k hb hk, Real.div_rpow (flux_pos hF hq).le (by positivity),
      ← Real.rpow_mul hbk.le, Real.mul_rpow hb.le hk.le,
      show 5 / 3 - 2 / 3 * (1 - y) - 5 / 3 = -((1 - y) * (2 / 3)) by ring,
      show -(5 / 3 - 2 / 3 * (1 - y)) = -(5 / 3) + (1 - y) * (2 / 3) by ring,
      Real.rpow_add hk, Real.rpow_neg hb.le]
    have := Real.rpow_pos_of_pos hb ((1 - y) * (2 / 3))
    have := Real.rpow_pos_of_pos hk ((1 - y) * (2 / 3))
    field_simp
  · rintro rfl
    refine ⟨fun k hk => rg_log hF hk ht, ?_⟩
    intro h k L hk hL hT
    rcases le_or_gt (5 / 3) h with hh | hh
    · have hft : Tendsto (flux F) atTop atTop := by
        have h2 := (flux_log hF one_pos ht).pos_mul_atTop ha Real.tendsto_log_atTop
        refine h2.congr' ?_
        filter_upwards [eventually_gt_atTop 1] with b hb
        have := Real.log_pos hb
        rw [mul_one]
        field_simp
      refine not_tendsto_nhds_of_tendsto_atTop (tendsto_atTop_mono' _ ?_ (rg_top hC hk hft)) L hT
      filter_upwards [(tmul hk).eventually_ge_atTop k₀, eventually_ge_atTop 1] with b hq hb
      rw [rg_eq C F _ b k (by linarith) hk]
      have := flux_pos hF hq
      exact le_mul_of_one_le_left (by positivity) (Real.one_le_rpow hb (by linarith))
    · apply hL
      refine tendsto_nhds_unique hT ?_
      have h1 := (isLittleO_log_rpow_rpow_atTop (2 / 3)
        (show 0 < 5 / 3 - h by linarith)).tendsto_div_nhds_zero
      have h2 := h1.mul (rg_log (C := C) hF hk ht)
      rw [zero_mul] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_gt_atTop 1] with b hb
      have hb0 : 0 < b := by linarith
      have := Real.rpow_pos_of_pos (Real.log_pos hb) (2 / 3)
      have := Real.rpow_pos_of_pos hb0 (5 / 3 - h)
      rw [rg_eq C F h b k hb0 hk, rg_eq' C F b k hb0 hk,
        show h - 5 / 3 = -(5 / 3 - h) by ring, Real.rpow_neg hb0.le]
      field_simp
