import OMAReductions.R_arxiv_2102_02606_R1
import Mathlib

open OMA.S_arxiv_2102_02606 MeasureTheory Filter in
theorem OMA.solution : OMA.R_arxiv_2102_02606_R1.H2 := by
  intro μ α q hμ ha hs hd hq hm A _
  have rp : ∀ p ∈ Set.Icc α (1-α), 0 < rateRatio p := fun p hp =>
    div_pos (by linarith [hp.2]) (ha.trans_le hp.1)
  let f := fun p => rateRatio p ^ (q/2)
  have hi : ∫ p, f p ^ 2 ∂μ = 1 := (integral_congr_ae (hs.mono fun p hp => by
    rw [sq, ← Real.rpow_add (rp p hp), add_halves]; rfl)).trans hm
  have hi2 := Integrable.of_integral_ne_zero (hi.trans_ne one_ne_zero)
  have hif : Integrable f μ :=
    ((memLp_two_iff_integrable_sq
      (((measurable_const_sub 1).div measurable_id).pow_const _).aestronglyMeasurable).2 hi2).integrable one_le_two
  have hn : 0 ≤ᵐ[μ] f := hs.mono fun p hp => Real.rpow_nonneg (rp p hp).le _
  have hc0 : 0 < ∫ p, f p ∂μ := (integral_nonneg_of_ae hn).lt_of_ne fun h => one_ne_zero <|
    hi.symm.trans <| integral_eq_zero_of_ae <|
      ((integral_eq_zero_iff_of_nonneg_ae hn hif).1 h.symm).mono fun p hp => by simp [hp]
  have h2 := hif.const_mul 2
  have h3 := hi2.fun_add (integrable_const 1)
  have hle : ∀ p, 2 * f p ≤ f p ^ 2 + 1 := fun p => by nlinarith [sq_nonneg (f p - 1)]
  have hc1 : ∫ p, f p ∂μ < 1 := by
    have := (integral_mono h2 h3 hle).lt_of_ne fun e => hd.ne <| integral_eq_zero_of_ae <| by
      filter_upwards [(integral_eq_iff_of_ae_le h2 h3 (ae_of_all _ hle)).1 e, hs] with p h hp
      simpa [show rateRatio p ^ (q/2) = 1 from show f p = 1 by nlinarith, hq.ne'] using
        Real.log_rpow (rp p hp) (q/2)
    simp [integral_const_mul, integral_add hi2 (integrable_const 1), hi] at this
    linarith
  have hneg := Real.log_neg hc0 hc1
  have hlim := ENNReal.tendsto_ofReal tendsto_inv_atTop_nhds_zero_nat
  rw [ENNReal.ofReal_zero] at hlim
  refine tendsto_nhds_bot_mono hlim ?_
  filter_upwards [eventually_gt_atTop 1, tendsto_natCast_atTop_atTop.eventually
    ((Real.tendsto_log_atTop.atTop_mul_const (neg_pos.2 hneg)).eventually_ge_atTop (A+3))] with N hN hL
  let ν := Measure.pi fun _ : Fin N => μ
  have gs : ∀ᵐ ω ∂ν, ∀ i, ω i ∈ Set.Icc α (1-α) :=
    Measure.ae_pi_le_pi (eventually_pi fun _ => hs)
  let F := fun x y (ω : Fin N → ℝ) => (N:ℝ)^A * ∏ i ∈ Finset.Ico x y, f (ω i)
  let bad := fun z : Fin N × Fin N =>
    {ω | Real.log N ^ 2 ≤ ((z.2 - z.1 : ℕ):ℝ) ∧ 1 < F z.1 z.2 ω}
  have bound : ∀ x y, ν.real (bad (x, y)) ≤ ((N:ℝ)^3)⁻¹ := fun x y => by
    by_cases h : Real.log N ^ 2 ≤ ((y - x : ℕ):ℝ)
    · have hi : ∫ ω, F x y ω ∂ν = (N:ℝ)^A * (∫ p, f p ∂μ)^(y - x : ℕ) := by
        have := integral_fintype_prod_eq_prod (μ := fun _ => μ)
          fun i t => if i ∈ Finset.Ico x y then f t else 1
        simp only [Finset.prod_ite_mem_eq] at this
        rw [integral_const_mul, this, ← Fin.card_Ico, ← Finset.prod_const,
          ← Finset.prod_ite_mem_eq (Finset.Ico x y)]
        congr 1
        exact Finset.prod_congr rfl fun i _ => by split_ifs <;> simp
      have ht := mul_meas_ge_le_integral_of_nonneg (f := F x y) (gs.mono fun ω hw => mul_nonneg
        (by positivity) (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (rp _ (hw i)).le _))
        (.of_integral_ne_zero (hi.trans_ne (by positivity))) 1
      rw [one_mul, hi] at ht
      refine le_trans (measureReal_mono ?_) (ht.trans ?_)
      · exact fun ω hw => hw.2.le
      rw [← Real.log_le_log_iff (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_rpow (by positivity),
        Real.log_pow, Real.log_inv, Real.log_pow]
      push_cast
      nlinarith [mul_le_mul_of_nonneg_right hL (Real.log_pos (Nat.one_lt_cast.2 hN)).le,
        mul_le_mul_of_nonpos_right h hneg.le]
    · simp [bad, h]
  refine (measure_mono_ae (t := ⋃ z, bad z) (gs.mono fun ω hw h => ?_)).trans ?_
  · exact not_not.1 fun hno =>
      h ⟨hw, fun x y hxy => not_lt.1 fun hgt => hno (Set.mem_iUnion.2 ⟨(x, y), hxy, hgt⟩)⟩
  rw [← ofReal_measureReal]
  exact ENNReal.ofReal_le_ofReal ((measureReal_iUnion_fintype_le _).trans
    ((Finset.sum_le_sum fun z _ => bound z.1 z.2).trans_eq (by simp; field_simp)))
