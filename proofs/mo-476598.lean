import OMAStatements.S_mo_476598

namespace OMA.S_mo_476598_Proof

open Complex Filter MeasureTheory
open scoped Real Topology

private lemma collatzKernel_zero_right (w : ℂ) :
    OMA.S_mo_476598.collatzKernel w 0 = w + 1 := by
  simp [OMA.S_mo_476598.collatzKernel]

private lemma norm_circleMap_sub_le (θ θ₀ : ℝ) :
    ‖circleMap 0 1 θ - circleMap 0 1 θ₀‖ ≤ |θ - θ₀| := by
  have h1 : circleMap 0 1 θ - circleMap 0 1 θ₀ =
      Complex.exp (((θ + θ₀) / 2 : ℝ) * Complex.I) *
        (2 * Complex.I * Complex.sin ((θ - θ₀) / 2 : ℝ)) := by
    rw [circleMap_zero, circleMap_zero, Complex.sin]
    simp only [Complex.ofReal_one, one_mul]
    have hmul :
        Complex.exp (((θ + θ₀) / 2 : ℝ) * Complex.I) *
          (2 * Complex.I *
            ((Complex.exp (-(((θ - θ₀) / 2 : ℝ) : ℂ) * Complex.I) -
              Complex.exp (((θ - θ₀) / 2 : ℝ) * Complex.I)) * Complex.I / 2)) =
        Complex.exp (((θ + θ₀) / 2 : ℝ) * Complex.I) *
          (Complex.exp (((θ - θ₀) / 2 : ℝ) * Complex.I) -
            Complex.exp (-(((θ - θ₀) / 2 : ℝ) : ℂ) * Complex.I)) := by
      ring_nf
      simp [Complex.I_sq]
    rw [hmul, mul_sub, ← Complex.exp_add, ← Complex.exp_add]
    congr 2 <;> push_cast <;> ring
  rw [h1, norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul, norm_mul, norm_mul,
    Complex.norm_ofNat, Complex.norm_I, mul_one, ← Complex.ofReal_sin, Complex.norm_real,
    Real.norm_eq_abs]
  calc
    2 * |Real.sin ((θ - θ₀) / 2)| ≤ 2 * |(θ - θ₀) / 2| :=
      mul_le_mul_of_nonneg_left Real.abs_sin_le_abs (by norm_num : (0 : ℝ) ≤ 2)
    _ = |θ - θ₀| := by
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      ring

private lemma exists_angle_Ioo {w : ℂ} (hw : ‖w‖ = 1) (hw1 : w ≠ 1) :
    ∃ θ₀ ∈ Set.Ioo 0 (2 * Real.pi), circleMap 0 1 θ₀ = w := by
  have hexp : Complex.exp (Complex.arg w * Complex.I) = w := by
    have h := Complex.norm_mul_exp_arg_mul_I w
    rw [hw] at h
    simpa using h
  have harg_gt : -Real.pi < Complex.arg w := Complex.neg_pi_lt_arg w
  have harg_le : Complex.arg w ≤ Real.pi := Complex.arg_le_pi w
  by_cases hpos : 0 < Complex.arg w
  · refine ⟨Complex.arg w, ⟨hpos, by linarith [Real.pi_pos]⟩, ?_⟩
    simpa [circleMap_zero] using hexp
  · have hneg : Complex.arg w < 0 := by
      refine lt_of_le_of_ne (le_of_not_gt hpos) ?_
      intro hzero
      rw [hzero, Complex.ofReal_zero, zero_mul, Complex.exp_zero] at hexp
      exact hw1 hexp.symm
    refine ⟨Complex.arg w + 2 * Real.pi, ⟨by linarith [Real.pi_pos], by linarith⟩, ?_⟩
    rw [circleMap_zero]
    simp only [Complex.ofReal_one, one_mul, Complex.ofReal_add, Complex.ofReal_mul,
      Complex.ofReal_ofNat]
    rw [add_mul, Complex.exp_add, Complex.exp_two_pi_mul_I, mul_one]
    exact hexp

private lemma circleMap_ne_of_Ioo_dist {θ θ₀ : ℝ} (hpos : 0 < θ - θ₀) (hlt : θ - θ₀ < 2 * Real.pi) :
    circleMap 0 1 θ ≠ circleMap 0 1 θ₀ := by
  intro heq
  rw [circleMap_zero, circleMap_zero] at heq
  simp only [Complex.ofReal_one, one_mul] at heq
  have h1 : Complex.exp ((θ - θ₀ : ℝ) * Complex.I) = 1 := by
    rw [Complex.ofReal_sub, sub_mul, Complex.exp_sub, heq, div_self (Complex.exp_ne_zero _)]
  rw [Complex.exp_eq_one_iff] at h1
  rcases h1 with ⟨n, hn⟩
  have hreal : θ - θ₀ = n * (2 * Real.pi) := by
    have h2 : ((θ - θ₀ : ℝ) : ℂ) * Complex.I = ((n * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      rw [hn]
      push_cast
      ring
    exact Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
  have hpi : 0 < 2 * Real.pi := by positivity
  have hn0 : (0 : ℝ) < n := by nlinarith
  have hn1 : (n : ℝ) < 1 := by nlinarith
  have hn_pos : (0 : ℤ) < n := by exact_mod_cast hn0
  have hn_lt : n < 1 := by exact_mod_cast hn1
  omega

private lemma remainder_eq (z w : ℂ) (hw : w ≠ 0) :
    w⁻¹ * OMA.S_mo_476598.collatzKernel z w⁻¹ * OMA.S_mo_476598.collatzKernel w 0 =
      z * (w + 1) / (w - z ^ 2) +
        w⁻¹ * (1 / (1 - z ^ 4 * (w⁻¹) ^ 3) + z ^ 2 * (w⁻¹) ^ 4 / (1 - z ^ 4 * (w⁻¹) ^ 6)) *
          (w + 1) := by
  rw [collatzKernel_zero_right, OMA.S_mo_476598.collatzKernel]
  have hterm : w⁻¹ * (z / (1 - z ^ 2 * w⁻¹)) * (w + 1) = z * (w + 1) / (w - z ^ 2) := by
    by_cases hsub : w - z ^ 2 = 0
    · have hwz : w = z ^ 2 := sub_eq_zero.mp hsub
      subst hwz
      have hden : 1 - z ^ 2 * (z ^ 2)⁻¹ = 0 := by
        rw [mul_inv_cancel₀ hw, sub_self]
      rw [hden, sub_self, div_zero, div_zero, mul_zero, zero_mul]
    · have hden : 1 - z ^ 2 * w⁻¹ ≠ 0 := by
        intro h0
        apply hsub
        have := congrArg (· * w) h0
        simp only [sub_mul, one_mul, mul_assoc, inv_mul_cancel₀ hw, mul_one, zero_mul] at this
        exact this
      field_simp [hw, hsub, hden]
  calc
    w⁻¹ *
        (z / (1 - z ^ 2 * w⁻¹) + 1 / (1 - z ^ 4 * (w⁻¹) ^ 3) +
          z ^ 2 * (w⁻¹) ^ 4 / (1 - z ^ 4 * (w⁻¹) ^ 6)) *
        (w + 1)
      = w⁻¹ * (z / (1 - z ^ 2 * w⁻¹)) * (w + 1) +
        w⁻¹ * (1 / (1 - z ^ 4 * (w⁻¹) ^ 3) + z ^ 2 * (w⁻¹) ^ 4 / (1 - z ^ 4 * (w⁻¹) ^ 6)) *
          (w + 1) := by ring
    _ = z * (w + 1) / (w - z ^ 2) +
        w⁻¹ * (1 / (1 - z ^ 4 * (w⁻¹) ^ 3) + z ^ 2 * (w⁻¹) ^ 4 / (1 - z ^ 4 * (w⁻¹) ^ 6)) *
          (w + 1) := by rw [hterm]

private lemma step_collatzKernel_eq_zero_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) (hz8 : z ^ 8 ≠ 1) :
    OMA.S_mo_476598.step OMA.S_mo_476598.collatzKernel z 0 = 0 := by
  have hz0 : z ≠ 0 := by
    intro h0
    rw [h0, norm_zero] at hz
    norm_num at hz
  have hz2_ne_one : z ^ 2 ≠ 1 := by
    intro h2
    apply hz8
    calc
      z ^ 8 = (z ^ 2) ^ 4 := by ring
      _ = 1 ^ 4 := by rw [h2]
      _ = 1 := by ring
  have hz2_add_ne : z ^ 2 + 1 ≠ 0 := by
    intro h2
    apply hz8
    have hneg : z ^ 2 = -1 := eq_neg_of_add_eq_zero_left h2
    calc
      z ^ 8 = (z ^ 2) ^ 4 := by ring
      _ = (-1) ^ 4 := by rw [hneg]
      _ = 1 := by ring
  have hw0_norm : ‖z ^ 2‖ = 1 := by rw [norm_pow, hz, one_pow]
  rcases exists_angle_Ioo hw0_norm hz2_ne_one with ⟨θ₀, hθ₀_mem, hθ₀⟩
  let g : ℂ → ℂ := fun w =>
    w⁻¹ * OMA.S_mo_476598.collatzKernel z w⁻¹ * OMA.S_mo_476598.collatzKernel w 0
  let R : ℂ → ℂ := fun w =>
    w⁻¹ * (1 / (1 - z ^ 4 * (w⁻¹) ^ 3) + z ^ 2 * (w⁻¹) ^ 4 / (1 - z ^ 4 * (w⁻¹) ^ 6)) * (w + 1)
  let h : ℝ → ℂ := fun θ => deriv (circleMap 0 1) θ • g (circleMap 0 1 θ)
  have hnot : ¬ IntervalIntegrable h volume 0 (2 * Real.pi) := by
    intro hi
    have hden1 : 1 - z ^ 4 * ((z ^ 2)⁻¹) ^ 3 ≠ 0 := by
      intro h0
      apply hz2_ne_one
      have hmul : z ^ 2 * (1 - z ^ 4 * ((z ^ 2)⁻¹) ^ 3) = z ^ 2 - 1 := by
        field_simp [hz0]
      rw [h0, mul_zero] at hmul
      exact sub_eq_zero.mp hmul.symm
    have hden2 : 1 - z ^ 4 * ((z ^ 2)⁻¹) ^ 6 ≠ 0 := by
      intro h0
      apply hz8
      have hmul : z ^ 8 * (1 - z ^ 4 * ((z ^ 2)⁻¹) ^ 6) = z ^ 8 - 1 := by
        field_simp [hz0]
      rw [h0, mul_zero] at hmul
      exact sub_eq_zero.mp hmul.symm
    have hR_cont : ContinuousAt (fun θ : ℝ => R (circleMap 0 1 θ)) θ₀ := by
      have hcm : ContinuousAt (circleMap 0 1) θ₀ := (continuous_circleMap 0 1).continuousAt
      have hne0 : circleMap 0 1 θ₀ ≠ 0 := by
        rw [hθ₀]
        exact pow_ne_zero 2 hz0
      have hinv : ContinuousAt (fun θ => (circleMap 0 1 θ)⁻¹) θ₀ := hcm.inv₀ hne0
      have hd1 : ContinuousAt (fun θ => 1 - z ^ 4 * (circleMap 0 1 θ)⁻¹ ^ 3) θ₀ :=
        continuousAt_const.sub (continuousAt_const.mul (hinv.pow 3))
      have hd2 : ContinuousAt (fun θ => 1 - z ^ 4 * (circleMap 0 1 θ)⁻¹ ^ 6) θ₀ :=
        continuousAt_const.sub (continuousAt_const.mul (hinv.pow 6))
      refine (hinv.mul ?_).mul (hcm.add continuousAt_const)
      refine (continuousAt_const.div hd1 (by simpa [hθ₀] using hden1)).add ?_
      exact (continuousAt_const.mul (hinv.pow 4)).div hd2 (by simpa [hθ₀] using hden2)
    have hnum_cont : ContinuousAt (fun θ : ℝ => z * (circleMap 0 1 θ + 1)) θ₀ :=
      continuousAt_const.mul ((continuous_circleMap 0 1).continuousAt.add continuousAt_const)
    set c : ℂ := z * (z ^ 2 + 1)
    have hc_pos : 0 < ‖c‖ := norm_pos_iff.mpr (mul_ne_zero hz0 hz2_add_ne)
    set M : ℝ := ‖R (z ^ 2)‖ + 1
    have hM_pos : 0 < M := by positivity
    rcases Metric.continuousAt_iff.mp hnum_cont (‖c‖ / 2) (by positivity) with ⟨δ₁, hδ₁_pos, hδ₁⟩
    rcases Metric.continuousAt_iff.mp hR_cont 1 zero_lt_one with ⟨δ₂, hδ₂_pos, hδ₂⟩
    set δ : ℝ := min (min (δ₁ / 2) (δ₂ / 2)) (min (min 1 (2 * Real.pi - θ₀)) (‖c‖ / (4 * M)))
    have hδ_pos : 0 < δ := by
      have h1 : 0 < 2 * Real.pi - θ₀ := sub_pos.mpr hθ₀_mem.2
      positivity
    have hsub : Set.Ioc θ₀ (θ₀ + δ) ⊆ Set.Ioc 0 (2 * Real.pi) := by
      intro θ hθ
      refine ⟨lt_trans hθ₀_mem.1 hθ.1, ?_⟩
      have hle : δ ≤ 2 * Real.pi - θ₀ :=
        le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_right _ _))
      linarith [hθ.2]
    have hi_sub : IntegrableOn h (Set.Ioc θ₀ (θ₀ + δ)) volume :=
      hi.1.mono_set hsub
    have hbound : ∀ θ ∈ Set.Ioc θ₀ (θ₀ + δ),
        ‖(‖c‖ / 4) * (θ - θ₀)⁻¹‖ ≤ ‖h θ‖ := by
      intro θ hθ
      have hpos : 0 < θ - θ₀ := sub_pos.mpr hθ.1
      have hdist : dist θ θ₀ = θ - θ₀ := by
        rw [Real.dist_eq, abs_of_pos hpos]
      have hlt1 : dist θ θ₀ < δ₁ := by
        have : δ ≤ δ₁ / 2 := le_trans (min_le_left _ _) (min_le_left _ _)
        linarith [hθ.2, hδ₁_pos, hdist]
      have hlt2 : dist θ θ₀ < δ₂ := by
        have : δ ≤ δ₂ / 2 := le_trans (min_le_left _ _) (min_le_right _ _)
        linarith [hθ.2, hδ₂_pos, hdist]
      have hlt_pi : θ - θ₀ < 2 * Real.pi := by
        have : δ ≤ 1 :=
          le_trans (min_le_right _ _) (le_trans (min_le_left _ _) (min_le_left _ _))
        linarith [hθ.2, Real.pi_gt_three]
      have hnum_ge : ‖c‖ / 2 ≤ ‖z * (circleMap 0 1 θ + 1)‖ := by
        have hclose := hδ₁ hlt1
        rw [dist_eq_norm, hθ₀] at hclose
        have htri := norm_sub_norm_le c (z * (circleMap 0 1 θ + 1))
        rw [norm_sub_rev] at htri
        linarith
      have hR_le : ‖R (circleMap 0 1 θ)‖ ≤ M := by
        have hclose := hδ₂ hlt2
        rw [dist_eq_norm, hθ₀] at hclose
        have htri := norm_sub_norm_le (R (circleMap 0 1 θ)) (R (z ^ 2))
        linarith
      have hcm_ne : circleMap 0 1 θ ≠ 0 := by
        intro h0
        have := norm_circleMap_zero 1 θ
        rw [h0, norm_zero, abs_one] at this
        norm_num at this
      have hdiff_ne : circleMap 0 1 θ - z ^ 2 ≠ 0 := by
        rw [← hθ₀]
        exact sub_ne_zero.mpr (circleMap_ne_of_Ioo_dist hpos hlt_pi)
      have hdiff_pos : 0 < ‖circleMap 0 1 θ - z ^ 2‖ := norm_pos_iff.mpr hdiff_ne
      have hdiff_le : ‖circleMap 0 1 θ - z ^ 2‖ ≤ θ - θ₀ := by
        rw [← hθ₀]
        simpa [abs_of_pos hpos] using norm_circleMap_sub_le θ θ₀
      have hmain_ge : (‖c‖ / 2) / (θ - θ₀) ≤
          ‖z * (circleMap 0 1 θ + 1) / (circleMap 0 1 θ - z ^ 2)‖ := by
        rw [norm_div]
        calc
          (‖c‖ / 2) / (θ - θ₀) ≤ ‖z * (circleMap 0 1 θ + 1)‖ / (θ - θ₀) := by
            gcongr
          _ ≤ ‖z * (circleMap 0 1 θ + 1)‖ / ‖circleMap 0 1 θ - z ^ 2‖ := by
            gcongr
      have hM_le : M ≤ (‖c‖ / 4) / (θ - θ₀) := by
        have hδ_le : δ ≤ ‖c‖ / (4 * M) :=
          le_trans (min_le_right _ _) (min_le_right _ _)
        have hle : θ - θ₀ ≤ ‖c‖ / (4 * M) := by linarith [hθ.2]
        rw [le_div_iff₀ hpos]
        have hmul := mul_le_mul_of_nonneg_left hle hM_pos.le
        have heq : M * (‖c‖ / (4 * M)) = ‖c‖ / 4 := by
          field_simp [hM_pos.ne']
        linarith
      have hnorm_h : ‖h θ‖ = ‖g (circleMap 0 1 θ)‖ := by
        simp only [h, smul_eq_mul, norm_mul, deriv_circleMap, norm_circleMap_zero, Complex.norm_I,
          abs_one, mul_one, one_mul]
      have hge : (‖c‖ / 4) * (θ - θ₀)⁻¹ ≤ ‖g (circleMap 0 1 θ)‖ := by
        have hg_eq : g (circleMap 0 1 θ) =
            z * (circleMap 0 1 θ + 1) / (circleMap 0 1 θ - z ^ 2) + R (circleMap 0 1 θ) :=
          remainder_eq z (circleMap 0 1 θ) hcm_ne
        rw [hg_eq]
        have htri : ‖z * (circleMap 0 1 θ + 1) / (circleMap 0 1 θ - z ^ 2)‖ -
            ‖R (circleMap 0 1 θ)‖ ≤
            ‖z * (circleMap 0 1 θ + 1) / (circleMap 0 1 θ - z ^ 2) + R (circleMap 0 1 θ)‖ := by
          have := norm_add_le
            (z * (circleMap 0 1 θ + 1) / (circleMap 0 1 θ - z ^ 2) + R (circleMap 0 1 θ))
            (-R (circleMap 0 1 θ))
          simp only [add_neg_cancel_right, norm_neg] at this
          linarith
        have hsub_eq : (‖c‖ / 2) / (θ - θ₀) - (‖c‖ / 4) / (θ - θ₀) =
            (‖c‖ / 4) * (θ - θ₀)⁻¹ := by
          ring
        linarith
      rw [hnorm_h, Real.norm_eq_abs, abs_of_pos (by positivity)]
      exact hge
    have hmeas : AEStronglyMeasurable (fun θ : ℝ => (‖c‖ / 4) * (θ - θ₀)⁻¹)
        (volume.restrict (Set.Ioc θ₀ (θ₀ + δ))) := by
      fun_prop
    have hint_scaled : IntegrableOn (fun θ : ℝ => (‖c‖ / 4) * (θ - θ₀)⁻¹)
        (Set.Ioc θ₀ (θ₀ + δ)) volume := by
      refine Integrable.mono hi_sub hmeas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with θ hθ
      exact hbound θ hθ
    have hint_inv : IntegrableOn (fun θ : ℝ => (θ - θ₀)⁻¹) (Set.Ioc θ₀ (θ₀ + δ)) volume := by
      have h1 := hint_scaled.const_mul (4 / ‖c‖)
      have heq : (fun θ : ℝ => (4 / ‖c‖) * ((‖c‖ / 4) * (θ - θ₀)⁻¹)) =
          (fun θ : ℝ => (θ - θ₀)⁻¹) := by
        funext θ
        field_simp [hc_pos.ne']
      rwa [heq] at h1
    have hi_inv : IntervalIntegrable (fun θ : ℝ => (θ - θ₀)⁻¹) volume θ₀ (θ₀ + δ) :=
      (intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith)).mpr hint_inv
    have hi_zero : IntervalIntegrable (fun u : ℝ => u⁻¹) volume 0 δ := by
      have hcomp := hi_inv.comp_add_right θ₀
      simpa using hcomp
    rw [intervalIntegrable_inv_iff] at hi_zero
    rcases hi_zero with h0 | hnotmem
    · linarith
    · exact hnotmem (Set.left_mem_uIcc)
  rw [OMA.S_mo_476598.step, circleIntegral]
  have hint0 : ∫ θ in (0 : ℝ)..2 * Real.pi, h θ = 0 :=
    intervalIntegral.integral_undef hnot
  simpa [h, g] using congrArg (fun v => (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * v) hint0

private lemma ae_circleMap_pow_eight_ne_one :
    ∀ᵐ θ : ℝ ∂volume, (circleMap 0 1 θ) ^ 8 ≠ 1 := by
  have hsub : {θ : ℝ | (circleMap 0 1 θ) ^ 8 = 1} ⊆
      Set.range (fun k : ℤ => (k : ℝ) * (Real.pi / 4)) := by
    intro θ hθ
    simp only [Set.mem_ofPred_eq, circleMap_zero, Complex.ofReal_one, one_mul,
      ← Complex.exp_nat_mul] at hθ
    rw [Complex.exp_eq_one_iff] at hθ
    rcases hθ with ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have h2 : ((8 * θ : ℝ) : ℂ) * Complex.I = ((k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I := by
      push_cast
      linear_combination hk
    have hreal : 8 * θ = k * (2 * Real.pi) :=
      Complex.ofReal_injective (mul_right_cancel₀ Complex.I_ne_zero h2)
    linarith
  have hzero : volume {θ : ℝ | (circleMap 0 1 θ) ^ 8 = 1} = 0 :=
    measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
  rw [ae_iff]
  simpa using hzero

private lemma iteratedKernel_two_zero (x : ℂ) :
    OMA.S_mo_476598.iteratedKernel 2 x 0 = 0 := by
  have hstep : OMA.S_mo_476598.iteratedKernel 2 x 0 =
      OMA.S_mo_476598.step (OMA.S_mo_476598.step OMA.S_mo_476598.collatzKernel) x 0 := rfl
  rw [hstep, OMA.S_mo_476598.step, circleIntegral]
  have hae : ∀ᵐ θ : ℝ ∂volume,
      deriv (circleMap 0 1) θ •
        ((circleMap 0 1 θ)⁻¹ * OMA.S_mo_476598.collatzKernel x (circleMap 0 1 θ)⁻¹ *
          OMA.S_mo_476598.step OMA.S_mo_476598.collatzKernel (circleMap 0 1 θ) 0) = 0 := by
    filter_upwards [ae_circleMap_pow_eight_ne_one] with θ hθ8
    have hnorm : ‖circleMap 0 1 θ‖ = 1 := by simp [norm_circleMap_zero]
    rw [step_collatzKernel_eq_zero_of_norm_eq_one hnorm hθ8]
    simp
  have hint :
      ∫ θ in (0 : ℝ)..2 * Real.pi,
        deriv (circleMap 0 1) θ •
          ((circleMap 0 1 θ)⁻¹ * OMA.S_mo_476598.collatzKernel x (circleMap 0 1 θ)⁻¹ *
            OMA.S_mo_476598.step OMA.S_mo_476598.collatzKernel (circleMap 0 1 θ) 0) = 0 := by
    rw [intervalIntegral.integral_congr_ae (by
      filter_upwards [hae] with θ hθ _
      exact hθ)]
    simp
  rw [hint, mul_zero]

private lemma iteratedKernel_add_two_zero (n : ℕ) (x : ℂ) :
    OMA.S_mo_476598.iteratedKernel (n + 2) x 0 = 0 := by
  induction n generalizing x with
  | zero => exact iteratedKernel_two_zero x
  | succ k ih =>
    have hsucc : OMA.S_mo_476598.iteratedKernel (k + 1 + 2) x 0 =
        OMA.S_mo_476598.step (OMA.S_mo_476598.iteratedKernel (k + 2)) x 0 := by
      simpa [OMA.S_mo_476598.iteratedKernel, Nat.add_assoc] using
        congrFun (congrFun (Function.iterate_succ_apply' OMA.S_mo_476598.step (k + 2)
          OMA.S_mo_476598.collatzKernel) x) 0
    rw [hsucc, OMA.S_mo_476598.step, circleIntegral]
    simp [ih]

end OMA.S_mo_476598_Proof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_476598.main) := by
  intro hmain
  have h1 : Filter.Tendsto (fun n => OMA.S_mo_476598.iteratedKernel n 0 0)
      Filter.atTop (nhds ((1 - (0 : ℂ))⁻¹)) :=
    hmain 0 0 (by norm_num) (by norm_num)
  have h0 : Filter.Tendsto (fun n => OMA.S_mo_476598.iteratedKernel n 0 0)
      Filter.atTop (nhds (0 : ℂ)) := by
    refine tendsto_atTop_of_eventually_const (i₀ := 2) ?_
    intro n hn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hn
    exact OMA.S_mo_476598_Proof.iteratedKernel_add_two_zero k 0
  have heq : ((1 - (0 : ℂ))⁻¹) = 0 := tendsto_nhds_unique h1 h0
  norm_num at heq
