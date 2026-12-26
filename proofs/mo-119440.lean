import OMAStatements.S_mo_119440

open OMA.S_mo_119440

namespace O263

theorem Y_inv_add (r t a x : ℂ) (hr : r ≠ 0) (hx : x ≠ 0) (hx2 : x ^ 2 ≠ r ^ 2) :
    Y r t (fun y => y⁻¹ + a * y) x = t * r * x⁻¹ + (t - 1 + a) * r⁻¹ * x := by
  have h3 : x ^ 2 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hx2
  have e : (1 : ℂ) - (r / x) ^ 2 = (x ^ 2 - r ^ 2) / x ^ 2 := by
    field_simp
  unfold Y DL
  rw [e]
  field_simp
  ring

theorem Y_sq_add (r t b x : ℂ) (hr : r ≠ 0) (hx : x ≠ 0) (hx2 : x ^ 2 ≠ r ^ 2) :
    Y r t (fun y => y ^ 2 + b) x = (r ^ 2)⁻¹ * x ^ 2 - (t - 1) + t * b := by
  have h3 : x ^ 2 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hx2
  have e : (1 : ℂ) - (r / x) ^ 2 = (x ^ 2 - r ^ 2) / x ^ 2 := by
    field_simp
  unfold Y DL
  rw [e]
  field_simp
  ring

theorem Y_id (r t x : ℂ) (hr : r ≠ 0) (hx : x ≠ 0) (hx2 : x ^ 2 ≠ r ^ 2) :
    Y r t (fun y => y) x = r⁻¹ * x := by
  have h3 : x ^ 2 - r ^ 2 ≠ 0 := sub_ne_zero.mpr hx2
  have e : (1 : ℂ) - (r / x) ^ 2 = (x ^ 2 - r ^ 2) / x ^ 2 := by
    field_simp
  unfold Y DL
  rw [e]
  field_simp
  ring

end O263

theorem OMA.solution : type_of% @OMA.S_mo_119440.main := by
  intro r t ht0 ht1
  have hden' : (0 : ℝ) < 1 - r ^ 2 * t → ((1 : ℂ) - (r : ℂ) ^ 2 * t ≠ 0) := by
    intro h
    exact_mod_cast h.ne'
  refine ⟨fun hr0 hr1 => ?_, fun hr0 hr1 => ?_⟩
  · have hrc : (r : ℂ) ≠ 0 := by exact_mod_cast hr0.ne'
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hden : (1 : ℂ) - (r : ℂ) ^ 2 * t ≠ 0 := hden' (by nlinarith)
    have htc : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hrr : (r : ℂ) * (r : ℂ)⁻¹ = 1 := mul_inv_cancel₀ hrc
    have hss : ((r : ℂ) ^ 2)⁻¹ * (r : ℂ) ^ 2 = 1 := inv_mul_cancel₀ (pow_ne_zero 2 hrc)
    have htt : (t : ℂ) * (t : ℂ)⁻¹ = 1 := mul_inv_cancel₀ htc
    have hcc : cc (r : ℂ) t * (1 - (r : ℂ) ^ 2 * t) = 1 - t := by
      unfold cc
      exact div_mul_cancel₀ _ hden
    have h1x : (1 : ℂ) ^ 2 ≠ (r : ℂ) ^ 2 := by
      intro h
      have : (1 : ℝ) ^ 2 = r ^ 2 := by exact_mod_cast h
      nlinarith
    have h2x : (2 : ℂ) ^ 2 ≠ (r : ℂ) ^ 2 := by
      intro h
      have : (2 : ℝ) ^ 2 = r ^ 2 := by exact_mod_cast h
      nlinarith
    refine ⟨fun x hx hx2 => ⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · unfold Y DL E0
      simp
    · have := O263.Y_id r t x hrc hx hx2
      unfold E1
      exact this
    · have := O263.Y_inv_add r t (cc r t) x hrc hx hx2
      unfold Em1
      rw [this]
      linear_combination x * (r : ℂ)⁻¹ * hcc + x * (t : ℂ) * r * cc r t * hrr
    · have := O263.Y_sq_add r t ((r : ℂ) ^ 2 * cc r t) x hrc hx hx2
      unfold E2
      rw [this]
      unfold cc
      field_simp
      ring
    · intro a lam h
      have h1 := h 1 one_ne_zero h1x
      have h2 := h 2 two_ne_zero h2x
      rw [O263.Y_inv_add r t a 1 hrc one_ne_zero h1x] at h1
      rw [O263.Y_inv_add r t a 2 hrc two_ne_zero h2x] at h2
      have hu : ((t : ℂ) - 1 + a) * (r : ℂ)⁻¹ = lam * a := by
        linear_combination (2 * h2 - h1) / 3
      have hl : lam = (t : ℂ) * r := by
        linear_combination hu - h1
      have key : a * (1 - (r : ℂ) ^ 2 * t) = 1 - t := by
        linear_combination (r : ℂ) * hu + (r : ℂ) * a * hl - ((t : ℂ) - 1 + a) * hrr
      unfold cc
      rw [eq_div_iff hden]
      exact key
    · intro b lam h
      have h1 := h 1 one_ne_zero h1x
      have h2 := h 2 two_ne_zero h2x
      rw [O263.Y_sq_add r t b 1 hrc one_ne_zero h1x] at h1
      rw [O263.Y_sq_add r t b 2 hrc two_ne_zero h2x] at h2
      have hl : lam = ((r : ℂ) ^ 2)⁻¹ := by
        linear_combination (h1 - h2) / 3
      have key : b * (1 - (r : ℂ) ^ 2 * t) = (r : ℂ) ^ 2 * (1 - t) := by
        linear_combination (-(r : ℂ) ^ 2) * h1 - (r : ℂ) ^ 2 * (1 + b) * hl - b * hss
      unfold cc
      rw [← mul_div_assoc, eq_div_iff hden]
      exact key
    · have h4 : (1 : ℂ) - ((r : ℂ)⁻¹) ^ 2 * (t : ℂ)⁻¹ ≠ 0 := by
        intro h
        apply hden
        have : (1 : ℂ) - ((r : ℂ)⁻¹) ^ 2 * (t : ℂ)⁻¹ =
            -(1 - (r : ℂ) ^ 2 * t) / ((r : ℂ) ^ 2 * t) := by
          field_simp
          ring
        rw [this] at h
        have h5 := (div_eq_zero_iff.mp h).resolve_right (mul_ne_zero (pow_ne_zero 2 hrc) htc)
        exact neg_eq_zero.mp h5
      have e : cc (r : ℂ)⁻¹ (t : ℂ)⁻¹ =
          (1 - (t : ℂ)⁻¹) / (1 - ((r : ℂ)⁻¹) ^ 2 * (t : ℂ)⁻¹) := rfl
      rw [e, div_eq_iff h4]
      linear_combination (t : ℂ)⁻¹ * hcc - (1 - cc r t * (r : ℂ) ^ 2) * htt +
        cc r t * (t : ℂ)⁻¹ * ((r : ℂ) * (r : ℂ)⁻¹ + 1) * hrr
  · rintro ⟨μ, hfin, hμ, hsupp, hA, hB⟩
    have hr2 : r ^ 2 < 1 := by nlinarith
    have hpos : (0 : ℝ) < 1 - r ^ 2 * t := by nlinarith [sq_nonneg r]
    have hden : (1 : ℂ) - (r : ℂ) ^ 2 * t ≠ 0 := hden' hpos
    obtain ⟨c, hc, hc0⟩ : ∃ c : ℝ, cc (r : ℂ) (t : ℂ) = (c : ℂ) ∧ 0 < c := by
      refine ⟨(1 - t) / (1 - r ^ 2 * t), ?_, div_pos (by linarith) hpos⟩
      unfold cc
      push_cast
      ring
    have hae : ∀ᵐ z ∂μ, ‖z‖ = 1 := by
      have := MeasureTheory.measure_eq_zero_iff_ae_notMem.mp hsupp
      filter_upwards [this] with z hz
      by_contra hne
      exact hz hne
    have key1 : ∀ᵐ z ∂μ, E1 z * (starRingEnd ℂ) (Em1 r t z) = z ^ 2 + (c : ℂ) := by
      filter_upwards [hae] with z hz
      have hz0 : z ≠ 0 := by
        intro h
        rw [h] at hz
        simp at hz
      have hcj : (starRingEnd ℂ) z = z⁻¹ := (Complex.inv_eq_conj hz).symm
      simp only [E1, Em1, map_add, map_mul, map_inv₀, hc, Complex.conj_ofReal, hcj, inv_inv]
      field_simp
    have key2 : ∀ z : ℂ, E2 r t z * (starRingEnd ℂ) (E0 z) = z ^ 2 + (r : ℂ) ^ 2 * (c : ℂ) := by
      intro z
      simp [E2, E0, hc]
    have I1 : ∫ z, (z ^ 2 + (c : ℂ)) ∂μ = 0 := by
      rw [← hA]
      exact (MeasureTheory.integral_congr_ae key1).symm
    have I2 : ∫ z, (z ^ 2 + (r : ℂ) ^ 2 * (c : ℂ)) ∂μ = 0 := by
      rw [← hB]
      exact (MeasureTheory.integral_congr_ae (Filter.Eventually.of_forall key2)).symm
    have int : ∀ d : ℂ, MeasureTheory.Integrable (fun z : ℂ => z ^ 2 + d) μ := by
      intro d
      refine MeasureTheory.Integrable.of_bound
        ((continuous_id.pow 2).add continuous_const).aestronglyMeasurable (1 + ‖d‖) ?_
      filter_upwards [hae] with z hz
      calc ‖z ^ 2 + d‖ ≤ ‖z ^ 2‖ + ‖d‖ := norm_add_le _ _
        _ = 1 + ‖d‖ := by rw [norm_pow, hz, one_pow]
    have hsub := MeasureTheory.integral_sub (int (c : ℂ)) (int ((r : ℂ) ^ 2 * (c : ℂ)))
    rw [I1, I2, sub_self] at hsub
    have e : (fun z : ℂ => z ^ 2 + (c : ℂ) - (z ^ 2 + (r : ℂ) ^ 2 * (c : ℂ))) =
        fun _ => ((c - r ^ 2 * c : ℝ) : ℂ) := by
      funext z
      push_cast
      ring
    rw [e, MeasureTheory.integral_const] at hsub
    rcases smul_eq_zero.mp hsub with h | h
    · rw [MeasureTheory.measureReal_def] at h
      rcases (ENNReal.toReal_eq_zero_iff _).mp h with h | h
      · exact hμ (MeasureTheory.Measure.measure_univ_eq_zero.mp h)
      · exact MeasureTheory.measure_ne_top μ _ h
    · have : c - r ^ 2 * c = 0 := by exact_mod_cast h
      nlinarith
