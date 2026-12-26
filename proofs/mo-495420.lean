import OMAStatements.S_mo_495420
import Mathlib.Tactic

open OMA.S_mo_495420

theorem OMA.solution : type_of% @OMA.S_mo_495420.main := by
  constructor
  · intro E _ N W δ r R hN hδ hr hrR hbound hnear hfar hmid
    have hR : 0 < R := hr.trans_lt hrR
    have hsum : 0 < R + r := by linarith
    have hgap : 0 < R - r := sub_pos.mpr hrR
    let c : ℝ := min (1 / 4) (δ ^ 2 / 4 / (R + r) ^ 2)
    let C : ℝ := max 1 (max ((R / (R - r)) ^ 2) (R ^ 2 / (δ / 2) ^ 2))
    have hc : 0 < c := lt_min (by norm_num)
      (div_pos (div_pos (pow_pos hδ _) (by norm_num)) (pow_pos hsum _))
    have hc4 : c ≤ 1 / 4 := min_le_left _ _
    have hC1 : 1 ≤ C := le_max_left _ _
    refine ⟨c, C, hc, (hc4.trans (by norm_num)).trans hC1, ?_⟩
    intro a
    let d := Metric.infDist a N
    have hd : 0 ≤ d := Metric.infDist_nonneg
    have hupper : d ≤ ‖a‖ + r := by
      obtain ⟨y, hy⟩ := hN
      calc
        d ≤ dist a y := Metric.infDist_le_dist_of_mem hy
        _ = ‖a - y‖ := dist_eq_norm _ _
        _ ≤ ‖a‖ + ‖y‖ := norm_sub_le _ _
        _ ≤ ‖a‖ + r := add_le_add_right (hbound y hy) _
    by_cases hn : d < δ / 2
    · rw [hnear a hn]
      change c * d ^ 2 ≤ d ^ 2 ∧ d ^ 2 ≤ C * d ^ 2
      constructor
      · simpa using mul_le_mul_of_nonneg_right (hc4.trans (show (1 : ℝ) / 4 ≤ 1 by norm_num)) (sq_nonneg d)
      · simpa using mul_le_mul_of_nonneg_right hC1 (sq_nonneg d)
    · change c * d ^ 2 ≤ W a ∧ W a ≤ C * d ^ 2
      by_cases hf : R < ‖a‖
      · rw [hfar a hf]
        have hlower : ‖a‖ - r ≤ d := by
          apply (Metric.le_infDist hN).2
          intro y hy
          rw [dist_eq_norm]
          linarith [norm_sub_norm_le a y, hbound y hy]
        have ha : 0 ≤ ‖a‖ := norm_nonneg _
        have htwo : d ≤ 2 * ‖a‖ := by linarith
        have hmul : (R - r) * ‖a‖ ≤ R * d := by
          nlinarith [mul_le_mul_of_nonneg_left hlower hR.le,
            mul_le_mul_of_nonneg_left hf.le hr]
        have hratio : ‖a‖ ≤ R / (R - r) * d := by
          rw [div_mul_eq_mul_div, le_div_iff₀ hgap]
          simpa [mul_comm] using hmul
        have hCs : (R / (R - r)) ^ 2 ≤ C :=
          (le_max_left _ _).trans (le_max_right _ _)
        constructor
        · calc
            c * d ^ 2 ≤ (1 / 4) * d ^ 2 := mul_le_mul_of_nonneg_right hc4 (sq_nonneg _)
            _ ≤ ‖a‖ ^ 2 := by nlinarith [sq_le_sq' (show -(2 * ‖a‖) ≤ d by linarith) htwo]
        · calc
            ‖a‖ ^ 2 ≤ (R / (R - r) * d) ^ 2 := sq_le_sq' (by linarith) hratio
            _ = (R / (R - r)) ^ 2 * d ^ 2 := mul_pow _ _ _
            _ ≤ C * d ^ 2 := mul_le_mul_of_nonneg_right hCs (sq_nonneg _)
      · have hn' := le_of_not_gt hn
        have hf' := le_of_not_gt hf
        have hdR : d ≤ R + r := by linarith
        have hds : d ^ 2 ≤ (R + r) ^ 2 := sq_le_sq' (by linarith) hdR
        have hδs : (δ / 2) ^ 2 ≤ d ^ 2 := sq_le_sq' (by linarith) hn'
        have hcR : c * (R + r) ^ 2 ≤ δ ^ 2 / 4 :=
          (le_div_iff₀ (pow_pos hsum 2)).mp (min_le_right _ _)
        have hCR : R ^ 2 ≤ C * (δ / 2) ^ 2 :=
          (div_le_iff₀ (pow_pos (by linarith : 0 < δ / 2) 2)).mp
            ((le_max_right _ _).trans (le_max_right _ _))
        obtain ⟨hl, hu⟩ := hmid a hn' hf'
        exact ⟨(mul_le_mul_of_nonneg_left hds hc.le).trans (hcR.trans hl),
          hu.trans (hCR.trans (mul_le_mul_of_nonneg_left hδs (by linarith)))⟩
  · intro H hdown hzero hstep k
    induction k with
    | zero => exact hzero
    | succ k ih => exact hdown (k + 1) (hstep k ih)
