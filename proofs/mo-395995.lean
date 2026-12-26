import OMAStatements.S_mo_395995
import Mathlib

namespace OMA_Helpers
open MeasureTheory Set
open scoped ENNReal

theorem master (e : ℝ → ℝ≥0∞) (g : ℝ → ℝ → ℝ≥0∞) (he : Measurable e)
    (hg : Measurable (Function.uncurry g)) :
      ∫⁻ x in Ioi (0 : ℝ), ∫⁻ y in Ioi (0 : ℝ), e (x + y) * g x y
        = ∫⁻ s in Ioi (0 : ℝ), e s * ∫⁻ x in Ioo 0 s, g x (s - x) := by
  have h1 : ∀ x : ℝ, ∫⁻ y in Ioi (0 : ℝ), e (x + y) * g x y
      = ∫⁻ s, {p : ℝ × ℝ | p.1 < p.2}.indicator (fun p => e p.2 * g p.1 (p.2 - p.1)) (x, s) := by
    intro x
    rw [← lintegral_indicator measurableSet_Ioi, ← lintegral_sub_right_eq_self _ x]
    refine lintegral_congr fun s => ?_
    by_cases h : x < s
    · simp [indicator, h]
    · simp [indicator, h]
  have hm : Measurable (fun p : ℝ × ℝ => g p.1 (p.2 - p.1)) :=
    hg.comp (measurable_fst.prodMk (measurable_snd.sub measurable_fst))
  have hm2 : Measurable ({p : ℝ × ℝ | p.1 < p.2}.indicator
      (fun p => e p.2 * g p.1 (p.2 - p.1))) :=
    ((he.comp measurable_snd).mul hm).indicator (measurableSet_lt measurable_fst measurable_snd)
  simp_rw [h1]
  rw [lintegral_lintegral_swap (by exact hm2.aemeasurable), ← lintegral_indicator measurableSet_Ioi]
  refine lintegral_congr fun s => ?_
  have h2 : ∀ x : ℝ, {p : ℝ × ℝ | p.1 < p.2}.indicator
      (fun p => e p.2 * g p.1 (p.2 - p.1)) (x, s)
      = (Iio s).indicator (fun x => e s * g x (s - x)) x := by
    intro x
    simp [indicator]
  simp_rw [h2]
  rw [setLIntegral_indicator measurableSet_Iio, inter_comm, Ioi_inter_Iio]
  by_cases h : 0 < s
  · rw [indicator_of_mem (by exact h), lintegral_const_mul]
    exact hm.comp (measurable_id.prodMk measurable_const)
  · rw [indicator_of_notMem (by exact h), Ioo_eq_empty h]
    simp

theorem inner (z1 z2 s : ℝ) (hz : z1 ≠ z2) (hs : 0 < s) :
    ∫⁻ x in Ioo 0 s, ENNReal.ofReal (Real.exp (-(z1 * x + z2 * (s - x))))
      = ENNReal.ofReal ((Real.exp (-(z2 * s)) - Real.exp (-(z1 * s))) / (z1 - z2)) := by
  have hz' : z1 - z2 ≠ 0 := sub_ne_zero.2 hz
  have hc : Continuous fun x : ℝ => Real.exp (-(z1 * x + z2 * (s - x))) := by fun_prop
  rw [← ofReal_integral_eq_lintegral_ofReal
    ((hc.integrableOn_Icc (a := 0) (b := s)).mono_set Ioo_subset_Icc_self)
    (Filter.Eventually.of_forall fun x => (Real.exp_pos _).le)]
  congr 1
  rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le hs.le]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun x => -Real.exp (-(z1 * x + z2 * (s - x))) / (z1 - z2)) _ (hc.intervalIntegrable _ _)]
  · simp only [sub_self, mul_zero, add_zero, sub_zero, zero_add]
    ring
  · intro x _
    have h0 : HasDerivAt (fun x : ℝ => -(z1 * x + z2 * (s - x))) (-(z1 - z2)) x := by
      have h := (((hasDerivAt_id' x).const_mul z1).fun_add
        (((hasDerivAt_id' x).const_sub s).const_mul z2)).fun_neg
      exact h.congr_deriv (by ring)
    have h := h0.exp.fun_neg.div_const (z1 - z2)
    refine h.congr_deriv ?_
    rw [mul_neg, neg_neg, mul_div_assoc, div_self hz', mul_one]

theorem beta (b : ℕ) : ∀ (a : ℕ) (s : ℝ),
      ∫ x in (0 : ℝ)..s, x ^ a * (s - x) ^ b
        = (a.factorial * b.factorial : ℝ) / ((a + b + 1).factorial : ℝ) * s ^ (a + b + 1) := by
  induction b with
  | zero =>
    intro a s
    have : ((a.factorial : ℕ) : ℝ) ≠ 0 := by positivity
    simp [Nat.factorial_succ]
    field_simp
  | succ b ih =>
    intro a s
    have h := intervalIntegral.integral_mul_deriv_eq_deriv_mul (a := 0) (b := s)
      (u := fun x : ℝ => (s - x) ^ (b + 1)) (u' := fun x => -((b + 1 : ℝ) * (s - x) ^ b))
      (v := fun x : ℝ => x ^ (a + 1) / (a + 1)) (v' := fun x => x ^ a)
      (fun x _ => by
        have := ((hasDerivAt_id' x).const_sub s).fun_pow (b + 1)
        refine this.congr_deriv ?_
        rw [Nat.add_sub_cancel]
        push_cast
        ring)
      (fun x _ => by
        have := (hasDerivAt_pow (a + 1) x).div_const (a + 1 : ℝ)
        refine this.congr_deriv ?_
        have : (a + 1 : ℝ) ≠ 0 := by positivity
        rw [Nat.add_sub_cancel]
        push_cast
        field_simp)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
      (Continuous.intervalIntegrable (by fun_prop) _ _)
    have h3 : ∀ x : ℝ, -((b + 1 : ℝ) * (s - x) ^ b) * (x ^ (a + 1) / (a + 1))
        = (-((b + 1 : ℝ) / (a + 1))) * (x ^ (a + 1) * (s - x) ^ b) := by
      intro x; ring
    simp_rw [h3] at h
    rw [intervalIntegral.integral_const_mul, ih] at h
    simp_rw [mul_comm (_ ^ a) _]
    rw [h, show a + 1 + b + 1 = a + (b + 1) + 1 by ring, Nat.factorial_succ a,
      Nat.factorial_succ b]
    have : (a + 1 : ℝ) ≠ 0 := by positivity
    have : (((a + (b + 1) + 1).factorial : ℕ) : ℝ) ≠ 0 := by positivity
    push_cast
    simp
    field_simp

end OMA_Helpers

open MeasureTheory Set OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_395995.main := by
  refine ⟨master, ?_, ?_, ?_, fun a b s _ => beta b a s⟩
  · intro g hg z
    rw [← master (fun s => ENNReal.ofReal (Real.exp (-(z * s)))) g (by fun_prop) hg]
    simp_rw [mul_add]
  · intro f hf h0 z1 z2 hz i1 i2
    have h := master (fun s => ENNReal.ofReal (f s))
      (fun x y => ENNReal.ofReal (Real.exp (-(z1 * x + z2 * y)))) (by fun_prop)
      (by unfold Function.uncurry; fun_prop)
    simp_rw [mul_comm (ENNReal.ofReal (Real.exp _)) _]
    rw [h, ← integral_sub i1 i2, ← integral_neg, ← integral_div,
      ofReal_integral_eq_lintegral_ofReal]
    · refine setLIntegral_congr_fun measurableSet_Ioi fun s hs => ?_
      beta_reduce
      rw [inner z1 z2 s hz hs, ← ENNReal.ofReal_mul (h0 s)]
      congr 1
      ring
    · exact (i1.sub i2).neg.div_const _
    · refine (ae_restrict_iff' measurableSet_Ioi).2 (Filter.Eventually.of_forall fun s hs => ?_)
      have hs' : (0:ℝ) < s := hs
      have e1 : -(Real.exp (-(z1 * s)) * f s - Real.exp (-(z2 * s)) * f s) / (z1 - z2)
        = f s * ((Real.exp (-(z2 * s)) - Real.exp (-(z1 * s))) / (z1 - z2)) := by ring
      simp only [Pi.zero_apply]
      rw [e1]
      refine mul_nonneg (h0 s) ?_
      rcases lt_or_gt_of_ne hz with h | h
      · refine div_nonneg_of_nonpos (sub_nonpos.2 (Real.exp_le_exp.2 ?_)) (by linarith)
        nlinarith
      · refine div_nonneg (sub_nonneg.2 (Real.exp_le_exp.2 ?_)) (by linarith)
        nlinarith
  · intro n z hz
    have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := (n + 1 : ℝ)) (r := z) (by positivity) hz
    rw [Real.Gamma_nat_eq_factorial] at h
    simp only [add_sub_cancel_right, Real.rpow_natCast] at h
    rw [h, show (n + 1 : ℝ) = ((n + 1 : ℕ) : ℝ) by push_cast; ring, Real.rpow_natCast]
    simp [div_eq_mul_inv, mul_comm]
