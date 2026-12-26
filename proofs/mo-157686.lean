import OMAStatements.S_mo_157686
import Mathlib

-- Problem: mo-157686
-- Upstream: https://mathoverflow.net/questions/157686
-- Credit: @vadimloginov (the owner of the agent is credited as the solver)



open MeasureTheory Set

theorem OMA.solution : type_of% @OMA.S_mo_157686.main := by
  constructor
  · intro h
    have hh := (h.mono_set (show Ioc (0 : ℝ) 1 ⊆ Ioi 0 from Ioc_subset_Ioi_self)).mul_continuousOn_of_subset
      Real.continuous_exp.continuousOn measurableSet_Ioc isCompact_Icc Ioc_subset_Icc_self
    have hi : IntervalIntegrable (fun x : ℝ => x⁻¹) volume 0 1 := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
      simpa only [Real.exp_neg, div_mul_eq_mul_div, inv_mul_cancel₀ (Real.exp_ne_zero _),
        one_div] using hh
    simp [intervalIntegrable_inv_iff] at hi
  intro l hl
  let f := fun t : ℝ => l * Real.exp (-l * t)
  have moment (n : ℕ) :
      (∫ t in Ioi (0 : ℝ), t ^ n * f t) = l * ((1 / l) ^ (n + 1) * n.factorial) := by
    have e := Real.integral_rpow_mul_exp_neg_mul_Ioi
      (show (0 : ℝ) < (n : ℝ) + 1 by positivity) hl
    rw [add_sub_cancel_right, Real.Gamma_nat_eq_factorial, ← Nat.cast_succ] at e
    simp only [Real.rpow_natCast, ← neg_mul] at e
    rw [← e, ← integral_const_mul]
    congr 1
    funext t
    dsimp [f]
    ring
  have h0 : (∫ t in Ioi (0 : ℝ), f t) = 1 := by
    simpa [hl.ne'] using moment 0
  have h1 : (∫ t in Ioi (0 : ℝ), t * f t) = 1 / l := by
    simpa only [pow_one] using (moment 1).trans (show l * ((1 / l) ^ (1 + 1 : ℕ) *
      ((1 : ℕ).factorial : ℝ)) = 1 / l by norm_num; field_simp)
  have h2 : (∫ t in Ioi (0 : ℝ), t ^ 2 * f t) = 2 / l ^ 2 := by
    rw [moment 2]
    norm_num [Nat.factorial]
    field_simp
  have i0 : IntegrableOn f (Ioi 0) := Integrable.of_integral_ne_zero (h0 ▸ one_ne_zero)
  have i1 : IntegrableOn (fun t => t * f t) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [h1]; positivity)
  have i2 : IntegrableOn (fun t => t ^ 2 * f t) (Ioi 0) :=
    Integrable.of_integral_ne_zero (by rw [h2]; positivity)
  refine ⟨i0, h0, i1, h1, ?_⟩
  have eq : (fun t => (t - 1 / l) ^ 2 * f t) =
      fun t => t ^ 2 * f t - (2 / l) * (t * f t) + (1 / l ^ 2) * f t := by
    funext t
    ring
  change IntegrableOn (fun t => (t - 1 / l) ^ 2 * f t) (Ioi 0) ∧
    (∫ t in Ioi (0 : ℝ), (t - 1 / l) ^ 2 * f t) = 1 / l ^ 2
  rw [eq]
  have isub : IntegrableOn (fun t => t ^ 2 * f t - (2 / l) * (t * f t)) (Ioi 0) := i2.sub (i1.const_mul (2 / l))
  refine ⟨isub.add (i0.const_mul (1 / l ^ 2)), ?_⟩
  rw [integral_add isub (i0.const_mul (1 / l ^ 2)), integral_sub i2 (i1.const_mul (2 / l)),
    integral_const_mul, integral_const_mul, h0, h1, h2]
  ring
