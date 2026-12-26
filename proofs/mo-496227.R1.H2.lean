import OMAReductions.R_mo_496227_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.R_mo_496227_R1

private theorem hasSum_normalized_sinh (x u : ℝ) :
    HasSum (fun n : ℕ ↦ x ^ (2 * n) * (u ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ)))
      (if x = 0 then u else Real.sinh (x * u) / x) := by
  by_cases hx : x = 0
  · subst x
    rw [if_pos rfl]
    convert hasSum_ite_eq (0 : ℕ) u using 1
    ext n
    cases n with
    | zero => simp
    | succ n => simp [zero_pow (show 2 * (n + 1) ≠ 0 by omega)]
  · rw [if_neg hx]
    have hfun :
        (fun n : ℕ ↦ x ^ (2 * n) * (u ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ))) =
        (fun n : ℕ ↦ (x * u) ^ (2 * n + 1) / ((2 * n + 1).factorial : ℝ) / x) := by
      funext n
      rw [mul_pow, pow_succ x]
      field_simp [hx] <;> ring
    rw [hfun]
    exact (Real.hasSum_sinh (x * u)).div_const x

private theorem proveH2 : H2 := by
  intro k u hu a ha b hb hab
  change 0 ≤ a at ha
  change 0 ≤ b at hb
  change (if k % 4 = 0 then Real.cosh (a * u)
    else if a = 0 then u else Real.sinh (a * u) / a) ≤
    (if k % 4 = 0 then Real.cosh (b * u) else if b = 0 then u else Real.sinh (b * u) / b)
  by_cases h : k % 4 = 0
  · simp only [if_pos h]
    apply Real.cosh_le_cosh.mpr
    rw [abs_of_nonneg (mul_nonneg ha hu), abs_of_nonneg (mul_nonneg hb hu)]
    exact mul_le_mul_of_nonneg_right hab hu
  · simp only [if_neg h]
    rw [← (hasSum_normalized_sinh a u).tsum_eq, ← (hasSum_normalized_sinh b u).tsum_eq]
    apply (hasSum_normalized_sinh a u).summable.tsum_le_tsum _
      (hasSum_normalized_sinh b u).summable
    intro n
    exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha hab _) (by positivity)

end OMA.R_mo_496227_R1

theorem OMA.solution : OMA.R_mo_496227_R1.H2 := OMA.R_mo_496227_R1.proveH2
