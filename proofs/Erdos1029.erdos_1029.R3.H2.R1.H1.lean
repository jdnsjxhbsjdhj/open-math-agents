import OMAReductions.R_Erdos1029_erdos_1029_R3_H2_R1
import Mathlib

open Filter in
theorem OMA.solution : OMA.R_Erdos1029_erdos_1029_R3_H2_R1.H1 := by
  rintro ⟨K, hK⟩
  rw [eventually_atTop]
  refine ⟨K, fun k hk => ?_⟩
  apply (pow_le_pow_iff_left₀ (by positivity) (by positivity) (by norm_num : (4 : ℕ) ≠ 0)).mp
  rw [mul_pow, show (4 : ℕ) = 2 * 2 from rfl, pow_mul,
    Real.sq_sqrt (Real.sqrt_nonneg _), Real.sq_sqrt (by norm_num)]
  exact_mod_cast hK k hk
