import OMAReductions.R_Erdos325_erdos_325_variants_weaker_R3_H2_R1

open Finset

theorem OMA.solution : OMA.R_Erdos325_erdos_325_variants_weaker_R3_H2_R1.H2 := by
  intro s hs
  refine ⟨∑' d : ℕ, 1 / (d : ℝ) ^ s, fun B _ => ?_⟩
  calc
    _ ≤ ∑ d ∈ Icc 1 B, (1 / (d : ℝ) ^ s) * (B : ℝ) ^ s := by
      refine sum_le_sum fun d _ => ?_
      rw [div_mul_eq_mul_div, one_mul, ← Real.div_rpow (by positivity) (by positivity)]
      exact Real.rpow_le_rpow (by positivity) Nat.cast_div_le (by linarith)
    _ ≤ _ := by
      rw [← sum_mul]
      exact mul_le_mul_of_nonneg_right
        ((Real.summable_one_div_nat_rpow.mpr hs).sum_le_tsum _ (fun _ _ => by positivity))
        (by positivity)
