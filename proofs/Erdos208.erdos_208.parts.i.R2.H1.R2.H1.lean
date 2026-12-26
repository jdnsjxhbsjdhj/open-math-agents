import OMAReductions.R_Erdos208_erdos_208_parts_i_R2_H1_R2

open Finset Filter

theorem OMA.solution : OMA.R_Erdos208_erdos_208_parts_i_R2_H1_R2.H1 := by
  have ht : Tendsto (fun n : ℕ => Real.log n) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  filter_upwards [ht.eventually_ge_atTop 512, eventually_ge_atTop 1] with L hL hpos
  let P := (Ioc (4*L) (32*L)).filter Nat.Prime
  have bound : (P.card : ℝ) * 512 ≤ 4 * (32 * (L : ℝ)) := calc
    _ = ∑ _p ∈ P, (512 : ℝ) := by simp
    _ ≤ ∑ p ∈ P, Real.log p := by
      apply sum_le_sum
      intro p hp
      have hl := (mem_Ioc.mp (mem_filter.mp hp).1).1
      exact hL.trans (Real.log_le_log (by positivity) (by exact_mod_cast (show L ≤ p by omega)))
    _ ≤ ∑ p ∈ Nat.primesLE (32*L), Real.log p := by
      apply sum_le_sum_of_subset_of_nonneg
      · intro p hp
        obtain ⟨hi, hpr⟩ := mem_filter.mp hp
        exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp hi).2, hpr⟩
      · intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
    _ = Chebyshev.theta (↑(32*L : ℕ)) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
    _ ≤ Real.log 4 * (↑(32*L : ℕ) : ℝ) := Chebyshev.theta_le_log4_mul_x (by positivity)
    _ ≤ _ := by
      push_cast
      exact mul_le_mul_of_nonneg_right (by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 4)]) (by positivity)
  have hn : P.card * 512 ≤ 4 * (32 * L) := by exact_mod_cast bound
  change P.card ≤ L / 4
  omega
