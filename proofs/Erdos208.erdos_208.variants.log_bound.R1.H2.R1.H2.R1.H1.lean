import OMAReductions.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1_H2_R1

open Filter Finset

theorem OMA.solution : OMA.R_Erdos208_erdos_208_variants_log_bound_R1_H2_R1_H2_R1.H1 := by
  intro m hm
  let L := fun x : ℕ => Nat.ceil (Real.log (x : ℝ) / (m : ℝ))
  have hL : Tendsto L atTop atTop :=
    tendsto_nat_ceil_atTop.comp
      ((Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_div_const
        (show (0 : ℝ) < m by positivity))
  have hlog : Tendsto (fun x => Real.log (L x : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop.comp hL)
  apply eventually_atTop.1
  filter_upwards [hL.eventually (eventually_ge_atTop 16),
    hlog.eventually (eventually_ge_atTop (64 * Real.log 4))] with x hx h
  refine ⟨hx, ?_⟩
  let P := (Ioc (L x) (16 * L x)).filter Nat.Prime
  have hs : P ⊆ Nat.primesLE (16 * L x) := by
    intro p hp
    obtain ⟨hi, hp⟩ := mem_filter.mp hp
    exact Nat.mem_primesLE.mpr ⟨(mem_Ioc.mp hi).2, hp⟩
  have bound : (P.card : ℝ) * (64 * Real.log 4) ≤ Real.log 4 * ↑(16 * L x) := by
    calc
      _ = ∑ _p ∈ P, 64 * Real.log 4 := by simp
      _ ≤ ∑ p ∈ P, Real.log (p : ℝ) := by
        apply sum_le_sum
        intro p hp
        have hl := (mem_Ioc.mp (mem_filter.mp hp).1).1
        exact h.trans (Real.log_le_log (by exact_mod_cast (by omega : 0 < L x))
          (by exact_mod_cast hl.le))
      _ ≤ ∑ p ∈ Nat.primesLE (16 * L x), Real.log (p : ℝ) := by
        apply sum_le_sum_of_subset_of_nonneg hs
        intro p hp _
        exact Real.log_nonneg (by exact_mod_cast (Nat.mem_primesLE.mp hp).2.one_le)
      _ = Chebyshev.theta ↑(16 * L x) := (Chebyshev.theta_eq_sum_primesLE_log _).symm
      _ ≤ _ := Chebyshev.theta_le_log4_mul_x (by positivity)
  push_cast at bound
  have result : 4 * (P.card : ℝ) ≤ (L x : ℝ) := by
    apply le_of_mul_le_mul_left _ (Real.log_pos (by norm_num : (1 : ℝ) < 4))
    linarith only [bound]
  exact_mod_cast result
