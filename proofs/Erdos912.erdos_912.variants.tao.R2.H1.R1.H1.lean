import OMAReductions.R_Erdos912_erdos_912_variants_tao_R2_H1_R1

open Filter Finset Real

theorem OMA.solution : OMA.R_Erdos912_erdos_912_variants_tao_R2_H1_R1.H1 := by
  intro δ hδ
  have ht : Tendsto (fun n : ℕ => (n : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
  have hπ := (Real.tendsto_sqrt_atTop.comp ht).eventually
    (Chebyshev.eventually_primeCounting_le (show (0 : ℝ) < 1 by norm_num))
  have hb := (Real.tendsto_sqrt_atTop.comp (Real.tendsto_log_atTop.comp ht)).eventually
    (eventually_ge_atTop (2 * (Real.log 4 + 1) / δ))
  filter_upwards [hπ, hb, ht.eventually (eventually_gt_atTop 1)] with n hp hlarge hn
  change 2 * (Real.log 4 + 1) / δ ≤ √(Real.log n) at hlarge
  have hl : 0 < Real.log n := Real.log_pos hn
  have hs : ((range (n + 1)).filter fun p => p.Prime ∧ p ^ 2 ≤ n) ⊆
      Nat.primesLE ⌊√(n : ℝ)⌋₊ := by
    intro p hm
    obtain ⟨_, hprime, hsq⟩ := mem_filter.mp hm
    refine Nat.mem_primesLE.mpr ⟨Nat.le_floor ?_, hprime⟩
    apply (Real.le_sqrt (by positivity) (by positivity)).mpr
    exact_mod_cast hsq
  have hc := card_le_card hs
  rw [Nat.primesLE_card_eq_primeCounting] at hc
  refine (Nat.cast_le.mpr hc).trans (hp.trans ?_)
  simp only [Function.comp_apply, Real.log_sqrt (Nat.cast_nonneg n),
    ← Real.sqrt_eq_rpow, Real.sqrt_div (Nat.cast_nonneg n)]
  rw [← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity)]
  calc
    _ = (2 * (Real.log 4 + 1)) * (√(n : ℝ) * √(Real.log n) / 2) := by ring
    _ ≤ (√(Real.log n) * δ) * (√(n : ℝ) * √(Real.log n) / 2) :=
      mul_le_mul_of_nonneg_right ((div_le_iff₀ hδ).mp hlarge) (by positivity)
    _ = δ * √(n : ℝ) * (Real.log n / 2) := by
      nlinarith only [congrArg (fun x : ℝ => δ * √(n : ℝ) * x) (Real.sq_sqrt hl.le)]
