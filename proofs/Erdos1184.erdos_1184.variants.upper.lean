import FormalConjectures.ErdosProblems.«1184»

open Nat Finset Real in
theorem OMA.solution : type_of% @Erdos1184.erdos_1184.variants.upper := by
  intro α k n hk hn
  set F := (Icc 1 k).filter (fun i => k < (n + i).maxPrimeFac)
  have hp : ∀ i ∈ F, (n + i).maxPrimeFac.Prime := fun i hi =>
    prime_maxPrimeFac_of_one_lt _ (by
      rcases mem_filter.mp hi with ⟨h1, h2⟩
      rw [mem_Icc] at h1
      by_contra h
      rw [show n + i = 1 by omega, maxPrimeFac_one] at h2
      omega)
  have hasc : ∀ m, ∏ i ∈ Icc 1 m, (n + i) = (n + 1).ascFactorial m := by
    intro m; induction m with
    | zero => simp
    | succ m ih => rw [prod_Icc_succ_top (by omega), ih, ascFactorial_succ]; ring
  have hnat : (k + 1) ^ #F * k ! ≤ (n + k) ^ k := by
    refine (Nat.mul_le_mul_right _ (pow_card_le_prod _ _ _ fun i hi => (mem_filter.mp hi).2)).trans <|
      (le_of_dvd (prod_pos fun i hi => by simp at hi; omega)
      (Coprime.mul_dvd_of_dvd_of_dvd (Coprime.prod_left fun i hi => (hp i hi).coprime_iff_not_dvd.2
        fun d => ((hp i hi).dvd_factorial.1 d).not_gt (mem_filter.mp hi).2)
      ((prod_dvd_prod_of_dvd _ _ fun _ _ => maxPrimeFac_dvd).trans
        (prod_dvd_prod_of_subset _ _ _ (filter_subset _ _)))
      (hasc k ▸ factorial_dvd_ascFactorial _ _))).trans ?_
    simpa using prod_le_pow_card (Icc 1 k) (n + ·) (n + k) fun i hi => by simp_all
  have hk1 : (1 : ℝ) < k := mod_cast hk
  have hk0 : (0 : ℝ) < k := by positivity
  have hlog := log_pos hk1
  have hR : ((k : ℝ) + 1) ^ #F * k ! ≤ ((k : ℝ) ^ α) ^ k :=
    (show _ ≤ ((n : ℝ) + k) ^ k by exact_mod_cast hnat).trans
      (pow_le_pow_left₀ (by positivity) (by linarith) k)
  have L1 := log_le_log (by positivity) hR
  rw [log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, log_rpow hk0] at L1
  have L2 := log_le_log (by positivity)
    ((div_le_iff₀' (by positivity)).1 (pow_div_factorial_le_exp (k : ℝ) hk0.le k))
  rw [log_mul (by positivity) (by positivity), log_exp, Real.log_pow] at L2
  change (#F : ℝ) < k * (α - 1) + k / Real.log k
  rw [← sub_lt_iff_lt_add', lt_div_iff₀ hlog]
  rcases (#F).eq_zero_or_pos with h0 | h0
  · have hα : 1 ≤ α := by
      by_contra! h
      have := rpow_lt_rpow_of_exponent_lt hk1 h
      rw [rpow_one] at this; linarith [n.cast_nonneg (α := ℝ)]
    have : 0 ≤ (α - 1) * k * Real.log k := by have := sub_nonneg.2 hα; positivity
    simp only [h0, cast_zero]; linarith
  · have := mul_lt_mul_of_pos_left (log_lt_log hk0 (lt_add_one _)) (cast_pos (α := ℝ).2 h0)
    nlinarith
