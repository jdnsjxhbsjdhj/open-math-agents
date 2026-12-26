import OMAReductions.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1_H2_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos359_erdos_359_variants_isGoodFor_1_asymptotic_R1_H2_R1.H2 := by
  intro D hD
  have hd : (1 : ℝ) ≤ D := by exact_mod_cast hD
  have large : Tendsto (fun m : ℕ => log (log m)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (large.eventually (eventually_ge_atTop (2 * (D : ℝ))))
  have bounds (m : ℕ) (hm : N + 2 ≤ m) :
      1 < log m ∧ 2 * (D : ℝ) ≤ log (log m) := by
    have h : 2 * (D : ℝ) ≤ log (log m) := hN m (by omega)
    have hp : 0 < log m := log_pos (by exact_mod_cast (show 1 < m by omega))
    exact ⟨by linarith [log_le_sub_one_of_pos hp], h⟩
  have shift (a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hab : a ≤ 2*b) :
      log a ≤ 1 + log b := by
    have h := log_le_log ha hab
    rw [log_mul (by norm_num) hb.ne'] at h
    linarith [log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
  refine ⟨2*(N+2), ?_⟩
  intro k hk
  obtain ⟨hy, ht⟩ := bounds k (by omega)
  refine ⟨by linarith, ?_⟩
  intro n hn hn'
  obtain ⟨hx, hs⟩ := bounds n (by omega)
  have pk : (0 : ℝ) < k := by exact_mod_cast (show 0 < k by omega)
  have pn : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have a := shift _ _ pk pn (by exact_mod_cast hn)
  have b := shift _ _ pn pk (by exact_mod_cast hn')
  have px : 0 < log n := by linarith
  have py : 0 < log k := by linarith
  have c := shift _ _ py px (by linarith)
  have e := shift _ _ px py (by linarith)
  have u : 0 < log (log n) := by linarith
  have v : 0 < log (log k) := by linarith
  have err : |log n * log (log k) - log k * log (log n)| ≤ 2 * log k := by
    rw [show log n * log (log k) - log k * log (log n) =
      (log n - log k) * log (log k) + log k * (log (log k) - log (log n)) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul, abs_mul, abs_of_pos v, abs_of_pos py]
    have h₁ : |log n - log k| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    have h₂ : |log (log k) - log (log n)| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
    linarith only [mul_le_mul_of_nonneg_right h₁ v.le, mul_le_mul_of_nonneg_left h₂ py.le,
      log_le_sub_one_of_pos py]
  rw [div_mul_eq_mul_div, div_sub' u.ne', mul_comm (log (log n)) (log k), abs_div, abs_of_pos u, div_mul_eq_mul_div,
    div_le_iff₀ u]
  linarith only [mul_le_mul_of_nonneg_right err (Nat.cast_nonneg (α := ℝ) D),
    mul_le_mul_of_nonneg_left hs py.le]
