import OMAReductions.R_Erdos345_erdos_345_R1_H1_R2

open Filter Real

theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H1_R2.H1 := by
  intro B
  have h := tendsto_pow_const_div_const_pow_of_one_lt 1 (show (1 : ℝ) < 2 by norm_num)
  obtain ⟨k, hk, hk'⟩ := ((eventually_ge_atTop (B+1)).and
    ((tendsto_order.mp h).2 (1/4000) (by norm_num))).exists
  have hs : 4000 * k ≤ 2^k := by
    have e : (k : ℝ)^1 / 2^k < 1/4000 := hk'
    rw [pow_one] at e
    have := (div_lt_div_iff₀ (by positivity) (by norm_num)).mp e
    exact_mod_cast (show 4000 * (k : ℝ) ≤ 2^k by linarith)
  let t : ℕ := 2^(50*k)
  let y : ℕ := 2^(51*k)
  have ht : 2^k ≤ t := Nat.pow_le_pow_right (by decide) (by omega : k ≤ 50*k)
  have hy : y = t * 2^k := by
    unfold y t
    rw [← pow_add, show 50*k+k = 51*k by omega]
  have ht1 : 1 ≤ t := by omega
  have hy2 : 2 ≤ y := by nlinarith
  refine ⟨t, by omega, y, hy2, ?_, ?_⟩
  · unfold y t
    rw [← pow_mul, ← pow_mul, show 51*k*50 = 50*k*51 by ring]
  have bound : (64*t+1)*(51*k) + (1+51*k) ≤ y := by
    rw [hy]
    have a := Nat.mul_le_mul_left t hs
    have b := Nat.mul_le_mul_right k ht1
    nlinarith
  have yr : (1 : ℝ) < y := by exact_mod_cast hy2
  have l := log_le_log (show (0 : ℝ) < y + 1 by positivity)
    (show (y : ℝ) + 1 ≤ 2*y by linarith)
  rw [log_mul (by norm_num) (by linarith)] at l
  have ly : log (y : ℝ) = (51*(k : ℝ)) * log 2 := by
    unfold y
    push_cast
    rw [log_pow]
    push_cast
    rfl
  have br : (64*(t : ℝ)+1)*(51*k) + (1+51*(k : ℝ)) ≤ (y : ℝ) := by
    exact_mod_cast bound
  suffices (64*(t : ℝ)+1) ≤ (Nat.primeCounting y : ℝ) by exact_mod_cast this
  refine le_trans ?_ (Chebyshev.pi_ge y)
  apply (le_div_iff₀ (log_pos yr)).mpr
  rw [ly] at l ⊢
  linarith [mul_le_mul_of_nonneg_right br (log_pos (show (1 : ℝ) < 2 by norm_num)).le]
