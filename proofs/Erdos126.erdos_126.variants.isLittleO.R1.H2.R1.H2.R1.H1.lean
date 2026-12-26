import OMAReductions.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1_H2_R1

open Filter Real

theorem OMA.solution : OMA.R_Erdos126_erdos_126_variants_isLittleO_R1_H2_R1_H2_R1.H1 := by
  intro m _
  have hlog : 0 < log 2 := log_pos (by norm_num)
  have ev := (tendsto_pow_atTop_atTop_of_one_lt (show (1 : ℝ) < 2 by norm_num)).eventually
    (Chebyshev.eventually_primeCounting_le hlog)
  obtain ⟨N, hN⟩ := eventually_atTop.1 ev
  obtain ⟨d, hd⟩ := pow_unbounded_of_one_lt (12 * m) (show (1 : ℕ) < 2 by decide)
  refine ⟨2 ^ d, max N (d + 1) + d, Nat.succ_le_of_lt (by positivity), by omega, ?_⟩
  intro k hk
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le (show d ≤ k by omega)
  have hn : N ≤ n := by omega
  have h := hN n hn
  rw [show (2 : ℝ) ^ n = ↑((2 : ℕ) ^ n) by norm_cast, Nat.floor_natCast] at h
  push_cast at h
  rw [log_pow, show (4 : ℝ) = 2 ^ 2 by norm_num, log_pow] at h
  have hn' : 0 < n := by omega
  have bound : n * Nat.primeCounting (2 ^ n) ≤ 3 * 2 ^ n := by
    replace h := (le_div_iff₀ (by positivity)).mp h
    norm_num at h
    have b : (n : ℝ) * Nat.primeCounting (2 ^ n) ≤ 3 * 2 ^ n := by
      apply le_of_mul_le_mul_right _ hlog
      linarith
    exact_mod_cast b
  rw [pow_add, Nat.mul_div_cancel_left _ (by positivity), ← Nat.count_eq_card_filter_range]
  change 2 * (m * (d + n)) * Nat.primeCounting (2 ^ n) ≤ _
  calc
    _ ≤ 2 * (m * (2 * n)) * Nat.primeCounting (2 ^ n) := by
      gcongr
      omega
    _ = 4 * m * (n * Nat.primeCounting (2 ^ n)) := by ring
    _ ≤ 4 * m * (3 * 2 ^ n) := Nat.mul_le_mul_left _ bound
    _ = 12 * m * 2 ^ n := by ring
    _ ≤ _ := Nat.mul_le_mul_right _ hd.le
