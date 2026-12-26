import OMAReductions.R_Erdos20_erdos_20_R1_H2_R3

open Filter

theorem OMA.solution : OMA.R_Erdos20_erdos_20_R1_H2_R3.H1 := by
  intro a b n d hab
  have hb : (0 : ℝ) < b := by exact_mod_cast Nat.zero_lt_of_lt hab
  have hr : (a : ℝ) / b < 1 := by
    rw [div_lt_one hb]
    exact_mod_cast hab
  have lim := (tendsto_pow_const_mul_const_pow_of_lt_one d (by positivity) hr).const_mul
    (((n : ℝ) + 1) ^ d)
  rw [mul_zero] at lim
  obtain ⟨k, hk, h⟩ := ((eventually_ge_atTop 1).and
    (lim.eventually (gt_mem_nhds zero_lt_one))).exists
  change ((n : ℝ) + 1) ^ d * ((k : ℝ) ^ d * ((a : ℝ) / b) ^ k) < 1 at h
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_one (by positivity),
    ← mul_assoc, ← mul_pow] at h
  have bound : (n + 1) * k ≥ k * n + 1 := by
    rw [add_mul, one_mul, Nat.mul_comm n k]
    exact Nat.add_le_add_left hk _
  refine ⟨k, lt_of_le_of_lt (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left bound d)) ?_⟩
  exact_mod_cast h
