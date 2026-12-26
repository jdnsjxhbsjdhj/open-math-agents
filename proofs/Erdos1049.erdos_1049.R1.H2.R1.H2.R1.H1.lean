import OMAReductions.R_Erdos1049_erdos_1049_R1_H2_R1_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos1049_erdos_1049_R1_H2_R1_H2_R1.H1 := by
  intro a b d hb hab hd
  have hb₀ : 0 < b := by omega
  have ha₀ : 0 < a := by omega
  have ha : 0 < (a : ℝ) := by exact_mod_cast ha₀
  have hr : (b : ℝ) / a < 1 := (div_lt_one ha).2 (by exact_mod_cast hab)
  let C : ℤ := 6 * d * b * (a + 1)
  have ht := (tendsto_pow_const_mul_const_pow_of_lt_one 2 (by positivity) hr).const_mul (C : ℝ)
  rw [mul_zero] at ht
  obtain ⟨k, hk⟩ := eventually_atTop.1 (ht.eventually (gt_mem_nhds zero_lt_one))
  refine ⟨max k 1, fun n hn => ?_⟩
  have h := hk n (by omega)
  change (C : ℝ) * ((n : ℝ) ^ 2 * ((b : ℝ) / a) ^ n) < 1 at h
  rw [div_pow, ← mul_div_assoc, ← mul_div_assoc, div_lt_iff₀ (by positivity), one_mul] at h
  have h' : C * ((n : ℤ) ^ 2 * b ^ n) < a ^ n := by exact_mod_cast h
  have hc : ((n + 1).divisors.card : ℤ) ≤ n + 1 := by
    exact_mod_cast Nat.card_divisors_le_self (n + 1)
  have hn' : 1 ≤ (n : ℤ) := by omega
  apply lt_of_le_of_lt _ h'
  calc
    _ ≤ (3 * (n : ℤ)) * (d * (2 * n) * b ^ (n + 1) * a +
          d * (2 * n) * b ^ (n + 1)) := by
      gcongr <;> omega
    _ = _ := by unfold C; rw [pow_succ]; ring
