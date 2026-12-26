import OMAReductions.R_wp_are_there_infinitely_many_palindromic_primes_to_every_base_R1_H1_R1

-- Credit: @Rexarrior
-- A uniform support-to-mass estimate, independent of the digit restriction.
open Filter ArithmeticFunction
open scoped ArithmeticFunction

theorem OMA.solution : OMA.R_wp_are_there_infinitely_many_palindromic_primes_to_every_base_R1_H1_R1.H3 := by
  intro B δ hδ
  have sm := (tendsto_pow_const_div_const_pow_of_one_lt 2 (show (1 : ℝ) < 2 by norm_num)).eventually
    (gt_mem_nhds (show (0 : ℝ) < δ / 48 by positivity))
  filter_upwards [sm, eventually_ge_atTop B, eventually_ge_atTop 1] with k hk hb hk1
  intro A hA hcard
  have mass : (∑ n ∈ A, Λ n) = ∑ n ∈ A.filter IsPrimePow, Λ n := by
    symm
    apply Finset.sum_subset (Finset.filter_subset _ _)
    intro n hn hnot
    exact vonMangoldt_eq_zero_iff.mpr (fun hp => hnot (Finset.mem_filter.mpr ⟨hn,hp⟩))
  have p : 0 < (2 : ℝ) ^ k := by positivity
  change (k : ℝ)^2 / 2^k < δ / 48 at hk
  have small := (div_lt_div_iff₀ p (show (0 : ℝ) < 48 by norm_num)).mp hk
  have big : (1 : ℝ) ≤ 2 ^ (2*k) := one_le_pow₀ (by norm_num)
  have bk : (B : ℝ) ≤ k := by exact_mod_cast hb
  have kp : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have count : ((A.filter IsPrimePow).card : ℝ) ≤ 8 * k * 2 ^ (2*k) := by
    have hc := Nat.cast_le (α := ℝ) |>.mpr hcard
    push_cast at hc
    apply hc.trans
    nlinarith [mul_le_mul_of_nonneg_right kp (show (0 : ℝ) ≤ 2 ^ (2*k) by positivity),
      mul_le_mul_of_nonneg_left big (Nat.cast_nonneg (α := ℝ) k)]
  rw [mass]
  calc
    _ ≤ ∑ _n ∈ A.filter IsPrimePow, 6 * (k : ℝ) := by
      apply Finset.sum_le_sum
      intro n hn
      obtain ⟨hnA,hpp⟩ := Finset.mem_filter.mp hn
      have hn' := Finset.mem_range.mp (hA hnA)
      have hp : (0 : ℝ) < n := by exact_mod_cast hpp.pos
      have hnn : (n : ℝ) ≤ 2 ^ (6*k) := by exact_mod_cast hn'.le
      refine vonMangoldt_le_log.trans ((Real.log_le_log hp hnn).trans ?_)
      rw [Real.log_pow]
      push_cast
      exact mul_le_of_le_one_right (by positivity) (by linarith [Real.log_le_sub_one_of_pos (show (0:ℝ) < 2 by norm_num)])
    _ = ((A.filter IsPrimePow).card : ℝ) * (6 * k) := by simp
    _ ≤ 8 * k * 2 ^ (2*k) * (6 * k) := mul_le_mul_of_nonneg_right count (by positivity)
    _ = ((k : ℝ)^2 * 48) * 2 ^ (2*k) := by ring
    _ < (δ * 2 ^ k) * 2 ^ (2*k) := mul_lt_mul_of_pos_right small (by positivity)
    _ = δ * 8 ^ k := by rw [mul_assoc, pow_mul, ← mul_pow]; norm_num
