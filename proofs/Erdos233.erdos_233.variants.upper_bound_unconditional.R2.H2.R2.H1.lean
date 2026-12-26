import OMAReductions.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2_H2_R2

theorem OMA.solution : OMA.R_Erdos233_erdos_233_variants_upper_bound_unconditional_R2_H2_R2.H1 := by
  refine ⟨16, 32, ?_⟩
  intro N hN
  let L := Nat.log 2 N
  let x := 16 * N * L
  have hl : 1 ≤ L := Nat.log_pos (by decide) (by omega)
  have hx : 1 < x := by
    have := Nat.le_mul_of_pos_right (16 * N) hl
    unfold x
    omega
  have cap : x + 1 ≤ 2 ^ (8 * L) := by
    have hn : N ≤ 2 ^ (2 * L) :=
      (Nat.lt_pow_succ_log_self (by decide : 1 < 2) N).le.trans
        (Nat.pow_le_pow_right (by decide) (show L + 1 ≤ 2 * L by omega))
    calc
      x + 1 ≤ 16 * N * N + 1 :=
        Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.log_le_self 2 N)) _
      _ ≤ N ^ 4 := by
        have a : 17 ≤ N ^ 2 := by nlinarith
        nlinarith [Nat.mul_le_mul_right (N ^ 2) a]
      _ ≤ (2 ^ (2 * L)) ^ 4 := Nat.pow_le_pow_left hn _
      _ = _ := by rw [← pow_mul]; congr 1; omega
  have logcap (y : ℕ) (hy : 0 < y) (h : y ≤ x + 1) :
      Real.log y ≤ 8 * (L : ℝ) * Real.log 2 := by
    have hc : (y : ℝ) ≤ (2 : ℝ) ^ (8 * L) := by exact_mod_cast h.trans cap
    have ht := Real.log_le_log (by positivity) hc
    rw [Real.log_pow] at ht
    push_cast at ht
    exact ht
  have count : N < Nat.primeCounting x := by
    have hp : 0 < Real.log x := Real.log_pos (by exact_mod_cast hx)
    suffices (N : ℝ) < (Nat.primeCounting x : ℝ) by exact_mod_cast this
    apply lt_of_lt_of_le _ (Chebyshev.pi_ge x)
    rw [lt_div_iff₀ hp]
    have ha := mul_le_mul_of_nonneg_left (logcap x (by omega) (by omega))
      (Nat.cast_nonneg (α := ℝ) N)
    have hb := logcap (x + 1) (by omega) le_rfl
    push_cast at hb
    have hc : (1 : ℝ) < N := by exact_mod_cast (show 1 < N by omega)
    have hd : 0 < ((N : ℝ) - 1) * L * Real.log 2 :=
      mul_pos (mul_pos (sub_pos.mpr hc) (by exact_mod_cast hl)) (Real.log_pos (by norm_num))
    have he : (x : ℝ) = 16 * N * (L : ℝ) := by simp [x]
    rw [he] at ha hb ⊢
    linarith
  have bound : Nat.nth Nat.Prime N < x + 1 := Nat.nth_lt_of_lt_count count
  have tel (k : ℕ) : ∑ n ∈ Finset.range k, primeGap n ≤ Nat.nth Nat.Prime k := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Finset.sum_range_succ, primeGap]
      have hm := Nat.nth_monotone Nat.infinite_setOfPred_prime (Nat.le_succ k)
      exact (Nat.add_le_add_right ih _).trans (Nat.add_sub_of_le hm).le
  exact (tel N).trans (Nat.le_of_lt_succ bound)
