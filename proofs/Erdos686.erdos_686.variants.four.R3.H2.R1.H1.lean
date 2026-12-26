import OMAReductions.R_Erdos686_erdos_686_variants_four_R3_H2_R1

theorem OMA.solution : OMA.R_Erdos686_erdos_686_variants_four_R3_H2_R1.H1 := by
  intro k d hk hd
  let b := fun t : ℕ => (t+1).ascFactorial k
  let P := fun t : ℕ => 4*b t ≤ b (t+d)
  letI : DecidablePred P := fun t => Nat.decLe _ _
  let n := Nat.findGreatest P (k*d)
  let w := (n+1)*(n+d+1+k)
  change P n ∧ b (n+d)*w < 4*b n*(w+k*d)
  have start : ∀ j : ℕ, 1 ≤ j → 4 * Nat.ascFactorial 1 j ≤ (d+1).ascFactorial j := by
    intro j hj
    induction j, hj using Nat.le_induction with
    | base => simp [Nat.ascFactorial]; omega
    | succ j _ ih =>
      rw [Nat.ascFactorial_succ, Nat.ascFactorial_succ, mul_left_comm]
      exact Nat.mul_le_mul (by omega) ih
  have h0 : P 0 := by simpa [P, b] using start k (by omega)
  have hn : P n := Nat.findGreatest_spec (Nat.zero_le _) h0
  refine ⟨hn, ?_⟩
  have kp : 0 < k := by omega
  have hp : (k+1)^k < 4*k^k := by
    have h : (1 + (k : ℝ)⁻¹)^k < 4 :=
      lt_of_le_of_lt Real.one_add_inv_pow_le_exp (by linarith [Real.exp_one_lt_three])
    have h' := mul_lt_mul_of_pos_right h (show 0 < (k : ℝ)^k by positivity)
    rw [← mul_pow, add_mul, one_mul, inv_mul_cancel₀ (by positivity)] at h'
    exact_mod_cast h'
  have scale : ∀ j : ℕ, k^j * (k*d+d+1).ascFactorial j ≤
      (k+1)^j * (k*d+1).ascFactorial j := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ, pow_succ, Nat.ascFactorial_succ, Nat.ascFactorial_succ]
      have step : k*(k*d+d+1+j) ≤ (k+1)*(k*d+1+j) := by nlinarith
      convert Nat.mul_le_mul step ih using 1 <;> ring
  have last : ¬ P (k*d) := by
    intro he
    have hh := (Nat.mul_le_mul_left (k^k) he).trans (scale k)
    have hl := Nat.mul_lt_mul_of_pos_right hp (show 0 < b (k*d) from Nat.ascFactorial_pos _ _)
    exact hl.not_ge (hh.trans' (show 4*k^k*b (k*d) ≤ k^k*(4*b (k*d)) by ring_nf; exact le_rfl))
  have bound : n ≤ k*d := Nat.findGreatest_le _
  have ne : n ≠ k*d := fun e => last (e ▸ hn)
  have next : b (n+1+d) < 4*b (n+1) :=
    lt_of_not_ge (Nat.findGreatest_is_greatest (show n < n+1 by omega)
      (show n+1 ≤ k*d by omega) : ¬ P (n+1))
  rw [show n+1+d = n+d+1 by omega] at next
  have shift (t : ℕ) : (t+1)*b (t+1) = (t+1+k)*b t :=
    Nat.succ_ascFactorial (t+1) k
  calc
    _ = (n+1)*((n+d+1+k)*b (n+d)) := by unfold w; ring
    _ = (n+1)*((n+d+1)*b (n+d+1)) := by rw [shift]
    _ < (n+1)*((n+d+1)*(4*b (n+1))) :=
      Nat.mul_lt_mul_of_pos_left (Nat.mul_lt_mul_of_pos_left next (by omega)) (by omega)
    _ = 4*(n+d+1)*((n+1)*b (n+1)) := by ring
    _ = _ := by rw [shift]; unfold w; ring
