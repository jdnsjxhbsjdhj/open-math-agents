import OMAReductions.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1

namespace Erdos345H1Proof

private lemma card_shifted_300 :
    10 ≤ ((Nat.primesLE 301).filter (fun p => p - 1 ∣ 300)).card := by
  decide +kernel

private lemma exp_bound_300 :
    Real.exp ((23 / 50 : ℝ) * Real.log 300 / Real.log (Real.log 300)) < 10 := by
  have he_lt : Real.exp 1 < (2.72 : ℝ) := by linarith [Real.exp_one_lt_d9]
  have he_gt : (2.71 : ℝ) < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_pos : (0 : ℝ) < Real.exp 1 := Real.exp_pos 1
  have h5_lt : (5 : ℝ) < Real.log 300 := by
    have hpow : Real.exp 5 < (300 : ℝ) := by
      have h1 : Real.exp 5 = Real.exp 1 ^ 5 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h1]
      have h2 : Real.exp 1 ^ 5 < (2.72 : ℝ) ^ 5 :=
        pow_lt_pow_left₀ he_lt he_pos.le (by norm_num)
      linarith [show (2.72 : ℝ) ^ 5 < 300 by norm_num]
    have := Real.log_lt_log (Real.exp_pos 5) hpow
    rwa [Real.log_exp] at this
  have hlt_6 : Real.log 300 < (6 : ℝ) := by
    have hpow : (300 : ℝ) < Real.exp 6 := by
      have h1 : Real.exp 6 = Real.exp 1 ^ 6 := by
        rw [← Real.exp_nat_mul]
        norm_num
      rw [h1]
      have h2 : (2.71 : ℝ) ^ 6 < Real.exp 1 ^ 6 :=
        pow_lt_pow_left₀ he_gt (by norm_num) (by norm_num)
      linarith [show (300 : ℝ) < (2.71 : ℝ) ^ 6 by norm_num]
    have := Real.log_lt_log (by norm_num : (0 : ℝ) < 300) hpow
    rwa [Real.log_exp] at this
  have hloglog : (3 / 2 : ℝ) < Real.log (Real.log 300) := by
    have h3 : Real.exp (3 / 2 : ℝ) < (5 : ℝ) := by
      have hsq : Real.exp (3 / 2 : ℝ) ^ 2 < (5 : ℝ) ^ 2 := by
        have h1 : Real.exp (3 / 2 : ℝ) ^ 2 = Real.exp 1 ^ 3 := by
          rw [← Real.exp_nat_mul, ← Real.exp_nat_mul]
          norm_num
        rw [h1]
        have h2 : Real.exp 1 ^ 3 < (2.72 : ℝ) ^ 3 :=
          pow_lt_pow_left₀ he_lt he_pos.le (by norm_num)
        linarith [show (2.72 : ℝ) ^ 3 < (5 : ℝ) ^ 2 by norm_num]
      nlinarith [Real.exp_pos (3 / 2 : ℝ)]
    have := Real.log_lt_log (Real.exp_pos (3 / 2 : ℝ)) (lt_trans h3 h5_lt)
    rwa [Real.log_exp] at this
  have hfrac : (23 / 50 : ℝ) * Real.log 300 / Real.log (Real.log 300) < 2 := by
    rw [div_lt_iff₀ (by linarith : (0 : ℝ) < Real.log (Real.log 300))]
    nlinarith
  have hexp2 : Real.exp 2 < (10 : ℝ) := by
    have h1 : Real.exp 2 = Real.exp 1 ^ 2 := by
      rw [← Real.exp_nat_mul]
      norm_num
    rw [h1]
    have h2 : Real.exp 1 ^ 2 < (2.72 : ℝ) ^ 2 :=
      pow_lt_pow_left₀ he_lt he_pos.le (by norm_num)
    linarith [show (2.72 : ℝ) ^ 2 < 10 by norm_num]
  exact lt_trans (Real.exp_lt_exp.mpr hfrac) hexp2

theorem main : OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1.H1 := by
  intro B hB
  refine ⟨300, hB, ?_⟩
  have hc : (10 : ℝ) ≤ (((Nat.primesLE (300 + 1)).filter (fun p => p - 1 ∣ 300)).card : ℝ) := by
    exact_mod_cast card_shifted_300
  have hb : Real.exp ((23 / 50 : ℝ) * Real.log (300 : ℕ) / Real.log (Real.log (300 : ℕ))) < 10 := by
    simpa using exp_bound_300
  exact lt_of_lt_of_le hb hc

end Erdos345H1Proof

theorem OMA.solution : OMA.R_Erdos345_erdos_345_R1_H1_R1_H1_R1_H2_R1.H1 :=
  Erdos345H1Proof.main
