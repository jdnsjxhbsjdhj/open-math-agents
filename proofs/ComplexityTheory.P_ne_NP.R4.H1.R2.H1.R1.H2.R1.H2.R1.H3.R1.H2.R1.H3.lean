import OMAReductions.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1

open Filter Asymptotics

namespace OMA.GrowthH3

private lemma eventually_const_mul_pow_le_two_pow (k C : ℕ) :
    ∀ᶠ j : ℕ in atTop, C * j ^ k ≤ 2 ^ j := by
  have hlog : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
  have h := isLittleO_pow_exp_pos_mul_atTop k hlog
  have hev : ∀ᶠ x : ℝ in atTop, (C : ℝ) * ‖x ^ k‖ ≤ ‖Real.exp (Real.log 2 * x)‖ :=
    (isLittleO_iff_nat_mul_le'.1 h C)
  filter_upwards [hev.natCast_atTop] with j hj
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (j : ℝ) ^ k),
    Real.norm_of_nonneg (Real.exp_pos _).le] at hj
  have hexp : Real.exp (Real.log 2 * (j : ℝ)) = (2 : ℝ) ^ j := by
    rw [mul_comm, Real.exp_nat_mul, Real.exp_log (by norm_num : (0 : ℝ) < 2)]
  rw [hexp] at hj
  exact_mod_cast hj

private lemma eventually_growth (d : ℕ) :
    ∀ᶠ j : ℕ in atTop, (36 * 3 ^ d + 3) * (j + 1) ^ (d + 1) ≤ 2 ^ j := by
  filter_upwards [eventually_const_mul_pow_le_two_pow (d + 1)
    ((36 * 3 ^ d + 3) * 2 ^ (d + 1)), eventually_ge_atTop 1] with j hj hj1
  have hpow : (j + 1) ^ (d + 1) ≤ 2 ^ (d + 1) * j ^ (d + 1) := by
    have hle : j + 1 ≤ 2 * j := by omega
    have hp := Nat.pow_le_pow_left hle (d + 1)
    simpa [mul_pow] using hp
  calc
    (36 * 3 ^ d + 3) * (j + 1) ^ (d + 1)
        ≤ (36 * 3 ^ d + 3) * (2 ^ (d + 1) * j ^ (d + 1)) :=
      Nat.mul_le_mul_left _ hpow
    _ = ((36 * 3 ^ d + 3) * 2 ^ (d + 1)) * j ^ (d + 1) := by ring
    _ ≤ 2 ^ j := hj

private lemma polynomial_bound (d n j : ℕ) (hn : n ≤ 2 * j + 1) :
    (2 * (18 * n ^ d + 1) + 1) * (j + 1) ≤
      (36 * 3 ^ d + 3) * (j + 1) ^ (d + 1) := by
  have hnp : n ≤ 3 * (j + 1) := by omega
  have hpow : n ^ d ≤ (3 * (j + 1)) ^ d := Nat.pow_le_pow_left hnp d
  have hpow' : n ^ d ≤ 3 ^ d * (j + 1) ^ d := by
    simpa [mul_pow] using hpow
  have hone : 1 ≤ (j + 1) ^ d := Nat.one_le_pow' d j
  have h36 : 36 * n ^ d ≤ 36 * (3 ^ d * (j + 1) ^ d) :=
    Nat.mul_le_mul_left 36 hpow'
  have h3 : 3 ≤ 3 * (j + 1) ^ d := by
    simpa using Nat.mul_le_mul_left 3 hone
  have hsum : 2 * (18 * n ^ d + 1) + 1 ≤ (36 * 3 ^ d + 3) * (j + 1) ^ d := by
    calc
      2 * (18 * n ^ d + 1) + 1 = 36 * n ^ d + 3 := by ring
      _ ≤ 36 * (3 ^ d * (j + 1) ^ d) + 3 * (j + 1) ^ d := add_le_add h36 h3
      _ = (36 * 3 ^ d + 3) * (j + 1) ^ d := by ring
  rw [pow_succ]
  have hmul := Nat.mul_le_mul_right (j + 1) hsum
  simpa [Nat.mul_assoc] using hmul

end OMA.GrowthH3

open OMA.GrowthH3

theorem OMA.solution : OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := by
  unfold OMA.R_ComplexityTheory_P_ne_NP_R4_H1_R2_H1_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3
  simp only
  intro d
  obtain ⟨N, hN⟩ := eventually_atTop.1 (eventually_growth d)
  refine ⟨2 * N + 2, ?_⟩
  intro n hn
  change 2 * (18 * n ^ d + 1) < 2 ^ (n / 2) / (n / 2 + 1)
  let j := n / 2
  have hdecomp : 2 * j + n % 2 = n := by
    dsimp [j]
    simpa [Nat.mul_comm] using Nat.div_add_mod n 2
  have hmod : n % 2 < 2 := Nat.mod_lt n (by decide)
  have hnj : N ≤ j := by omega
  have hnj2 : n ≤ 2 * j + 1 := by omega
  have hprod : (2 * (18 * n ^ d + 1) + 1) * (j + 1) ≤ 2 ^ j :=
    (polynomial_bound d n j hnj2).trans (hN j hnj)
  have hle : 2 * (18 * n ^ d + 1) + 1 ≤ 2 ^ j / (j + 1) :=
    (Nat.le_div_iff_mul_le (Nat.succ_pos j)).2 hprod
  have hlt : 2 * (18 * n ^ d + 1) < 2 ^ j / (j + 1) :=
    (Nat.lt_succ_self _).trans_le hle
  simpa [j] using hlt
