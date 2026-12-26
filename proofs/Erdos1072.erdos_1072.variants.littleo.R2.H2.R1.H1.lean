import OMAReductions.R_Erdos1072_erdos_1072_variants_littleo_R2_H2_R1

open Filter

theorem OMA.solution : OMA.R_Erdos1072_erdos_1072_variants_littleo_R2_H2_R1.H1 := by
  have h2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  refine ⟨6, by decide, eventually_atTop.1 ?_⟩
  filter_upwards [eventually_ge_atTop 2,
    tendsto_natCast_atTop_atTop.eventually (Chebyshev.eventually_primeCounting_le h2)]
    with x hx h
  have hs : {p : ℕ | p.Prime} ∩ Set.Icc 0 x = (Nat.primesLE x : Set ℕ) := by
    ext p
    simp [Nat.mem_primesLE, and_comm]
  rw [hs, Set.ncard_coe_finset, Nat.primesLE_card_eq_primeCounting]
  simp only [Nat.floor_natCast] at h
  have hl := Real.log_le_log (by norm_num : (0 : ℝ) < 2) (show (2 : ℝ) ≤ x by exact_mod_cast hx)
  have hp := (le_div_iff₀ (h2.trans_le hl)).mp h
  rw [show Real.log 4 = 2 * Real.log 2 by
    rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num] at hp
  have hd := Real.log_le_log (by positivity : (0 : ℝ) < 2 ^ Nat.log 2 x)
    (show (2 : ℝ) ^ Nat.log 2 x ≤ x by exact_mod_cast Nat.pow_log_le_self 2 (by omega : x ≠ 0))
  rw [Real.log_pow] at hd
  suffices (Nat.primeCounting x : ℝ) * ((Nat.log 2 x : ℝ) + 1) ≤ 6 * x by
    exact_mod_cast this
  apply le_of_mul_le_mul_right _ h2
  rw [mul_assoc]
  calc
    _ ≤ (Nat.primeCounting x : ℝ) * (2 * Real.log x) :=
      mul_le_mul_of_nonneg_left (by linarith) (by positivity)
    _ ≤ _ := by linarith
