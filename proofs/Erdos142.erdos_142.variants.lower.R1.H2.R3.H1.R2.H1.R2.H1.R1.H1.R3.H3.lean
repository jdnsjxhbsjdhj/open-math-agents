import OMAReductions.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3

theorem OMA.solution : OMA.R_Erdos142_erdos_142_variants_lower_R1_H2_R3_H1_R2_H1_R2_H1_R1_H1_R3.H3 := by
  intro K D p q _ A hK hD hq2 hple
  refine ⟨1, fun _ => 1, fun _ x => if x ∈ A then 1 else 0, fun v => v 0, ?_, ?_, ?_⟩
  · simp [hammingDist_self]
  · have hlog : 0 ≤ Real.log (q : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
    have hbase : 2 ≤ 2 + Real.log (q : ℝ) := by linarith
    have hpow : (2 : ℝ) ≤ (2 + Real.log (q : ℝ)) ^ D := by
      calc
        (2 : ℝ) = 2 ^ 1 := by norm_num
        _ ≤ 2 ^ D := pow_le_pow_right₀ (by norm_num) hD
        _ ≤ (2 + Real.log (q : ℝ)) ^ D :=
          pow_le_pow_left₀ (by norm_num) hbase D
    push_cast
    nlinarith
  · simp only [Fin.sum_univ_one]
    let d := hammingDist (fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0)
      (fun x : ZMod p => if x + 1 ∈ A then 1 else 0)
    have hd : d ≤ p := by
      simpa [d, ZMod.card] using
        hammingDist_le_card_fintype
          (x := fun x : ZMod p => if x ∈ A then (1 : ℕ) else 0)
          (y := fun x : ZMod p => if x + 1 ∈ A then 1 else 0)
    have hprod : 12 * q * (d + 1) ≤ 24 * q ^ 3 := by nlinarith
    have hpos : 0 < 12 * q * (d + 1) := by positivity
    have he4 : (24 : ℝ) < Real.exp 4 := by
      have heq : Real.exp 4 = Real.exp 1 * Real.exp 1 * Real.exp 1 * Real.exp 1 := by
        rw [← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
        norm_num
      have hgt : (2.7 : ℝ) < Real.exp 1 := lt_trans (by norm_num) Real.exp_one_gt_d9
      have hsq : (7.29 : ℝ) < Real.exp 1 * Real.exp 1 := by nlinarith
      rw [heq]
      nlinarith
    have hle : ((12 * q * (d + 1) : ℕ) : ℝ) ≤ Real.exp 4 * (q : ℝ) ^ 3 := by
      have hcast : ((12 * q * (d + 1) : ℕ) : ℝ) ≤ 24 * (q : ℝ) ^ 3 := by
        exact_mod_cast hprod
      have hq : (0 : ℝ) ≤ (q : ℝ) ^ 3 := by positivity
      nlinarith
    have hlog : Real.log ((12 * q * (d + 1) : ℕ) : ℝ) ≤ 4 + 3 * Real.log (q : ℝ) := by
      have hq : (0 : ℝ) < (q : ℝ) := by exact_mod_cast (show 0 < q by omega)
      have h := Real.log_le_log (by exact_mod_cast hpos) hle
      rw [Real.log_mul (Real.exp_pos 4).ne' (by positivity), Real.log_exp,
        Real.log_pow] at h
      simpa only [Nat.cast_ofNat] using h
    have hlogq : 0 ≤ Real.log (q : ℝ) :=
      Real.log_nonneg (by exact_mod_cast (show 1 ≤ q by omega))
    have hpow : 2 + Real.log (q : ℝ) ≤ (2 + Real.log (q : ℝ)) ^ D := by
      calc
        2 + Real.log (q : ℝ) = (2 + Real.log (q : ℝ)) ^ 1 := (pow_one _).symm
        _ ≤ (2 + Real.log (q : ℝ)) ^ D :=
          pow_le_pow_right₀ (by linarith) hD
    nlinarith
