import OMAStatements.S_mo_463806

theorem OMA.solution : type_of% @OMA.S_mo_463806.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro f hf0 hdiag hsub h2 m t hm
    induction t with
    | zero =>
      simp only [pow_zero, one_mul, div_self (by positivity : (m : ℝ) ≠ 0), one_pow]
      exact hdiag m hm
    | succ t ih =>
      have hk : 1 ≤ 2 ^ t * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
      have h1 : f m (2 ^ (t + 1) * m) ≤ f m (2 ^ t * m) * f (2 ^ t * m) (2 ^ (t + 1) * m) :=
        hsub m (2 ^ t * m) (2 ^ (t + 1) * m) hm (by nlinarith [Nat.one_le_pow t 2 (by norm_num)]) (by ring_nf; omega)
      have hstep : f (2 ^ t * m) (2 ^ (t + 1) * m) ≤ (1 : ℝ) / 4 := by
        rw [show 2 ^ (t + 1) * m = 2 * (2 ^ t * m) by ring]
        exact h2 (2 ^ t * m) hk
      calc f m (2 ^ (t + 1) * m)
          ≤ f m (2 ^ t * m) * f (2 ^ t * m) (2 ^ (t + 1) * m) := h1
        _ ≤ ((m : ℝ) / ((2 ^ t * m : ℕ) : ℝ)) ^ 2 * ((1 : ℝ) / 4) :=
            mul_le_mul ih hstep (hf0 _ _) (by positivity)
        _ = ((m : ℝ) / ((2 ^ (t + 1) * m : ℕ) : ℝ)) ^ 2 := by
            push_cast; field_simp; ring
  · intro f hf0 hdiag hsub hmono h2 m n hm hmn
    have hdyadic : ∀ t : ℕ, f m (2 ^ t * m) ≤ ((m : ℝ) / ((2 ^ t * m : ℕ) : ℝ)) ^ 2 := by
      intro t
      induction t with
      | zero =>
        simp only [pow_zero, one_mul, div_self (by positivity : (m : ℝ) ≠ 0), one_pow]
        exact hdiag m hm
      | succ t ih =>
        have hk : 1 ≤ 2 ^ t * m := Nat.one_le_iff_ne_zero.mpr (by positivity)
        have h1 := hsub m (2 ^ t * m) (2 ^ (t + 1) * m) hm (by nlinarith [Nat.one_le_pow t 2 (by norm_num)]) (by ring_nf; omega)
        have hstep : f (2 ^ t * m) (2 ^ (t + 1) * m) ≤ (1 : ℝ) / 4 := by
          rw [show 2 ^ (t + 1) * m = 2 * (2 ^ t * m) by ring]
          exact h2 (2 ^ t * m) hk
        calc f m (2 ^ (t + 1) * m)
            ≤ f m (2 ^ t * m) * f (2 ^ t * m) (2 ^ (t + 1) * m) := h1
          _ ≤ ((m : ℝ) / ((2 ^ t * m : ℕ) : ℝ)) ^ 2 * ((1 : ℝ) / 4) :=
              mul_le_mul ih hstep (hf0 _ _) (by positivity)
          _ = ((m : ℝ) / ((2 ^ (t + 1) * m : ℕ) : ℝ)) ^ 2 := by
              push_cast; field_simp; ring
    set t := Nat.log 2 (n / m)
    have hq_pos : 0 < n / m := Nat.div_pos hmn hm
    have hle_q : 2 ^ t ≤ n / m := Nat.pow_log_le_self 2 hq_pos.ne'
    have hlt_q : n / m < 2 ^ (t + 1) := Nat.lt_pow_succ_log_self (by norm_num) (n / m)
    have hlo : 2 ^ t * m ≤ n := (Nat.le_div_iff_mul_le hm).mp hle_q
    have hhi : n ≤ 2 * (2 ^ t * m) := by
      have : n < 2 ^ (t + 1) * m := (Nat.div_lt_iff_lt_mul hm).mp hlt_q
      linarith [show 2 ^ (t + 1) * m = 2 * (2 ^ t * m) by ring]
    have h1 := hmono m (2 ^ t * m) n hm (by nlinarith [Nat.one_le_pow t 2 (by norm_num)]) hlo
    have h2' := hdyadic t
    have hrat : ((m : ℝ) / ((2 ^ t * m : ℕ) : ℝ)) ^ 2 ≤ 4 * ((m : ℝ) / (n : ℝ)) ^ 2 := by
      have hpos_m : (0 : ℝ) < (m : ℝ) := by exact_mod_cast hm
      have hpos_d : (0 : ℝ) < ((2 ^ t * m : ℕ) : ℝ) := by positivity
      have hpos_n : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (lt_of_lt_of_le hm hmn)
      have hhi_r : (n : ℝ) ≤ 2 * ((2 ^ t * m : ℕ) : ℝ) := by exact_mod_cast hhi
      have hstep : (m : ℝ) / ((2 ^ t * m : ℕ) : ℝ) ≤ 2 * ((m : ℝ) / (n : ℝ)) := by
        rw [div_le_iff₀ hpos_d]
        have : (m : ℝ) * (n : ℝ) ≤ 2 * (m : ℝ) * ((2 ^ t * m : ℕ) : ℝ) := by nlinarith
        calc (m : ℝ) = (m : ℝ) * (n : ℝ) / (n : ℝ) := by field_simp
          _ ≤ (2 * (m : ℝ) * ((2 ^ t * m : ℕ) : ℝ)) / (n : ℝ) := div_le_div_of_nonneg_right this hpos_n.le
          _ = 2 * ((m : ℝ) / (n : ℝ)) * ((2 ^ t * m : ℕ) : ℝ) := by ring
      nlinarith [div_nonneg hpos_m.le hpos_d.le]
    linarith
  · intro Ω ι _ _ q ind p M hq hqsum hp hM
    calc (Fintype.card ι : ℝ) * p
        = ∑ _i : ι, p := by simp
      _ ≤ ∑ i : ι, ∑ ω : Ω, q ω * ind i ω := Finset.sum_le_sum fun i _ => hp i
      _ = ∑ ω : Ω, q ω * ∑ i : ι, ind i ω := by
          rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun ω _ => (Finset.mul_sum ..).symm
      _ ≤ ∑ ω : Ω, q ω * M :=
          Finset.sum_le_sum fun ω _ => mul_le_mul_of_nonneg_left (hM ω) (hq ω)
      _ = (∑ ω : Ω, q ω) * M := (Finset.sum_mul ..).symm
      _ = M := by rw [hqsum, one_mul]
