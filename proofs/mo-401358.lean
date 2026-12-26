import OMAStatements.S_mo_401358
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_401358.main := by
  have hlog_sqrt : ∀ x : ℝ, 0 < x → Real.log x ≤ 2 * Real.sqrt x := by
    intro x hx
    have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
    have hsq : Real.sqrt x ^ 2 = x := Real.sq_sqrt hx.le
    calc Real.log x = Real.log (Real.sqrt x ^ 2) := by rw [hsq]
      _ = 2 * Real.log (Real.sqrt x) := by rw [Real.log_pow]; norm_num
      _ ≤ 2 * (Real.sqrt x - 1) := by linarith [Real.log_le_sub_one_of_pos hspos]
      _ ≤ 2 * Real.sqrt x := by linarith
  refine ⟨?_, ?_, ?_⟩
  · intro x hx
    refine ⟨hlog_sqrt x hx, fun h1 ↦ ⟨?_, ?_⟩⟩
    · exact div_nonneg (Real.log_nonneg h1) (by linarith)
    · have h := hlog_sqrt x hx
      have hspos : 0 < Real.sqrt x := Real.sqrt_pos.mpr hx
      have hsq : Real.sqrt x * Real.sqrt x = x := Real.mul_self_sqrt hx.le
      calc Real.log x / x ≤ (2 * Real.sqrt x) / x := div_le_div_of_nonneg_right h hx.le
        _ = (2 * Real.sqrt x) / (Real.sqrt x * Real.sqrt x) := by rw [hsq]
        _ = 2 / Real.sqrt x := by field_simp [hspos.ne']
  · intro T B m I hT hB hI hTB
    have hle : Real.log (T : ℝ) ≤ (m : ℝ) * Real.log (B : ℝ) := by
      have hcast : (T : ℝ) ≤ (B : ℝ) ^ m := by exact_mod_cast hTB
      calc Real.log (T : ℝ) ≤ Real.log ((B : ℝ) ^ m) :=
            Real.log_le_log (by exact_mod_cast hT) hcast
        _ = (m : ℝ) * Real.log (B : ℝ) := Real.log_pow _ _
    exact div_le_div_of_nonneg_right hle hI.le
  · intro T I C k hC hT hI hbd htend
    refine squeeze_zero (g := fun N ↦ Real.log C / (I N : ℝ) + (2 * (k : ℝ)) / Real.sqrt (I N : ℝ)) (fun N ↦ ?_) (fun N ↦ ?_) ?_
    · exact div_nonneg (Real.log_nonneg (by exact_mod_cast hT N)) (by exact_mod_cast (Nat.zero_le (I N)))
    · have hTN : (0 : ℝ) < T N := by exact_mod_cast hT N
      have hIN : (0 : ℝ) < I N := by exact_mod_cast hI N
      have hlog_le : Real.log (T N : ℝ) ≤ Real.log C + (k : ℝ) * (2 * Real.sqrt (I N : ℝ)) := by
        calc Real.log (T N : ℝ) ≤ Real.log (C * (I N : ℝ) ^ k) := Real.log_le_log hTN (hbd N)
          _ = Real.log C + Real.log ((I N : ℝ) ^ k) := Real.log_mul (by linarith) (pow_ne_zero k hIN.ne')
          _ = Real.log C + (k : ℝ) * Real.log (I N : ℝ) := by rw [Real.log_pow]
          _ ≤ Real.log C + (k : ℝ) * (2 * Real.sqrt (I N : ℝ)) := by
              have := hlog_sqrt (I N : ℝ) hIN
              nlinarith
      have hsq : Real.sqrt (I N : ℝ) * Real.sqrt (I N : ℝ) = (I N : ℝ) := Real.mul_self_sqrt hIN.le
      have hspos : 0 < Real.sqrt (I N : ℝ) := Real.sqrt_pos.mpr hIN
      calc Real.log (T N : ℝ) / (I N : ℝ)
          ≤ (Real.log C + (k : ℝ) * (2 * Real.sqrt (I N : ℝ))) / (I N : ℝ) :=
            div_le_div_of_nonneg_right hlog_le hIN.le
        _ = Real.log C / (I N : ℝ) + (2 * (k : ℝ)) / Real.sqrt (I N : ℝ) := by
            rw [add_div]
            congr 1
            calc (k : ℝ) * (2 * Real.sqrt (I N : ℝ)) / (I N : ℝ)
                = (k : ℝ) * (2 * Real.sqrt (I N : ℝ)) / (Real.sqrt (I N : ℝ) * Real.sqrt (I N : ℝ)) := by rw [hsq]
              _ = (2 * (k : ℝ)) / Real.sqrt (I N : ℝ) := by field_simp [hspos.ne']
    · have hIreal : Filter.Tendsto (fun N ↦ (I N : ℝ)) Filter.atTop Filter.atTop :=
        tendsto_natCast_atTop_atTop.comp htend
      have h1 : Filter.Tendsto (fun N ↦ Real.log C / (I N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hIreal
      have hsqrt : Filter.Tendsto (fun N ↦ Real.sqrt (I N : ℝ)) Filter.atTop Filter.atTop := by
        rw [Filter.tendsto_atTop_atTop] at hIreal ⊢
        intro b
        obtain ⟨N₀, hN₀⟩ := hIreal (max b 0 ^ 2)
        refine ⟨N₀, fun N hN ↦ ?_⟩
        have := Real.sqrt_le_sqrt (hN₀ N hN)
        rw [Real.sqrt_sq (le_max_right b 0)] at this
        exact le_trans (le_max_left b 0) this
      have h2 : Filter.Tendsto (fun N ↦ (2 * (k : ℝ)) / Real.sqrt (I N : ℝ)) Filter.atTop (nhds 0) :=
        tendsto_const_nhds.div_atTop hsqrt
      simpa using h1.add h2
