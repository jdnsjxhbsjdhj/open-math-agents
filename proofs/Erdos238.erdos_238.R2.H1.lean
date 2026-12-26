import OMAReductions.R_Erdos238_erdos_238_R2
import Mathlib

open Filter

theorem OMA.solution : OMA.R_Erdos238_erdos_238_R2.H1 := by
  intro h2 c₁ hc₁ c₂ hc₂
  obtain ⟨N, hN⟩ := h2 (⌈2 * c₁⌉₊) c₂
  rw [eventually_atTop]
  refine ⟨((max N 2 : ℕ) : ℝ), fun x hx => ?_⟩
  have hNx : (N : ℝ) ≤ x := le_trans (by exact_mod_cast le_max_left N 2) hx
  have h2x : (2 : ℝ) ≤ x := le_trans (by exact_mod_cast le_max_right N 2) hx
  have hX2 : 2 ≤ ⌊x⌋₊ := Nat.le_floor h2x
  obtain ⟨k, hk, f, m, hf, hg⟩ := hN ⌊x⌋₊ (Nat.le_floor hNx)
  refine ⟨k, ?_, f, m, fun i => ⟨le_trans (by exact_mod_cast (hf i).1) (Nat.floor_le (by linarith)), (hf i).2⟩,
    fun i => hg i⟩
  have hLR : (1 : ℝ) ≤ (Nat.log 2 ⌊x⌋₊ : ℝ) := by
    exact_mod_cast Nat.le_log_of_pow_le (by norm_num) (by simpa using hX2)
  have hlogx : Real.log x < ((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) * Real.log 2 := by
    have h1 : x < (2 : ℝ) ^ (Nat.log 2 ⌊x⌋₊ + 1) := by
      have hlt := Nat.lt_pow_succ_log_self (b := 2) (by norm_num) ⌊x⌋₊
      have : ((⌊x⌋₊ + 1 : ℕ) : ℝ) ≤ ((2 ^ (Nat.log 2 ⌊x⌋₊ + 1) : ℕ) : ℝ) := by
        exact_mod_cast Nat.succ_le_of_lt hlt
      push_cast at this
      linarith [Nat.lt_floor_add_one x]
    have h := Real.log_lt_log (by linarith) h1
    rw [Real.log_pow] at h
    push_cast at h
    exact h
  have hl2 : Real.log 2 < 1 := by
    have h := Real.log_two_lt_d9
    linarith
  have hl0 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hb : ((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) * Real.log 2 ≤ 2 * (Nat.log 2 ⌊x⌋₊ : ℝ) := by nlinarith
  have hceil : 2 * c₁ ≤ (⌈2 * c₁⌉₊ : ℝ) := Nat.le_ceil _
  have hkR : (⌈2 * c₁⌉₊ : ℝ) * (Nat.log 2 ⌊x⌋₊ : ℝ) < k := by exact_mod_cast hk
  calc c₁ * Real.log x < c₁ * (((Nat.log 2 ⌊x⌋₊ : ℝ) + 1) * Real.log 2) :=
        mul_lt_mul_of_pos_left hlogx hc₁
    _ ≤ c₁ * (2 * (Nat.log 2 ⌊x⌋₊ : ℝ)) := mul_le_mul_of_nonneg_left hb hc₁.le
    _ = (2 * c₁) * (Nat.log 2 ⌊x⌋₊ : ℝ) := by ring
    _ ≤ (⌈2 * c₁⌉₊ : ℝ) * (Nat.log 2 ⌊x⌋₊ : ℝ) :=
        mul_le_mul_of_nonneg_right hceil (by positivity)
    _ < k := hkR
