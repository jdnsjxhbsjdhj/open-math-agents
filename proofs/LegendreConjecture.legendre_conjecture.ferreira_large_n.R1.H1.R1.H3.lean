import OMAReductions.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of `OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H3`:
for all sufficiently large `p`, `Nat.log 2 (p + 2 * p.sqrt) * log (p + 2 * p.sqrt) ≤ sqrt p / 2`,
via `isLittleO_log_rpow_atTop` at exponent `1 / 4`.
-/

namespace OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H3

theorem main :
    OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H3 := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let c : ℝ := Real.sqrt (Real.log 2 / 8)
  have hc_pos : 0 < c := Real.sqrt_pos.mpr (by positivity)
  have ho : Real.log =o[Filter.atTop] fun x : ℝ => x ^ (1 / 4 : ℝ) :=
    isLittleO_log_rpow_atTop (by norm_num)
  have hbound_real : ∀ᶠ x : ℝ in Filter.atTop, ‖Real.log x‖ ≤ c * ‖x ^ (1 / 4 : ℝ)‖ :=
    ho.bound hc_pos
  have hbound_nat : ∀ᶠ p : ℕ in Filter.atTop,
      ‖Real.log (p : ℝ)‖ ≤ c * ‖(p : ℝ) ^ (1 / 4 : ℝ)‖ :=
    tendsto_natCast_atTop_atTop.eventually hbound_real
  filter_upwards [hbound_nat, Filter.eventually_ge_atTop (3 : ℕ)] with p hbp hp3
  let m : ℕ := p + 2 * p.sqrt
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast (show 0 < p by omega)
  have hp_ge1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (show 1 ≤ p by omega)
  have hlogp_nonneg : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg hp_ge1
  have hrpow_nonneg : 0 ≤ (p : ℝ) ^ (1 / 4 : ℝ) := Real.rpow_nonneg hp_pos.le _
  rw [Real.norm_of_nonneg hlogp_nonneg, Real.norm_of_nonneg hrpow_nonneg] at hbp
  have hsq_logp : (Real.log (p : ℝ)) ^ 2 ≤ (Real.log 2 / 8) * Real.sqrt (p : ℝ) := by
    have h1 : (Real.log (p : ℝ)) ^ 2 ≤ (c * (p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 :=
      pow_le_pow_left₀ hlogp_nonneg hbp 2
    have h2 : (c * (p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = c ^ 2 * ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 := by ring
    have hc2 : c ^ 2 = Real.log 2 / 8 := Real.sq_sqrt (by positivity)
    have hrpow2 : ((p : ℝ) ^ (1 / 4 : ℝ)) ^ 2 = Real.sqrt (p : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hp_pos.le, Real.sqrt_eq_rpow]
      norm_num
    rw [h2, hc2, hrpow2] at h1
    exact h1
  have hm_pos : 0 < m := by dsimp [m]; omega
  have hm_ge1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (show 1 ≤ m by omega)
  have hlogm_nonneg : 0 ≤ Real.log (m : ℝ) := Real.log_nonneg hm_ge1
  have hm_le_sq : m ≤ p * p := by
    have hsp : p.sqrt ≤ p := Nat.sqrt_le_self p
    dsimp [m]
    nlinarith
  have hlogm_le : Real.log (m : ℝ) ≤ 2 * Real.log (p : ℝ) := by
    calc
      Real.log (m : ℝ) ≤ Real.log ((p : ℝ) * (p : ℝ)) :=
        Real.log_le_log (by exact_mod_cast hm_pos) (by exact_mod_cast hm_le_sq)
      _ = 2 * Real.log (p : ℝ) := by
        rw [Real.log_mul hp_pos.ne' hp_pos.ne']
        ring
  have hpow2 : ((2 : ℕ) ^ Nat.log 2 m : ℝ) ≤ (m : ℝ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hnatlog : (Nat.log 2 m : ℝ) * Real.log 2 ≤ Real.log (m : ℝ) := by
    have hpow2' : (2 : ℝ) ^ Nat.log 2 m ≤ (m : ℝ) := by simpa using hpow2
    have hpos2 : (0 : ℝ) < (2 : ℝ) ^ Nat.log 2 m := by positivity
    calc
      (Nat.log 2 m : ℝ) * Real.log 2 = Real.log ((2 : ℝ) ^ Nat.log 2 m) := by
        rw [Real.log_pow]
      _ ≤ Real.log (m : ℝ) := Real.log_le_log hpos2 hpow2'
  have hmul : ((Nat.log 2 m : ℝ) * Real.log (m : ℝ)) * Real.log 2 ≤
      (Real.sqrt (p : ℝ) / 2) * Real.log 2 := by
    have h1 : ((Nat.log 2 m : ℝ) * Real.log 2) * Real.log (m : ℝ) ≤
        Real.log (m : ℝ) * Real.log (m : ℝ) :=
      mul_le_mul_of_nonneg_right hnatlog hlogm_nonneg
    have h2 : Real.log (m : ℝ) * Real.log (m : ℝ) ≤ (2 * Real.log (p : ℝ)) * (2 * Real.log (p : ℝ)) :=
      mul_le_mul hlogm_le hlogm_le hlogm_nonneg (by positivity)
    nlinarith
  exact le_of_mul_le_mul_right hmul hlog2_pos

end OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H3

theorem OMA.solution :
    OMA.R_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1.H3 :=
  OMA.P_LegendreConjecture_legendre_conjecture_ferreira_large_n_R1_H1_R1_H3.main
