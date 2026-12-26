import OMAReductions.R_mo_299508_R1_H2_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of OMA.R_mo_299508_R1_H2_R1_H2_R1.H1 (k = 4 intermediate window)
-- via Roth (1951) / Filaseta (1988) elementary second-difference method on q = m / p^2.

namespace OMA.P_mo_299508_R1_H2_R1_H2_R1_H1

open Filter Real Finset
open scoped Topology

private lemma one_lt_log_of_three_le {m : ℕ} (hm : 3 ≤ m) : 1 < Real.log (m : ℝ) := by
  have h1 : Real.exp 1 < (m : ℝ) := by
    have he : Real.exp 1 < 3 := lt_trans Real.exp_one_lt_d9 (by norm_num)
    have hm3 : (3 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
    linarith
  have h2 := Real.log_lt_log (Real.exp_pos 1) h1
  rwa [Real.log_exp] at h2

private lemma second_diff_gap {m h P s u v w qu qv qw : ℕ}
    (hm : 1 ≤ m) (hP : 1 ≤ P) (hs : 1 ≤ s)
    (hstep : 64 * h * P ^ 2 < 3 * m * s ^ 2)
    (hPu : P ≤ u) (huv : u + s ≤ v) (hvw : v + s ≤ w) (hwP : w ≤ 2 * P)
    (hu1 : m ≤ qu * u ^ 2) (hu2 : qu * u ^ 2 ≤ m + h)
    (hv1 : m ≤ qv * v ^ 2) (hv2 : qv * v ^ 2 ≤ m + h)
    (hw1 : m ≤ qw * w ^ 2) (hw2 : qw * w ^ 2 ≤ m + h) :
    (P : ℝ) ^ 4 ≤ 6 * (m : ℝ) * ((w - u : ℕ) : ℝ) ^ 3 := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  have hPu_r : (P : ℝ) ≤ (u : ℝ) := by exact_mod_cast hPu
  have hPv_r : (P : ℝ) ≤ (v : ℝ) := by exact_mod_cast (by omega : P ≤ v)
  have hPw_r : (P : ℝ) ≤ (w : ℝ) := by exact_mod_cast (by omega : P ≤ w)
  have hu2P : (u : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast (by omega : u ≤ 2 * P)
  have hv2P : (v : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast (by omega : v ≤ 2 * P)
  have hw2P : (w : ℝ) ≤ 2 * (P : ℝ) := by exact_mod_cast hwP
  have hu_pos : (0 : ℝ) < (u : ℝ) := by linarith
  have hv_pos : (0 : ℝ) < (v : ℝ) := by linarith
  have hw_pos : (0 : ℝ) < (w : ℝ) := by linarith
  set a : ℤ := (v : ℤ) - (u : ℤ)
  set b : ℤ := (w : ℤ) - (v : ℤ)
  set D : ℤ := a * ((qw : ℤ) - (qv : ℤ)) - b * ((qv : ℤ) - (qu : ℤ))
  have ha_ge : (s : ℝ) ≤ (a : ℝ) := by
    have : (u : ℝ) + (s : ℝ) ≤ (v : ℝ) := by exact_mod_cast huv
    have ha_eq : (a : ℝ) = (v : ℝ) - (u : ℝ) := by push_cast [a]; ring
    linarith
  have hb_ge : (s : ℝ) ≤ (b : ℝ) := by
    have : (v : ℝ) + (s : ℝ) ≤ (w : ℝ) := by exact_mod_cast hvw
    have hb_eq : (b : ℝ) = (w : ℝ) - (v : ℝ) := by push_cast [b]; ring
    linarith
  have ha_pos : (0 : ℝ) < (a : ℝ) := by linarith
  have hb_pos : (0 : ℝ) < (b : ℝ) := by linarith
  have hab_pos : (0 : ℝ) < (a : ℝ) + (b : ℝ) := by linarith
  set εu : ℝ := (qu : ℝ) - (m : ℝ) / (u : ℝ) ^ 2
  set εv : ℝ := (qv : ℝ) - (m : ℝ) / (v : ℝ) ^ 2
  set εw : ℝ := (qw : ℝ) - (m : ℝ) / (w : ℝ) ^ 2
  have hεu_lo : 0 ≤ εu := by
    dsimp only [εu]
    rw [sub_nonneg, div_le_iff₀ (pow_pos hu_pos 2)]
    exact_mod_cast hu1
  have hεv_lo : 0 ≤ εv := by
    dsimp only [εv]
    rw [sub_nonneg, div_le_iff₀ (pow_pos hv_pos 2)]
    exact_mod_cast hv1
  have hεw_lo : 0 ≤ εw := by
    dsimp only [εw]
    rw [sub_nonneg, div_le_iff₀ (pow_pos hw_pos 2)]
    exact_mod_cast hw1
  have hεu_hi : εu ≤ (h : ℝ) / (P : ℝ) ^ 2 := by
    have h1 : εu ≤ (h : ℝ) / (u : ℝ) ^ 2 := by
      dsimp only [εu]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (pow_pos hu_pos 2)]
      have : (qu : ℝ) * (u : ℝ) ^ 2 ≤ (m : ℝ) + (h : ℝ) := by exact_mod_cast hu2
      linarith
    exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg h) (pow_pos hP_pos 2)
      (pow_le_pow_left₀ hP_pos.le hPu_r 2))
  have hεv_hi : εv ≤ (h : ℝ) / (P : ℝ) ^ 2 := by
    have h1 : εv ≤ (h : ℝ) / (v : ℝ) ^ 2 := by
      dsimp only [εv]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (pow_pos hv_pos 2)]
      have : (qv : ℝ) * (v : ℝ) ^ 2 ≤ (m : ℝ) + (h : ℝ) := by exact_mod_cast hv2
      linarith
    exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg h) (pow_pos hP_pos 2)
      (pow_le_pow_left₀ hP_pos.le hPv_r 2))
  have hεw_hi : εw ≤ (h : ℝ) / (P : ℝ) ^ 2 := by
    have h1 : εw ≤ (h : ℝ) / (w : ℝ) ^ 2 := by
      dsimp only [εw]
      rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ (pow_pos hw_pos 2)]
      have : (qw : ℝ) * (w : ℝ) ^ 2 ≤ (m : ℝ) + (h : ℝ) := by exact_mod_cast hw2
      linarith
    exact h1.trans (div_le_div_of_nonneg_left (Nat.cast_nonneg h) (pow_pos hP_pos 2)
      (pow_le_pow_left₀ hP_pos.le hPw_r 2))
  set M : ℝ := (m : ℝ) * ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) *
      ((u : ℝ) * (v : ℝ) + (v : ℝ) * (w : ℝ) + (w : ℝ) * (u : ℝ))) /
      ((u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2)
  set E : ℝ := (a : ℝ) * εw + (b : ℝ) * εu - ((a : ℝ) + (b : ℝ)) * εv
  have hD_eq : (D : ℝ) = M + E := by
    have ha_eq : (a : ℝ) = (v : ℝ) - (u : ℝ) := by push_cast [a]; ring
    have hb_eq : (b : ℝ) = (w : ℝ) - (v : ℝ) := by push_cast [b]; ring
    have hqu : (qu : ℝ) = (m : ℝ) / (u : ℝ) ^ 2 + εu := by dsimp only [εu]; ring
    have hqv : (qv : ℝ) = (m : ℝ) / (v : ℝ) ^ 2 + εv := by dsimp only [εv]; ring
    have hqw : (qw : ℝ) = (m : ℝ) / (w : ℝ) ^ 2 + εw := by dsimp only [εw]; ring
    have hD_cast : (D : ℝ) = (a : ℝ) * ((qw : ℝ) - (qv : ℝ)) - (b : ℝ) * ((qv : ℝ) - (qu : ℝ)) := by
      push_cast [D]; ring
    rw [hD_cast, hqu, hqv, hqw]
    dsimp only [M, E]
    rw [ha_eq, hb_eq]
    field_simp [hu_pos.ne', hv_pos.ne', hw_pos.ne']
    ring
  have hM_lo : 3 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (64 * (P : ℝ) ^ 4) ≤ M := by
    dsimp only [M]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : 3 * (P : ℝ) ^ 2 ≤ (u : ℝ) * (v : ℝ) + (v : ℝ) * (w : ℝ) + (w : ℝ) * (u : ℝ) := by
      have h1 : (P : ℝ) * (P : ℝ) ≤ (u : ℝ) * (v : ℝ) := mul_le_mul hPu_r hPv_r hP_pos.le hu_pos.le
      have h2 : (P : ℝ) * (P : ℝ) ≤ (v : ℝ) * (w : ℝ) := mul_le_mul hPv_r hPw_r hP_pos.le hv_pos.le
      have h3 : (P : ℝ) * (P : ℝ) ≤ (w : ℝ) * (u : ℝ) := mul_le_mul hPw_r hPu_r hP_pos.le hw_pos.le
      have hsq : (P : ℝ) ^ 2 = (P : ℝ) * (P : ℝ) := sq (P : ℝ)
      linarith
    have hden : (u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2 ≤ 64 * (P : ℝ) ^ 6 := by
      have hu2 : (u : ℝ) ^ 2 ≤ 4 * (P : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ hu_pos.le hu2P 2
        linarith [show (2 * (P : ℝ)) ^ 2 = 4 * (P : ℝ) ^ 2 by ring]
      have hv2 : (v : ℝ) ^ 2 ≤ 4 * (P : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ hv_pos.le hv2P 2
        linarith [show (2 * (P : ℝ)) ^ 2 = 4 * (P : ℝ) ^ 2 by ring]
      have hw2 : (w : ℝ) ^ 2 ≤ 4 * (P : ℝ) ^ 2 := by
        have := pow_le_pow_left₀ hw_pos.le hw2P 2
        linarith [show (2 * (P : ℝ)) ^ 2 = 4 * (P : ℝ) ^ 2 by ring]
      have h1 : (u : ℝ) ^ 2 * (v : ℝ) ^ 2 ≤ (4 * (P : ℝ) ^ 2) * (4 * (P : ℝ) ^ 2) :=
        mul_le_mul hu2 hv2 (by positivity) (by positivity)
      have h2 : (u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2 ≤
          ((4 * (P : ℝ) ^ 2) * (4 * (P : ℝ) ^ 2)) * (4 * (P : ℝ) ^ 2) :=
        mul_le_mul h1 hw2 (by positivity) (by positivity)
      linarith [show ((4 * (P : ℝ) ^ 2) * (4 * (P : ℝ) ^ 2)) * (4 * (P : ℝ) ^ 2) = 64 * (P : ℝ) ^ 6 by ring]
    have hcore : 3 * ((u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2) ≤
        ((u : ℝ) * (v : ℝ) + (v : ℝ) * (w : ℝ) + (w : ℝ) * (u : ℝ)) * (64 * (P : ℝ) ^ 4) := by
      have h1 : 3 * ((u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2) ≤ 3 * (64 * (P : ℝ) ^ 6) := by linarith
      have h2 : 3 * (P : ℝ) ^ 2 * (64 * (P : ℝ) ^ 4) ≤
          ((u : ℝ) * (v : ℝ) + (v : ℝ) * (w : ℝ) + (w : ℝ) * (u : ℝ)) * (64 * (P : ℝ) ^ 4) :=
        mul_le_mul_of_nonneg_right hnum (by positivity)
      linarith [show 3 * (64 * (P : ℝ) ^ 6) = 3 * (P : ℝ) ^ 2 * (64 * (P : ℝ) ^ 4) by ring]
    have hfac_nn : 0 ≤ (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcore hfac_nn
    linarith [show 3 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) *
        ((u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2) =
        (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) *
          (3 * ((u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2)) by ring,
      show (m : ℝ) * ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) *
        ((u : ℝ) * (v : ℝ) + (v : ℝ) * (w : ℝ) + (w : ℝ) * (u : ℝ))) * (64 * (P : ℝ) ^ 4) =
        (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) *
          (((u : ℝ) * (v : ℝ) + (v : ℝ) * (w : ℝ) + (w : ℝ) * (u : ℝ)) * (64 * (P : ℝ) ^ 4)) by ring]
  have hM_hi : M ≤ 12 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (P : ℝ) ^ 4 := by
    dsimp only [M]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have hnum : (u : ℝ) * (v : ℝ) + (v : ℝ) * (w : ℝ) + (w : ℝ) * (u : ℝ) ≤ 12 * (P : ℝ) ^ 2 := by
      have h1 : (u : ℝ) * (v : ℝ) ≤ (2 * (P : ℝ)) * (2 * (P : ℝ)) :=
        mul_le_mul hu2P hv2P hv_pos.le (by positivity)
      have h2 : (v : ℝ) * (w : ℝ) ≤ (2 * (P : ℝ)) * (2 * (P : ℝ)) :=
        mul_le_mul hv2P hw2P hw_pos.le (by positivity)
      have h3 : (w : ℝ) * (u : ℝ) ≤ (2 * (P : ℝ)) * (2 * (P : ℝ)) :=
        mul_le_mul hw2P hu2P hu_pos.le (by positivity)
      linarith [show (2 * (P : ℝ)) * (2 * (P : ℝ)) = 4 * (P : ℝ) ^ 2 by ring]
    have hden : (P : ℝ) ^ 6 ≤ (u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2 := by
      have hu2 : (P : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 := pow_le_pow_left₀ hP_pos.le hPu_r 2
      have hv2 : (P : ℝ) ^ 2 ≤ (v : ℝ) ^ 2 := pow_le_pow_left₀ hP_pos.le hPv_r 2
      have hw2 : (P : ℝ) ^ 2 ≤ (w : ℝ) ^ 2 := pow_le_pow_left₀ hP_pos.le hPw_r 2
      have h1 : (P : ℝ) ^ 2 * (P : ℝ) ^ 2 ≤ (u : ℝ) ^ 2 * (v : ℝ) ^ 2 :=
        mul_le_mul hu2 hv2 (by positivity) (by positivity)
      have h2 : (P : ℝ) ^ 2 * (P : ℝ) ^ 2 * (P : ℝ) ^ 2 ≤
          (u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2 :=
        mul_le_mul h1 hw2 (by positivity) (by positivity)
      linarith [show (P : ℝ) ^ 2 * (P : ℝ) ^ 2 * (P : ℝ) ^ 2 = (P : ℝ) ^ 6 by ring]
    have hcore : ((u : ℝ) * (v : ℝ) + (v : ℝ) * (w : ℝ) + (w : ℝ) * (u : ℝ)) * (P : ℝ) ^ 4 ≤
        12 * ((u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2) := by
      have h1 : ((u : ℝ) * (v : ℝ) + (v : ℝ) * (w : ℝ) + (w : ℝ) * (u : ℝ)) * (P : ℝ) ^ 4 ≤
          (12 * (P : ℝ) ^ 2) * (P : ℝ) ^ 4 := mul_le_mul_of_nonneg_right hnum (by positivity)
      linarith [show (12 * (P : ℝ) ^ 2) * (P : ℝ) ^ 4 = 12 * (P : ℝ) ^ 6 by ring]
    have hfac_nn : 0 ≤ (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcore hfac_nn
    linarith [show (m : ℝ) * ((a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) *
        ((u : ℝ) * (v : ℝ) + (v : ℝ) * (w : ℝ) + (w : ℝ) * (u : ℝ))) * (P : ℝ) ^ 4 =
        (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) *
          (((u : ℝ) * (v : ℝ) + (v : ℝ) * (w : ℝ) + (w : ℝ) * (u : ℝ)) * (P : ℝ) ^ 4) by ring,
      show 12 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) *
        ((u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2) =
        (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) *
          (12 * ((u : ℝ) ^ 2 * (v : ℝ) ^ 2 * (w : ℝ) ^ 2)) by ring]
  have hE_lo : -(((a : ℝ) + (b : ℝ)) * ((h : ℝ) / (P : ℝ) ^ 2)) ≤ E := by
    dsimp only [E]
    have h1 : 0 ≤ (a : ℝ) * εw := mul_nonneg ha_pos.le hεw_lo
    have h2 : 0 ≤ (b : ℝ) * εu := mul_nonneg hb_pos.le hεu_lo
    have h3 : ((a : ℝ) + (b : ℝ)) * εv ≤ ((a : ℝ) + (b : ℝ)) * ((h : ℝ) / (P : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hεv_hi hab_pos.le
    linarith
  have hE_hi : E ≤ ((a : ℝ) + (b : ℝ)) * ((h : ℝ) / (P : ℝ) ^ 2) := by
    dsimp only [E]
    have h1 : (a : ℝ) * εw ≤ (a : ℝ) * ((h : ℝ) / (P : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hεw_hi ha_pos.le
    have h2 : (b : ℝ) * εu ≤ (b : ℝ) * ((h : ℝ) / (P : ℝ) ^ 2) :=
      mul_le_mul_of_nonneg_left hεu_hi hb_pos.le
    have h3 : 0 ≤ ((a : ℝ) + (b : ℝ)) * εv := mul_nonneg hab_pos.le hεv_lo
    linarith
  have hstep_r : 64 * (h : ℝ) * (P : ℝ) ^ 2 < 3 * (m : ℝ) * (s : ℝ) ^ 2 := by exact_mod_cast hstep
  have hs2_le : (s : ℝ) ^ 2 ≤ (a : ℝ) * (b : ℝ) := by
    rw [sq]
    exact mul_le_mul ha_ge hb_ge hs_pos.le ha_pos.le
  have herr_lt_M : ((a : ℝ) + (b : ℝ)) * ((h : ℝ) / (P : ℝ) ^ 2) < M := by
    have h1 : ((a : ℝ) + (b : ℝ)) * ((h : ℝ) / (P : ℝ) ^ 2) <
        3 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (64 * (P : ℝ) ^ 4) := by
      rw [lt_div_iff₀ (by positivity)]
      have h2a : 3 * (m : ℝ) * (s : ℝ) ^ 2 ≤ 3 * (m : ℝ) * ((a : ℝ) * (b : ℝ)) :=
        mul_le_mul_of_nonneg_left hs2_le (by positivity)
      have h2 : 64 * (h : ℝ) * (P : ℝ) ^ 2 < 3 * (m : ℝ) * ((a : ℝ) * (b : ℝ)) :=
        lt_of_lt_of_le hstep_r h2a
      have h3 : ((a : ℝ) + (b : ℝ)) * ((h : ℝ) / (P : ℝ) ^ 2) * (64 * (P : ℝ) ^ 4) =
          ((a : ℝ) + (b : ℝ)) * (64 * (h : ℝ) * (P : ℝ) ^ 2) := by
        field_simp [hP_pos.ne']
      rw [h3]
      have h4 := mul_lt_mul_of_pos_left h2 hab_pos
      linarith [show ((a : ℝ) + (b : ℝ)) * (3 * (m : ℝ) * ((a : ℝ) * (b : ℝ))) =
        3 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) by ring]
    linarith
  have hD_pos : (0 : ℝ) < (D : ℝ) := by linarith
  have hD_ge_one : (1 : ℝ) ≤ (D : ℝ) := by
    have hDz : (0 : ℤ) < D := by exact_mod_cast hD_pos
    have hDz1 : (1 : ℤ) ≤ D := by omega
    exact_mod_cast hDz1
  have hD_lt_2M : (D : ℝ) < 2 * M := by linarith
  have hab_eq : (a : ℝ) + (b : ℝ) = ((w - u : ℕ) : ℝ) := by
    have huw : u ≤ w := by omega
    have hwu : ((w - u : ℕ) : ℝ) = (w : ℝ) - (u : ℝ) := Nat.cast_sub huw
    have ha_eq : (a : ℝ) = (v : ℝ) - (u : ℝ) := by push_cast [a]; ring
    have hb_eq : (b : ℝ) = (w : ℝ) - (v : ℝ) := by push_cast [b]; ring
    linarith
  have h4ab : 4 * (a : ℝ) * (b : ℝ) ≤ ((a : ℝ) + (b : ℝ)) ^ 2 := by
    have hsq : 0 ≤ ((a : ℝ) - (b : ℝ)) ^ 2 := sq_nonneg _
    linarith [show ((a : ℝ) + (b : ℝ)) ^ 2 - 4 * (a : ℝ) * (b : ℝ) = ((a : ℝ) - (b : ℝ)) ^ 2 by ring]
  have h1_le : (1 : ℝ) ≤ 6 * (m : ℝ) * ((a : ℝ) + (b : ℝ)) ^ 3 / (P : ℝ) ^ 4 := by
    have h2M : 2 * M ≤ 24 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (P : ℝ) ^ 4 := by
      linarith [show 2 * (12 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (P : ℝ) ^ 4) =
        24 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (P : ℝ) ^ 4 by ring]
    have hnum : 24 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) ≤
        6 * (m : ℝ) * ((a : ℝ) + (b : ℝ)) ^ 3 := by
      have hm1 := mul_le_mul_of_nonneg_left h4ab (by positivity : 0 ≤ 6 * (m : ℝ) * ((a : ℝ) + (b : ℝ)))
      linarith [show 6 * (m : ℝ) * ((a : ℝ) + (b : ℝ)) * (4 * (a : ℝ) * (b : ℝ)) =
          24 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) by ring,
        show 6 * (m : ℝ) * ((a : ℝ) + (b : ℝ)) * ((a : ℝ) + (b : ℝ)) ^ 2 =
          6 * (m : ℝ) * ((a : ℝ) + (b : ℝ)) ^ 3 by ring]
    have hdiv : 24 * (m : ℝ) * (a : ℝ) * (b : ℝ) * ((a : ℝ) + (b : ℝ)) / (P : ℝ) ^ 4 ≤
        6 * (m : ℝ) * ((a : ℝ) + (b : ℝ)) ^ 3 / (P : ℝ) ^ 4 :=
      div_le_div_of_nonneg_right hnum (by positivity)
    linarith
  rw [hab_eq] at h1_le
  rw [le_div_iff₀ (by positivity)] at h1_le
  linarith

private lemma strictMono_nat_add_le {n : ℕ} (e : Fin n ↪o ℕ) :
    ∀ k i : ℕ, (hi : i + k < n) → e ⟨i, by omega⟩ + k ≤ e ⟨i + k, hi⟩ := by
  intro k
  induction k with
  | zero =>
    intro i hi
    simp
  | succ k ih =>
    intro i hi
    have hprev := ih i (by omega)
    have hlt : e ⟨i + k, by omega⟩ < e ⟨i + (k + 1), hi⟩ := by
      apply e.strictMono
      simp [Fin.lt_def]
    omega

private lemma dyadic_card_le {m h P s : ℕ} (A : Finset ℕ)
    (hm : 1 ≤ m) (hP : 1 ≤ P) (hs : 1 ≤ s)
    (hstep : 64 * h * P ^ 2 < 3 * m * s ^ 2)
    (hA : ∀ p ∈ A, P ≤ p ∧ p ≤ 2 * P ∧ ∃ q : ℕ, m ≤ q * p ^ 2 ∧ q * p ^ 2 ≤ m + h) :
    (A.card : ℝ) ≤ 2 * (s : ℝ) + 2 * (s : ℝ) * ((6 * (m : ℝ)) / (P : ℝ)) ^ ((1 : ℝ) / 3) := by
  have hP_pos : (0 : ℝ) < (P : ℝ) := by positivity
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hs_pos : (0 : ℝ) < (s : ℝ) := by positivity
  by_cases hcard0 : A.card = 0
  · rw [hcard0, Nat.cast_zero]
    positivity
  · set N := A.card
    have hN_pos : 0 < N := Nat.pos_of_ne_zero hcard0
    let e : Fin N ↪o ℕ := A.orderEmbOfFin rfl
    set Δ : ℝ := ((P : ℝ) ^ 4 / (6 * (m : ℝ))) ^ ((1 : ℝ) / 3)
    have hΔ_pos : 0 < Δ := Real.rpow_pos_of_pos (by positivity) _
    have hstep_gap : ∀ i : ℕ, (hi : i + 2 * s < N) →
        Δ ≤ (e ⟨i + 2 * s, hi⟩ : ℝ) - (e ⟨i, by omega⟩ : ℝ) := by
      intro i hi
      set u := e ⟨i, by omega⟩
      set v := e ⟨i + s, by omega⟩
      set w := e ⟨i + 2 * s, hi⟩
      have huA : u ∈ A := A.orderEmbOfFin_mem rfl ⟨i, by omega⟩
      have hvA : v ∈ A := A.orderEmbOfFin_mem rfl ⟨i + s, by omega⟩
      have hwA : w ∈ A := A.orderEmbOfFin_mem rfl ⟨i + 2 * s, hi⟩
      rcases hA u huA with ⟨hPu, _, qu, hqu1, hqu2⟩
      rcases hA v hvA with ⟨_, _, qv, hqv1, hqv2⟩
      rcases hA w hwA with ⟨_, hwP, qw, hqw1, hqw2⟩
      have huv : u + s ≤ v := strictMono_nat_add_le e s i (by omega)
      have hvw : v + s ≤ w := by
        have h1 := strictMono_nat_add_le e s (i + s) (by omega)
        have hidx : (⟨i + s + s, by omega⟩ : Fin N) = ⟨i + 2 * s, hi⟩ := by
          ext; simp; omega
        rw [hidx] at h1
        exact h1
      have hgap := second_diff_gap hm hP hs hstep hPu huv hvw hwP hqu1 hqu2 hqv1 hqv2 hqw1 hqw2
      have hdiv : (P : ℝ) ^ 4 / (6 * (m : ℝ)) ≤ ((w - u : ℕ) : ℝ) ^ 3 := by
        rw [div_le_iff₀ (by positivity)]
        linarith
      have hpow := Real.rpow_le_rpow (by positivity) hdiv (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
      have hrhs : (((w - u : ℕ) : ℝ) ^ 3) ^ ((1 : ℝ) / 3) = ((w - u : ℕ) : ℝ) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg _)]
        norm_num
      rw [hrhs] at hpow
      have hwu_eq : ((w - u : ℕ) : ℝ) = (w : ℝ) - (u : ℝ) := by
        exact_mod_cast Nat.cast_sub (by omega : u ≤ w)
      linarith
    have hind : ∀ r : ℕ, (hr : 2 * s * r < N) →
        (e ⟨0, hN_pos⟩ : ℝ) + (r : ℝ) * Δ ≤ (e ⟨2 * s * r, hr⟩ : ℝ) := by
      intro r
      induction r with
      | zero =>
        intro _
        simp
      | succ r ih =>
        intro hr
        have hmul_eq : 2 * s * (r + 1) = 2 * s * r + 2 * s := by ring
        have hprev := ih (by omega)
        have hst := hstep_gap (2 * s * r) (by omega)
        have hidx : (⟨2 * s * r + 2 * s, by omega⟩ : Fin N) = ⟨2 * s * (r + 1), hr⟩ := by
          ext; simp; ring
        rw [hidx] at hst
        push_cast
        linarith
    set t := (N - 1) / (2 * s)
    have ht_lt : 2 * s * t < N := by
      have hmul : 2 * s * t ≤ N - 1 := Nat.mul_div_le (N - 1) (2 * s)
      omega
    have htele := hind t ht_lt
    have he0_ge : (P : ℝ) ≤ (e ⟨0, hN_pos⟩ : ℝ) := by
      exact_mod_cast (hA _ (A.orderEmbOfFin_mem rfl ⟨0, hN_pos⟩)).1
    have het_le : (e ⟨2 * s * t, ht_lt⟩ : ℝ) ≤ 2 * (P : ℝ) := by
      exact_mod_cast (hA _ (A.orderEmbOfFin_mem rfl ⟨2 * s * t, ht_lt⟩)).2.1
    have htΔ_le : (t : ℝ) * Δ ≤ (P : ℝ) := by linarith
    have ht_le : (t : ℝ) ≤ ((6 * (m : ℝ)) / (P : ℝ)) ^ ((1 : ℝ) / 3) := by
      have h1 : (t : ℝ) ≤ (P : ℝ) / Δ := (le_div_iff₀ hΔ_pos).mpr htΔ_le
      have hrew : (P : ℝ) / Δ = ((6 * (m : ℝ)) / (P : ℝ)) ^ ((1 : ℝ) / 3) := by
        dsimp only [Δ]
        rw [Real.div_rpow (by positivity) (by positivity), div_div_eq_mul_div,
          Real.div_rpow (by positivity) (by positivity)]
        have hP4 : ((P : ℝ) ^ 4) ^ ((1 : ℝ) / 3) = (P : ℝ) * (P : ℝ) ^ ((1 : ℝ) / 3) := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hP_pos.le,
            show ((4 : ℕ) : ℝ) * ((1 : ℝ) / 3) = 1 + (1 : ℝ) / 3 by norm_num,
            Real.rpow_add hP_pos, Real.rpow_one]
        rw [hP4]
        field_simp [hP_pos.ne', (Real.rpow_pos_of_pos hP_pos ((1 : ℝ) / 3)).ne']
      linarith
    have hN_le : N ≤ 2 * s + 2 * s * t := by
      have hdiv : N - 1 < 2 * s * (t + 1) := by
        dsimp only [t]
        exact Nat.lt_mul_div_succ (N - 1) (by positivity)
      have hmul_eq : 2 * s * (t + 1) = 2 * s * t + 2 * s := by ring
      omega
    have hN_r : (N : ℝ) ≤ 2 * (s : ℝ) + 2 * (s : ℝ) * (t : ℝ) := by exact_mod_cast hN_le
    have hmul_t := mul_le_mul_of_nonneg_left ht_le (by positivity : (0 : ℝ) ≤ 2 * (s : ℝ))
    linarith

private lemma log_two_gt_half : (1 : ℝ) / 2 < Real.log 2 := by
  have h := Real.log_two_gt_d9
  linarith

private lemma geom_sum_r_le_five (J : ℕ) :
    ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j ≤ 5 := by
  set r : ℝ := (2 : ℝ) ^ (-(1 : ℝ) / 3)
  have hr_nn : 0 ≤ r := by positivity
  have hr_le : r ≤ (4 : ℝ) / 5 := by
    have hpow3 : r ^ (3 : ℕ) ≤ ((4 : ℝ) / 5) ^ (3 : ℕ) := by
      dsimp only [r]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
      have hrew : (-(1 : ℝ) / 3) * ((3 : ℕ) : ℝ) = -1 := by norm_num
      rw [hrew, Real.rpow_neg_one]
      norm_num
    by_contra hgt
    push Not at hgt
    have hlt3 : ((4 : ℝ) / 5) ^ (3 : ℕ) < r ^ (3 : ℕ) :=
      pow_lt_pow_left₀ hgt (by norm_num) (by norm_num)
    linarith
  have hr_lt1 : r < 1 := by linarith
  rw [geom_sum_eq hr_lt1.ne]
  have hnum_le : 1 - r ^ J ≤ 1 := by
    have : 0 ≤ r ^ J := pow_nonneg hr_nn J
    linarith
  have hrew : (r ^ J - 1) / (r - 1) = (1 - r ^ J) / (1 - r) := by
    field_simp [sub_ne_zero.mpr hr_lt1.ne, sub_ne_zero.mpr hr_lt1.ne.symm]
    ring
  rw [hrew]
  have hden_ge : (1 : ℝ) / 5 ≤ 1 - r := by linarith
  calc
    (1 - r ^ J) / (1 - r) ≤ 1 / (1 - r) :=
      div_le_div_of_nonneg_right hnum_le (by linarith)
    _ ≤ 1 / ((1 : ℝ) / 5) :=
      div_le_div_of_nonneg_left (by norm_num) (by norm_num) hden_ge
    _ = 5 := by norm_num

private lemma block_card_bound {m P0 sB j : ℕ} (B : Finset ℕ)
    (hm : 16 ≤ m) (hP0 : 1 ≤ P0) (hsB_ge : 10 * Real.sqrt (Real.log (m : ℝ)) ≤ (sB : ℝ))
    (hB : ∀ p ∈ B, P0 * 2 ^ j ≤ p ∧ p ≤ 2 * (P0 * 2 ^ j) ∧
      (p : ℝ) < 2 * (m : ℝ) ^ ((3 : ℝ) / 8) * Real.sqrt (Real.log (m : ℝ)) ∧
      ∃ q : ℕ, m ≤ q * p ^ 2 ∧ q * p ^ 2 ≤ m + ⌊(m : ℝ) ^ ((1 : ℝ) / 4)⌋₊) :
    (B.card : ℝ) ≤
      2 * ((6 * (m : ℝ)) / (P0 : ℝ)) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j +
      (2 + 2 * (sB : ℝ) + 2 * (sB : ℝ) * (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24)) := by
  set M : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4)
  set L : ℝ := Real.log (m : ℝ)
  set h : ℕ := ⌊M⌋₊
  set Pj : ℕ := P0 * 2 ^ j
  have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
  have hL1 : 1 < L := one_lt_log_of_three_le (by omega)
  have hL_pos : 0 < L := by linarith
  have hM_pos : 0 < M := Real.rpow_pos_of_pos hm_pos _
  have hh_le_M : (h : ℝ) ≤ M := Nat.floor_le hM_pos.le
  have hPj_pos : 1 ≤ Pj := Nat.mul_pos hP0 (pow_pos (by norm_num) j)
  have hPj_r_pos : (0 : ℝ) < (Pj : ℝ) := by positivity
  have hsB_pos : 1 ≤ sB := by
    have hsqrt1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL1.le
    have : (1 : ℝ) ≤ (sB : ℝ) := by linarith
    exact_mod_cast this
  by_cases hne : B.Nonempty
  · have hPj_le_Pmax : (Pj : ℝ) ≤ 2 * (m : ℝ) ^ ((3 : ℝ) / 8) * Real.sqrt L := by
      rcases hne with ⟨p0, hp0⟩
      rcases hB p0 hp0 with ⟨h1, _, h2, _⟩
      exact le_trans (by exact_mod_cast h1) h2.le
    have hB_prop : ∀ p ∈ B, Pj ≤ p ∧ p ≤ 2 * Pj ∧
        ∃ q : ℕ, m ≤ q * p ^ 2 ∧ q * p ^ 2 ≤ m + h := by
      intro p hp
      rcases hB p hp with ⟨h1, h2, _, h3⟩
      exact ⟨h1, h2, h3⟩
    by_cases hcaseA : 64 * h * Pj ^ 2 < 3 * m
    · have hdy := dyadic_card_le B (by omega) hPj_pos (le_refl 1) (by simpa using hcaseA) hB_prop
      have hrew : ((6 * (m : ℝ)) / (Pj : ℝ)) ^ ((1 : ℝ) / 3) =
          ((6 * (m : ℝ)) / (P0 : ℝ)) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j := by
        have hPj_cast : (Pj : ℝ) = (P0 : ℝ) * (2 : ℝ) ^ j := by push_cast [Pj]; ring
        rw [hPj_cast, ← div_div, div_eq_mul_inv (6 * (m : ℝ) / (P0 : ℝ)) ((2 : ℝ) ^ j),
          Real.mul_rpow (by positivity) (by positivity)]
        congr 1
        rw [← Real.rpow_natCast (2 : ℝ) j, ← Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_natCast,
          ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2)]
        congr 1
        ring
      rw [hrew] at hdy
      have hnonneg : 0 ≤ 2 * (sB : ℝ) +
          2 * (sB : ℝ) * (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24) := by positivity
      simpa using hdy.trans (by linarith)
    · have hcaseB : 3 * m ≤ 64 * h * Pj ^ 2 := by omega
      have hmul_pow : M * (m : ℝ) ^ ((3 : ℝ) / 4) = (m : ℝ) := by
        dsimp only [M]
        rw [← Real.rpow_add hm_pos]
        norm_num
      have hpow38 : ((m : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 = (m : ℝ) ^ ((3 : ℝ) / 4) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
        norm_num
      have hstepB : 64 * h * Pj ^ 2 < 3 * m * sB ^ 2 := by
        have hPmax_sq : (2 * (m : ℝ) ^ ((3 : ℝ) / 8) * Real.sqrt L) ^ 2 =
            4 * (m : ℝ) ^ ((3 : ℝ) / 4) * L := by
          have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
          calc
            (2 * (m : ℝ) ^ ((3 : ℝ) / 8) * Real.sqrt L) ^ 2
                = 4 * ((m : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 * Real.sqrt L ^ 2 := by ring
            _ = 4 * (m : ℝ) ^ ((3 : ℝ) / 4) * L := by rw [hpow38, hsqL]
        have hPj_sq : (Pj : ℝ) ^ 2 ≤ 4 * (m : ℝ) ^ ((3 : ℝ) / 4) * L := by
          rw [← hPmax_sq]
          exact pow_le_pow_left₀ hPj_r_pos.le hPj_le_Pmax 2
        have hlhs_le : 64 * (h : ℝ) * (Pj : ℝ) ^ 2 ≤ 256 * (m : ℝ) * L := by
          have h1 : (h : ℝ) * (Pj : ℝ) ^ 2 ≤ M * (4 * (m : ℝ) ^ ((3 : ℝ) / 4) * L) :=
            mul_le_mul hh_le_M hPj_sq (by positivity) hM_pos.le
          have h2 : M * (4 * (m : ℝ) ^ ((3 : ℝ) / 4) * L) = 4 * (m : ℝ) * L := by
            calc
              M * (4 * (m : ℝ) ^ ((3 : ℝ) / 4) * L)
                  = 4 * (M * (m : ℝ) ^ ((3 : ℝ) / 4)) * L := by ring
              _ = 4 * (m : ℝ) * L := by rw [hmul_pow]
          linarith
        have hsB_sq : 100 * L ≤ (sB : ℝ) ^ 2 := by
          have h1 := pow_le_pow_left₀ (by positivity) hsB_ge 2
          have h2 : (10 * Real.sqrt L) ^ 2 = 100 * L := by
            rw [mul_pow, Real.sq_sqrt hL_pos.le]; norm_num
          linarith
        have hrhs_ge : 300 * (m : ℝ) * L ≤ 3 * (m : ℝ) * (sB : ℝ) ^ 2 := by
          have h1 := mul_le_mul_of_nonneg_left hsB_sq (by positivity : (0 : ℝ) ≤ 3 * (m : ℝ))
          linarith
        have hmL_pos : 0 < (m : ℝ) * L := by positivity
        have hstepB_r : 64 * (h : ℝ) * (Pj : ℝ) ^ 2 < 3 * (m : ℝ) * (sB : ℝ) ^ 2 := by linarith
        exact_mod_cast hstepB_r
      have hdy := dyadic_card_le B (by omega) hPj_pos hsB_pos hstepB hB_prop
      have hPj_ge : (1 : ℝ) / 5 * (m : ℝ) ^ ((3 : ℝ) / 8) ≤ (Pj : ℝ) := by
        have hcaseB_r : 3 * (m : ℝ) ≤ 64 * (h : ℝ) * (Pj : ℝ) ^ 2 := by exact_mod_cast hcaseB
        have h1 : 64 * (h : ℝ) * (Pj : ℝ) ^ 2 ≤ 64 * M * (Pj : ℝ) ^ 2 := by
          have := mul_le_mul_of_nonneg_right hh_le_M (by positivity : (0 : ℝ) ≤ (Pj : ℝ) ^ 2)
          linarith
        have h2a : M * (3 * (m : ℝ) ^ ((3 : ℝ) / 4)) ≤ M * (64 * (Pj : ℝ) ^ 2) := by
          calc
            M * (3 * (m : ℝ) ^ ((3 : ℝ) / 4)) = 3 * (M * (m : ℝ) ^ ((3 : ℝ) / 4)) := by ring
            _ = 3 * (m : ℝ) := by rw [hmul_pow]
            _ ≤ 64 * M * (Pj : ℝ) ^ 2 := le_trans hcaseB_r h1
            _ = M * (64 * (Pj : ℝ) ^ 2) := by ring
        have h2 : 3 * (m : ℝ) ^ ((3 : ℝ) / 4) ≤ 64 * (Pj : ℝ) ^ 2 :=
          le_of_mul_le_mul_left h2a hM_pos
        have hsq_le : ((1 : ℝ) / 5 * (m : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 ≤ (Pj : ℝ) ^ 2 := by
          calc
            ((1 : ℝ) / 5 * (m : ℝ) ^ ((3 : ℝ) / 8)) ^ 2
                = (1 : ℝ) / 25 * ((m : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 := by ring
            _ = (1 : ℝ) / 25 * (m : ℝ) ^ ((3 : ℝ) / 4) := by rw [hpow38]
            _ ≤ 3 / 64 * (m : ℝ) ^ ((3 : ℝ) / 4) := by
              have : (0 : ℝ) ≤ (m : ℝ) ^ ((3 : ℝ) / 4) := by positivity
              linarith
            _ ≤ (Pj : ℝ) ^ 2 := by linarith
        by_contra hlt
        push Not at hlt
        have hlt2 : (Pj : ℝ) ^ 2 < ((1 : ℝ) / 5 * (m : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 :=
          pow_lt_pow_left₀ hlt hPj_r_pos.le (by norm_num)
        linarith
      have hdiv_le : 6 * (m : ℝ) / (Pj : ℝ) ≤ 30 * (m : ℝ) ^ ((5 : ℝ) / 8) := by
        rw [div_le_iff₀ hPj_r_pos]
        have hmul : (m : ℝ) ^ ((5 : ℝ) / 8) * (m : ℝ) ^ ((3 : ℝ) / 8) = (m : ℝ) := by
          rw [← Real.rpow_add hm_pos]
          norm_num
        have h1 := mul_le_mul_of_nonneg_left hPj_ge (by positivity : 0 ≤ 30 * (m : ℝ) ^ ((5 : ℝ) / 8))
        have h2 : 30 * (m : ℝ) ^ ((5 : ℝ) / 8) * ((1 : ℝ) / 5 * (m : ℝ) ^ ((3 : ℝ) / 8)) = 6 * (m : ℝ) := by
          calc
            30 * (m : ℝ) ^ ((5 : ℝ) / 8) * ((1 : ℝ) / 5 * (m : ℝ) ^ ((3 : ℝ) / 8))
                = 6 * ((m : ℝ) ^ ((5 : ℝ) / 8) * (m : ℝ) ^ ((3 : ℝ) / 8)) := by ring
            _ = 6 * (m : ℝ) := by rw [hmul]
        linarith
      have hpow_le : (6 * (m : ℝ) / (Pj : ℝ)) ^ ((1 : ℝ) / 3) ≤
          (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24) := by
        have h1 := Real.rpow_le_rpow (by positivity) hdiv_le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
        have h2 : (30 * (m : ℝ) ^ ((5 : ℝ) / 8)) ^ ((1 : ℝ) / 3) =
            (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24) := by
          rw [Real.mul_rpow (by norm_num) (by positivity),
            ← Real.rpow_mul hm_pos.le]
          norm_num
        linarith
      have hmul_s := mul_le_mul_of_nonneg_left hpow_le (by positivity : (0 : ℝ) ≤ 2 * (sB : ℝ))
      have hnonneg1 : 0 ≤ 2 * ((6 * (m : ℝ)) / (P0 : ℝ)) ^ ((1 : ℝ) / 3) *
          ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j := by positivity
      linarith
  · have hemp : B = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
    rw [hemp, Finset.card_empty, Nat.cast_zero]
    positivity

private lemma h1_proof : OMA.R_mo_299508_R1_H2_R1_H2_R1.H1 := by
  have hlog_inv6 : Tendsto (fun m : ℕ => (10 * (6 : ℝ) ^ ((1 : ℝ) / 3)) / (Real.log (m : ℝ)) ^ ((1 : ℝ) / 6))
      atTop (𝓝 0) := by
    have htop : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ ((1 : ℝ) / 6)) atTop atTop :=
      (tendsto_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 6)).comp
        (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
    exact tendsto_const_nhds.div_atTop htop
  have hlog_m24 : Tendsto
      (fun m : ℕ => (200 * (30 : ℝ) ^ ((1 : ℝ) / 3)) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ ((1 : ℝ) / 24)))
      atTop (𝓝 0) := by
    have hbase : Tendsto (fun m : ℕ => Real.log (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 48)) atTop (𝓝 0) :=
      (isLittleO_log_rpow_atTop (by norm_num : (0 : ℝ) < (1 : ℝ) / 48)).tendsto_div_nhds_zero.comp
        tendsto_natCast_atTop_atTop
    have hsq : Tendsto (fun m : ℕ => (Real.log (m : ℝ) / (m : ℝ) ^ ((1 : ℝ) / 48)) ^ 2) atTop (𝓝 0) := by
      simpa using hbase.pow 2
    have hcongr : Tendsto (fun m : ℕ => (Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ ((1 : ℝ) / 24)) atTop (𝓝 0) := by
      refine hsq.congr' ?_
      filter_upwards [eventually_ge_atTop (1 : ℕ)] with m hm
      rw [div_pow]
      congr 1
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg m)]
      norm_num
    simpa using hcongr.const_mul (200 * (30 : ℝ) ^ ((1 : ℝ) / 3))
  have hsum_lim : Tendsto
      (fun m : ℕ =>
        (10 * (6 : ℝ) ^ ((1 : ℝ) / 3)) / (Real.log (m : ℝ)) ^ ((1 : ℝ) / 6) +
        (200 * (30 : ℝ) ^ ((1 : ℝ) / 3)) * ((Real.log (m : ℝ)) ^ 2 / (m : ℝ) ^ ((1 : ℝ) / 24)))
      atTop (𝓝 0) := by
    simpa using hlog_inv6.add hlog_m24
  refine squeeze_zero' ?_ ?_ hsum_lim
  · filter_upwards [eventually_ge_atTop (16 : ℕ)] with m hm
    positivity
  · filter_upwards [eventually_ge_atTop (16 : ℕ)] with m hm
    classical
    set M : ℝ := (m : ℝ) ^ ((1 : ℝ) / 4)
    set L : ℝ := Real.log (m : ℝ)
    set h : ℕ := ⌊M⌋₊
    set S := {n : ℕ | m ≤ n ∧ n ≤ m + h ∧
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ n ∧
        2 * M * Real.sqrt L < (p : ℝ) ∧ M / L < ((n / p ^ 2 : ℕ) : ℝ)}
    have hm1 : (1 : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : 1 ≤ m)
    have hm_pos : (0 : ℝ) < (m : ℝ) := by positivity
    have hL1 : 1 < L := one_lt_log_of_three_le (by omega)
    have hL_pos : 0 < L := by linarith
    have hsqrtL_ge1 : 1 ≤ Real.sqrt L := Real.one_le_sqrt.mpr hL1.le
    have hsqrtL_pos : 0 < Real.sqrt L := by linarith
    have hM_ge2 : 2 ≤ M := by
      dsimp only [M]
      have h16 : ((16 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
      have hpow := Real.rpow_le_rpow (by norm_num) h16 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 4)
      have h16_4 : ((16 : ℕ) : ℝ) ^ ((1 : ℝ) / 4) = 2 := by
        rw [show ((16 : ℕ) : ℝ) = (2 : ℝ) ^ (4 : ℕ) by norm_num,
          ← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]
        norm_num
      linarith
    have hM_pos : 0 < M := by linarith
    have hh_le_M : (h : ℝ) ≤ M := Nat.floor_le hM_pos.le
    have hM_le_m : M ≤ (m : ℝ) := by
      dsimp only [M]
      calc
        (m : ℝ) ^ ((1 : ℝ) / 4) ≤ (m : ℝ) ^ (1 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
        _ = (m : ℝ) := Real.rpow_one _
    set P0 : ℕ := ⌊2 * M * Real.sqrt L⌋₊
    have hP0_ge_MsqrtL : M * Real.sqrt L ≤ (P0 : ℝ) := by
      have hlt := Nat.lt_floor_add_one (2 * M * Real.sqrt L)
      have hMsqrt : 1 ≤ M * Real.sqrt L := by
        have := mul_le_mul hM_ge2 hsqrtL_ge1 (by norm_num) (by linarith)
        linarith
      linarith
    have hP0_ge2 : 2 ≤ P0 := by
      have h1 : (2 : ℝ) ≤ M * Real.sqrt L := by
        have := mul_le_mul hM_ge2 hsqrtL_ge1 (by norm_num) (by linarith)
        linarith
      have : (2 : ℝ) ≤ (P0 : ℝ) := le_trans h1 hP0_ge_MsqrtL
      exact_mod_cast this
    have hP0_pos : 1 ≤ P0 := by omega
    set Pmax_r : ℝ := 2 * (m : ℝ) ^ ((3 : ℝ) / 8) * Real.sqrt L
    set A : Finset ℕ :=
      (Finset.Icc P0 (2 * m)).filter fun p =>
        (p : ℝ) < Pmax_r ∧ ∃ q : ℕ, m ≤ q * p ^ 2 ∧ q * p ^ 2 ≤ m + h
    have hS_le_A : S.ncard ≤ A.card := by
      let f : ℕ → ℕ := fun n => if hn : n ∈ S then Classical.choose hn.2.2 else 0
      have hmaps : Set.MapsTo f S (A : Set ℕ) := by
        intro n hn
        have hf : f n = Classical.choose hn.2.2 := dif_pos hn
        set p := Classical.choose hn.2.2
        have hspec := Classical.choose_spec hn.2.2
        rw [hf]
        show p ∈ A
        rw [Finset.mem_filter, Finset.mem_Icc]
        have hp_ge_P0 : P0 ≤ p := by
          have h1 : (P0 : ℝ) ≤ 2 * M * Real.sqrt L := Nat.floor_le (by positivity)
          have h2 : (P0 : ℝ) < (p : ℝ) := lt_of_le_of_lt h1 hspec.2.2.1
          exact_mod_cast h2.le
        have hq_eq : (n / p ^ 2) * p ^ 2 = n := by
          rw [mul_comm]
          exact Nat.mul_div_cancel' hspec.2.1
        have hp_lt_Pmax : (p : ℝ) < Pmax_r := by
          have hn_le_2m : (n : ℝ) ≤ 2 * (m : ℝ) := by
            have hn_r : (n : ℝ) ≤ (m : ℝ) + (h : ℝ) := by exact_mod_cast hn.2.1
            linarith
          have hmul_eq : ((n / p ^ 2 : ℕ) : ℝ) * (p : ℝ) ^ 2 = (n : ℝ) := by exact_mod_cast hq_eq
          have hp2_lt : (p : ℝ) ^ 2 < Pmax_r ^ 2 := by
            have h1 : (M / L) * (p : ℝ) ^ 2 ≤ (n : ℝ) := by
              have hq_le : M / L ≤ ((n / p ^ 2 : ℕ) : ℝ) := hspec.2.2.2.le
              have := mul_le_mul_of_nonneg_right hq_le (sq_nonneg (p : ℝ))
              linarith
            have h2 : (p : ℝ) ^ 2 ≤ 2 * (m : ℝ) * L / M := by
              rw [le_div_iff₀ hM_pos]
              have h1' : M * (p : ℝ) ^ 2 ≤ (n : ℝ) * L := by
                have := mul_le_mul_of_nonneg_right h1 hL_pos.le
                have hrew : M / L * (p : ℝ) ^ 2 * L = M * (p : ℝ) ^ 2 := by
                  field_simp [hL_pos.ne']
                linarith
              have h2' : (n : ℝ) * L ≤ 2 * (m : ℝ) * L :=
                mul_le_mul_of_nonneg_right hn_le_2m hL_pos.le
              linarith
            have hPmax_sq : Pmax_r ^ 2 = 4 * (m : ℝ) ^ ((3 : ℝ) / 4) * L := by
              dsimp only [Pmax_r]
              have hsqL : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
              have hpow : ((m : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 = (m : ℝ) ^ ((3 : ℝ) / 4) := by
                rw [← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le]
                norm_num
              calc
                (2 * (m : ℝ) ^ ((3 : ℝ) / 8) * Real.sqrt L) ^ 2
                    = 4 * ((m : ℝ) ^ ((3 : ℝ) / 8)) ^ 2 * Real.sqrt L ^ 2 := by ring
                _ = 4 * (m : ℝ) ^ ((3 : ℝ) / 4) * L := by rw [hpow, hsqL]
            have hrhs_eq : 2 * (m : ℝ) * L / M = 2 * (m : ℝ) ^ ((3 : ℝ) / 4) * L := by
              dsimp only [M]
              rw [div_eq_iff hM_pos.ne']
              have hmul_pow : (m : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4) = (m : ℝ) := by
                rw [← Real.rpow_add hm_pos]
                norm_num
              calc
                2 * (m : ℝ) * L = 2 * ((m : ℝ) ^ ((3 : ℝ) / 4) * (m : ℝ) ^ ((1 : ℝ) / 4)) * L := by
                  rw [hmul_pow]
                _ = 2 * (m : ℝ) ^ ((3 : ℝ) / 4) * L * (m : ℝ) ^ ((1 : ℝ) / 4) := by ring
            have hpos34 : 0 < (m : ℝ) ^ ((3 : ℝ) / 4) * L := by positivity
            linarith
          by_contra hge
          push Not at hge
          have hge2 : Pmax_r ^ 2 ≤ (p : ℝ) ^ 2 := pow_le_pow_left₀ (by positivity) hge 2
          linarith
        have hp_le_2m : p ≤ 2 * m := by
          have hL_le_m : L ≤ (m : ℝ) := by
            have := Real.log_le_sub_one_of_pos hm_pos
            linarith
          have hsqrtL_le : Real.sqrt L ≤ (m : ℝ) ^ ((1 : ℝ) / 2) := by
            rw [Real.sqrt_eq_rpow]
            exact Real.rpow_le_rpow hL_pos.le hL_le_m (by norm_num)
          have hPmax_le : Pmax_r ≤ 2 * (m : ℝ) := by
            dsimp only [Pmax_r]
            have h1 : (m : ℝ) ^ ((3 : ℝ) / 8) * Real.sqrt L ≤
                (m : ℝ) ^ ((3 : ℝ) / 8) * (m : ℝ) ^ ((1 : ℝ) / 2) :=
              mul_le_mul_of_nonneg_left hsqrtL_le (by positivity)
            have h2 : (m : ℝ) ^ ((3 : ℝ) / 8) * (m : ℝ) ^ ((1 : ℝ) / 2) =
                (m : ℝ) ^ ((7 : ℝ) / 8) := by
              rw [← Real.rpow_add hm_pos]
              norm_num
            have h3 : (m : ℝ) ^ ((7 : ℝ) / 8) ≤ (m : ℝ) := by
              calc
                (m : ℝ) ^ ((7 : ℝ) / 8) ≤ (m : ℝ) ^ (1 : ℝ) :=
                  Real.rpow_le_rpow_of_exponent_le hm1 (by norm_num)
                _ = (m : ℝ) := Real.rpow_one _
            linarith
          have hp_r : (p : ℝ) ≤ 2 * (m : ℝ) := le_trans hp_lt_Pmax.le hPmax_le
          exact_mod_cast hp_r
        refine ⟨⟨hp_ge_P0, hp_le_2m⟩, hp_lt_Pmax, n / p ^ 2, ?_, ?_⟩
        · rw [hq_eq]; exact hn.1
        · rw [hq_eq]; exact hn.2.1
      have hinj : Set.InjOn f S := by
        intro n₁ hn₁ n₂ hn₂ heq
        have hf₁ : f n₁ = Classical.choose hn₁.2.2 := dif_pos hn₁
        have hf₂ : f n₂ = Classical.choose hn₂.2.2 := dif_pos hn₂
        set p := Classical.choose hn₁.2.2
        have hp₁ := Classical.choose_spec hn₁.2.2
        have hp₂ := Classical.choose_spec hn₂.2.2
        have hp_eq : Classical.choose hn₂.2.2 = p := by rw [← hf₂, ← heq, hf₁]
        have hdvd₁ : p ^ 2 ∣ n₁ := hp₁.2.1
        have hdvd₂ : p ^ 2 ∣ n₂ := hp_eq ▸ hp₂.2.1
        have hgt : h < p ^ 2 := by
          have hM_le_2M : M ≤ 2 * M * Real.sqrt L := by
            have := mul_le_mul_of_nonneg_left hsqrtL_ge1 (by linarith : 0 ≤ 2 * M)
            linarith
          have hp_gt_M : M < (p : ℝ) := lt_of_le_of_lt hM_le_2M hp₁.2.2.1
          have hh_lt_p : (h : ℝ) < (p : ℝ) := lt_of_le_of_lt hh_le_M hp_gt_M
          have hh_lt_p_nat : h < p := by exact_mod_cast hh_lt_p
          have hp_le_sq : p ≤ p ^ 2 := by
            rw [sq]
            exact Nat.le_mul_self p
          omega
        rcases le_total n₁ n₂ with hle | hle
        · have hsub_dvd : p ^ 2 ∣ n₂ - n₁ := Nat.dvd_sub hdvd₂ hdvd₁
          have hsub_lt : n₂ - n₁ < p ^ 2 := by
            have h1 := hn₁.1; have h2 := hn₂.2.1; omega
          have hzero : n₂ - n₁ = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd hsub_lt
          omega
        · have hsub_dvd : p ^ 2 ∣ n₁ - n₂ := Nat.dvd_sub hdvd₁ hdvd₂
          have hsub_lt : n₁ - n₂ < p ^ 2 := by
            have h1 := hn₂.1; have h2 := hn₁.2.1; omega
          have hzero : n₁ - n₂ = 0 := Nat.eq_zero_of_dvd_of_lt hsub_dvd hsub_lt
          omega
      have hle := Set.ncard_le_ncard_of_injOn f hmaps hinj (Finset.finite_toSet A)
      rwa [Set.ncard_coe_finset] at hle
    set J : ℕ := Nat.log 2 m + 1
    let blk : ℕ → Finset ℕ := fun j =>
      A.filter fun p => P0 * 2 ^ j ≤ p ∧ p ≤ 2 * (P0 * 2 ^ j)
    have hA_sub : A ⊆ (Finset.range J).biUnion blk := by
      intro p hp
      rw [Finset.mem_biUnion]
      have hp_Icc := (Finset.mem_filter.mp hp).1
      have hp_lo : P0 ≤ p := (Finset.mem_Icc.mp hp_Icc).1
      have hp_hi : p ≤ 2 * m := (Finset.mem_Icc.mp hp_Icc).2
      set j := Nat.log 2 (p / P0)
      have hq_pos : 1 ≤ p / P0 := (Nat.le_div_iff_mul_le hP0_pos).mpr (by simpa using hp_lo)
      have hj_lo : 2 ^ j ≤ p / P0 := Nat.pow_log_le_self 2 (by omega)
      have hj_hi : p / P0 < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by norm_num) (p / P0)
      have hpowJ : m < 2 ^ J := Nat.lt_pow_succ_log_self (by norm_num) m
      have hq_lt : p / P0 < 2 ^ J := by
        have h1 : p / P0 ≤ (2 * m) / P0 := Nat.div_le_div_right hp_hi
        have h2 : (2 * m) / P0 ≤ m := by
          rw [Nat.div_le_iff_le_mul_add_pred hP0_pos]
          have : 2 * m ≤ P0 * m := Nat.mul_le_mul_right m hP0_ge2
          omega
        omega
      have hj_lt : j < J := by
        by_contra hge
        have hJ_le : J ≤ j := by omega
        have hpow_le : 2 ^ J ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hJ_le
        omega
      refine ⟨j, Finset.mem_range.mpr hj_lt, ?_⟩
      rw [Finset.mem_filter]
      refine ⟨hp, ?_, ?_⟩
      · rw [mul_comm]
        exact (Nat.le_div_iff_mul_le hP0_pos).mp hj_lo
      · have hlt_mul : p < P0 * 2 ^ (j + 1) := by
          have := (Nat.div_lt_iff_lt_mul hP0_pos).mp hj_hi
          linarith
        have hpow_succ : P0 * 2 ^ (j + 1) = 2 * (P0 * 2 ^ j) := by ring
        omega
    have hA_card_le : A.card ≤ ∑ j ∈ Finset.range J, (blk j).card :=
      (Finset.card_le_card hA_sub).trans Finset.card_biUnion_le
    set sB : ℕ := ⌈10 * Real.sqrt L⌉₊
    have hsB_ge : 10 * Real.sqrt L ≤ (sB : ℝ) := Nat.le_ceil _
    have hsB_le : (sB : ℝ) ≤ 11 * L := by
      have h1 : (sB : ℝ) < 10 * Real.sqrt L + 1 := Nat.ceil_lt_add_one (by positivity)
      have hsqrtL_le_L : Real.sqrt L ≤ L := by
        have hsq : Real.sqrt L ^ 2 = L := Real.sq_sqrt hL_pos.le
        have hmul := mul_le_mul_of_nonneg_left hsqrtL_ge1 hsqrtL_pos.le
        linarith [show Real.sqrt L * Real.sqrt L = Real.sqrt L ^ 2 by ring]
      linarith
    have hblk_bound : ∀ j ∈ Finset.range J,
        ((blk j).card : ℝ) ≤
          2 * ((6 * (m : ℝ)) / (P0 : ℝ)) ^ ((1 : ℝ) / 3) * ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j +
          (2 + 2 * (sB : ℝ) + 2 * (sB : ℝ) * (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24)) := by
      intro j _
      refine block_card_bound (blk j) hm hP0_pos hsB_ge ?_
      intro p hp
      have hp1 := Finset.mem_filter.mp hp
      have hp2 := Finset.mem_filter.mp hp1.1
      exact ⟨hp1.2.1, hp1.2.2, hp2.2.1, hp2.2.2⟩
    have hsum_blk : (A.card : ℝ) ≤
        2 * ((6 * (m : ℝ)) / (P0 : ℝ)) ^ ((1 : ℝ) / 3) *
          (∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j) +
        (J : ℝ) * (2 + 2 * (sB : ℝ) + 2 * (sB : ℝ) * (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24)) := by
      have h1 : (A.card : ℝ) ≤ ∑ j ∈ Finset.range J, ((blk j).card : ℝ) := by exact_mod_cast hA_card_le
      have h2 := Finset.sum_le_sum hblk_bound
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, nsmul_eq_mul] at h2
      linarith
    have hgeom_le : ∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j ≤ 5 := geom_sum_r_le_five J
    have hterm1 : 2 * ((6 * (m : ℝ)) / (P0 : ℝ)) ^ ((1 : ℝ) / 3) *
        (∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j) / M ≤
        (10 * (6 : ℝ) ^ ((1 : ℝ) / 3)) / L ^ ((1 : ℝ) / 6) := by
      have hP0_bound : (6 * (m : ℝ)) / (P0 : ℝ) ≤ (6 * (m : ℝ)) / (M * Real.sqrt L) :=
        div_le_div_of_nonneg_left (by positivity) (by positivity) hP0_ge_MsqrtL
      have hpow_bound := Real.rpow_le_rpow (by positivity) hP0_bound (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
      have hrew : ((6 * (m : ℝ)) / (M * Real.sqrt L)) ^ ((1 : ℝ) / 3) =
          (6 : ℝ) ^ ((1 : ℝ) / 3) * M / L ^ ((1 : ℝ) / 6) := by
        have hm_eq : (m : ℝ) / M = M ^ (3 : ℕ) := by
          dsimp only [M]
          rw [div_eq_iff hM_pos.ne', ← Real.rpow_natCast, ← Real.rpow_mul hm_pos.le,
            ← Real.rpow_add hm_pos]
          norm_num
        have h1 : (6 * (m : ℝ)) / (M * Real.sqrt L) = 6 * M ^ (3 : ℕ) / Real.sqrt L := by
          rw [← hm_eq]; ring
        rw [h1, Real.div_rpow (by positivity) (by positivity),
          Real.mul_rpow (by norm_num) (by positivity)]
        have hM3 : (M ^ (3 : ℕ)) ^ ((1 : ℝ) / 3) = M := by
          rw [← Real.rpow_natCast, ← Real.rpow_mul hM_pos.le]
          norm_num
        have hL6 : (Real.sqrt L) ^ ((1 : ℝ) / 3) = L ^ ((1 : ℝ) / 6) := by
          rw [Real.sqrt_eq_rpow, ← Real.rpow_mul hL_pos.le]
          norm_num
        rw [hM3, hL6]
      rw [hrew] at hpow_bound
      have hprod : 2 * ((6 * (m : ℝ)) / (P0 : ℝ)) ^ ((1 : ℝ) / 3) *
          (∑ j ∈ Finset.range J, ((2 : ℝ) ^ (-(1 : ℝ) / 3)) ^ j) ≤
          10 * ((6 : ℝ) ^ ((1 : ℝ) / 3) * M / L ^ ((1 : ℝ) / 6)) := by
        have h1 := mul_le_mul_of_nonneg_left hgeom_le
          (by positivity : (0 : ℝ) ≤ 2 * ((6 * (m : ℝ)) / (P0 : ℝ)) ^ ((1 : ℝ) / 3))
        linarith
      have hdiv := div_le_div_of_nonneg_right hprod hM_pos.le
      have hcancel : 10 * ((6 : ℝ) ^ ((1 : ℝ) / 3) * M / L ^ ((1 : ℝ) / 6)) / M =
          (10 * (6 : ℝ) ^ ((1 : ℝ) / 3)) / L ^ ((1 : ℝ) / 6) := by
        field_simp [hM_pos.ne', (Real.rpow_pos_of_pos hL_pos ((1 : ℝ) / 6)).ne']
      linarith
    have hJ_le : (J : ℝ) ≤ 3 * L := by
      have hpow_le : (2 : ℝ) ^ (Nat.log 2 m) ≤ (m : ℝ) := by
        exact_mod_cast Nat.pow_log_le_self 2 (by omega : m ≠ 0)
      have hlog_le := Real.log_le_log (by positivity) hpow_le
      rw [Real.log_pow] at hlog_le
      have hlog2 := log_two_gt_half
      have hnat_mul : (Nat.log 2 m : ℝ) * ((1 : ℝ) / 2) ≤ (Nat.log 2 m : ℝ) * Real.log 2 :=
        mul_le_mul_of_nonneg_left hlog2.le (Nat.cast_nonneg _)
      have hnat : (Nat.log 2 m : ℝ) ≤ 2 * L := by linarith
      have hJ_cast : (J : ℝ) = (Nat.log 2 m : ℝ) + 1 := by push_cast [J]; ring
      linarith
    have hterm2 : (J : ℝ) * (2 + 2 * (sB : ℝ) +
        2 * (sB : ℝ) * (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24)) / M ≤
        (200 * (30 : ℝ) ^ ((1 : ℝ) / 3)) * (L ^ 2 / (m : ℝ) ^ ((1 : ℝ) / 24)) := by
      have h30_ge1 : (1 : ℝ) ≤ (30 : ℝ) ^ ((1 : ℝ) / 3) :=
        Real.one_le_rpow (by norm_num) (by norm_num)
      have hm524_ge1 : (1 : ℝ) ≤ (m : ℝ) ^ ((5 : ℝ) / 24) :=
        Real.one_le_rpow hm1 (by norm_num)
      have h30m_ge1 : (1 : ℝ) ≤ (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24) := by
        have := mul_le_mul h30_ge1 hm524_ge1 (by norm_num) (by positivity)
        linarith
      have h30mL_ge1 : (1 : ℝ) ≤ (30 : ℝ) ^ ((1 : ℝ) / 3) * L * (m : ℝ) ^ ((5 : ℝ) / 24) := by
        have h1 := mul_le_mul h30m_ge1 hL1.le (by norm_num) (by positivity)
        linarith [show (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24) * L =
          (30 : ℝ) ^ ((1 : ℝ) / 3) * L * (m : ℝ) ^ ((5 : ℝ) / 24) by ring]
      have hinner : 2 + 2 * (sB : ℝ) +
          2 * (sB : ℝ) * (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24) ≤
          66 * (30 : ℝ) ^ ((1 : ℝ) / 3) * L * (m : ℝ) ^ ((5 : ℝ) / 24) := by
        have h1 : 2 ≤ 22 * (30 : ℝ) ^ ((1 : ℝ) / 3) * L * (m : ℝ) ^ ((5 : ℝ) / 24) := by linarith
        have h2a : 2 * (sB : ℝ) ≤ 22 * L := by linarith
        have h2b := mul_le_mul_of_nonneg_left h30m_ge1 (by positivity : (0 : ℝ) ≤ 22 * L)
        have h2 : 2 * (sB : ℝ) ≤ 22 * (30 : ℝ) ^ ((1 : ℝ) / 3) * L * (m : ℝ) ^ ((5 : ℝ) / 24) := by
          linarith [show 22 * L * ((30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24)) =
            22 * (30 : ℝ) ^ ((1 : ℝ) / 3) * L * (m : ℝ) ^ ((5 : ℝ) / 24) by ring]
        have h3a := mul_le_mul_of_nonneg_right h2a
          (by positivity : (0 : ℝ) ≤ (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24))
        have h3 : 2 * (sB : ℝ) * (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24) ≤
            22 * (30 : ℝ) ^ ((1 : ℝ) / 3) * L * (m : ℝ) ^ ((5 : ℝ) / 24) := by
          linarith [show 2 * (sB : ℝ) * ((30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24)) =
              2 * (sB : ℝ) * (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24) by ring,
            show 22 * L * ((30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24)) =
              22 * (30 : ℝ) ^ ((1 : ℝ) / 3) * L * (m : ℝ) ^ ((5 : ℝ) / 24) by ring]
        linarith
      have hprod : (J : ℝ) * (2 + 2 * (sB : ℝ) +
          2 * (sB : ℝ) * (30 : ℝ) ^ ((1 : ℝ) / 3) * (m : ℝ) ^ ((5 : ℝ) / 24)) ≤
          200 * (30 : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2 * (m : ℝ) ^ ((5 : ℝ) / 24) := by
        have h1 := mul_le_mul hJ_le hinner (by positivity) (by positivity)
        have h2 : 3 * L * (66 * (30 : ℝ) ^ ((1 : ℝ) / 3) * L * (m : ℝ) ^ ((5 : ℝ) / 24)) =
            198 * (30 : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2 * (m : ℝ) ^ ((5 : ℝ) / 24) := by ring
        have hpos : 0 ≤ (30 : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2 * (m : ℝ) ^ ((5 : ℝ) / 24) := by positivity
        linarith
      have hdiv := div_le_div_of_nonneg_right hprod hM_pos.le
      have hrew : (200 * (30 : ℝ) ^ ((1 : ℝ) / 3) * L ^ 2 * (m : ℝ) ^ ((5 : ℝ) / 24)) / M =
          (200 * (30 : ℝ) ^ ((1 : ℝ) / 3)) * (L ^ 2 / (m : ℝ) ^ ((1 : ℝ) / 24)) := by
        dsimp only [M]
        have hm24_pos : 0 < (m : ℝ) ^ ((1 : ℝ) / 24) := by positivity
        rw [div_eq_iff hM_pos.ne']
        have hmul_pow : (m : ℝ) ^ ((5 : ℝ) / 24) * (m : ℝ) ^ ((1 : ℝ) / 24) = (m : ℝ) ^ ((1 : ℝ) / 4) := by
          rw [← Real.rpow_add hm_pos]
          norm_num
        field_simp [hm24_pos.ne']
        exact hmul_pow
      linarith
    have hS_r : (S.ncard : ℝ) ≤ (A.card : ℝ) := by exact_mod_cast hS_le_A
    have htot := div_le_div_of_nonneg_right (hS_r.trans hsum_blk) hM_pos.le
    rw [add_div] at htot
    linarith

end OMA.P_mo_299508_R1_H2_R1_H2_R1_H1

theorem OMA.solution : OMA.R_mo_299508_R1_H2_R1_H2_R1.H1 :=
  OMA.P_mo_299508_R1_H2_R1_H2_R1_H1.h1_proof
