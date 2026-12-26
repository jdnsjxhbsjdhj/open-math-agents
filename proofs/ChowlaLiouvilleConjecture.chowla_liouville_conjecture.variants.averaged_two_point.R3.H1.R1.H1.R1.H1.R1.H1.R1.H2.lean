import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Elementary growth of exp(sqrt(log X)): AM-GM gives sqrt L <= L/2 + 1/2, and
sqrt L - sqrt (L - c) <= 1/2 once sqrt (L - c) >= c. -/

open Filter

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2

open Filter

theorem exp_half_le : Real.exp (1 / 2) ≤ 1.65 := by
  have h1 : Real.exp (1 / 2) * Real.exp (1 / 2) = Real.exp 1 := by
    rw [← Real.exp_add]; norm_num
  have h2 := Real.exp_one_lt_d9
  have h3 := Real.exp_pos (1 / 2)
  nlinarith

theorem sqrt_le_half (L : ℝ) (hL : 0 ≤ L) : Real.sqrt L ≤ L / 2 + 1 / 2 := by
  have hs := Real.sq_sqrt hL
  have h0 := Real.sqrt_nonneg L
  nlinarith [sq_nonneg (Real.sqrt L - 1)]

theorem part_a (J : ℕ) (X : ℝ) (hX : (8 + 2 ^ J) ^ 2 ≤ X) :
    Real.exp (Real.sqrt (Real.log X)) + 2 ^ J ≤ X / 4 := by
  have hJ : (0 : ℝ) < 2 ^ J := by positivity
  have hXpos : 0 < X := lt_of_lt_of_le (by positivity) hX
  have hX1 : 1 ≤ X := le_trans (by nlinarith) hX
  have hL : 0 ≤ Real.log X := Real.log_nonneg hX1
  set s := Real.exp (Real.log X / 2) with hs
  have hs2 : s * s = X := by
    rw [hs, ← Real.exp_add, show Real.log X / 2 + Real.log X / 2 = Real.log X by ring,
      Real.exp_log hXpos]
  have hspos : 0 < s := Real.exp_pos _
  have hsge : 8 + 2 ^ J ≤ s := by nlinarith
  have hle : Real.exp (Real.sqrt (Real.log X)) ≤ 1.65 * s := by
    calc Real.exp (Real.sqrt (Real.log X)) ≤ Real.exp (Real.log X / 2 + 1 / 2) :=
          Real.exp_le_exp.mpr (sqrt_le_half _ hL)
      _ = s * Real.exp (1 / 2) := by rw [Real.exp_add]
      _ ≤ s * 1.65 := mul_le_mul_of_nonneg_left exp_half_le hspos.le
      _ = 1.65 * s := by ring
  nlinarith

theorem part_b (J : ℕ) (X : ℝ)
    (hX : Real.exp ((J * Real.log 2) ^ 2 + J * Real.log 2 + 4) ≤ X) :
    ∀ Z : ℝ, X / 2 ^ J ≤ Z →
      (Real.exp (Real.sqrt (Real.log X)) + 1) / 2 ≤ Real.exp (Real.sqrt (Real.log Z)) := by
  intro Z hZ
  set c : ℝ := J * Real.log 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have hXpos : 0 < X := lt_of_lt_of_le (Real.exp_pos _) hX
  have hLX : c ^ 2 + c + 4 ≤ Real.log X := by
    rw [← Real.log_exp (c ^ 2 + c + 4)]
    exact Real.log_le_log (Real.exp_pos _) hX
  have hJ : (0 : ℝ) < 2 ^ J := by positivity
  have hZpos : 0 < Z := lt_of_lt_of_le (div_pos hXpos hJ) hZ
  have hlogZ : Real.log X - c ≤ Real.log Z := by
    have := Real.log_le_log (div_pos hXpos hJ) hZ
    rw [Real.log_div hXpos.ne' hJ.ne', Real.log_pow] at this
    rw [hc]
    linarith
  set L := Real.log X with hLdef
  set b := Real.sqrt (L - c) with hb
  have hLc : 0 ≤ L - c := by nlinarith
  have hb2 : b ^ 2 = L - c := Real.sq_sqrt hLc
  have hb0 : 0 ≤ b := Real.sqrt_nonneg _
  have hbc : c ≤ b := by nlinarith
  have hb2' : 2 ≤ b := by nlinarith
  have ha : Real.sqrt L ≤ b + 1 / 2 := by
    rw [Real.sqrt_le_left]
    · nlinarith
    · linarith
  have hbZ : b ≤ Real.sqrt (Real.log Z) := Real.sqrt_le_sqrt hlogZ
  have heb : Real.exp b ≤ Real.exp (Real.sqrt (Real.log Z)) := Real.exp_le_exp.mpr hbZ
  have hea : Real.exp (Real.sqrt L) ≤ 1.65 * Real.exp b := by
    calc Real.exp (Real.sqrt L) ≤ Real.exp (b + 1 / 2) := Real.exp_le_exp.mpr ha
      _ = Real.exp b * Real.exp (1 / 2) := Real.exp_add _ _
      _ ≤ Real.exp b * 1.65 := mul_le_mul_of_nonneg_left exp_half_le (Real.exp_pos _).le
      _ = 1.65 * Real.exp b := by ring
  have hb3 : 3 ≤ Real.exp b := by
    have := Real.add_one_le_exp b
    linarith
  linarith

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro J
  filter_upwards [eventually_ge_atTop ((8 + 2 ^ J : ℝ) ^ 2),
    eventually_ge_atTop (Real.exp ((J * Real.log 2) ^ 2 + J * Real.log 2 + 4))] with X h1 h2
  exact ⟨OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2.part_a J X h1,
    OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H2.part_b J X h2⟩
