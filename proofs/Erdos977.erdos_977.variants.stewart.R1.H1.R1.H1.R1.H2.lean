import OMAReductions.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1.H2 := by
  intro p hp hp16 hv
  haveI : Fact p.Prime := ⟨hp⟩
  set d : ℕ := orderOf (2 : ZMod p)
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h
    have hle := Nat.le_of_dvd (by norm_num) h
    omega
  have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) (orderOf_dvd_of_pow_eq_one hfermat)
  have h2d_ge : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hpow : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
  have hcast : (((2 ^ d - 1 : ℕ) : ZMod p)) = 0 := by
    rw [Nat.cast_sub (by omega : 1 ≤ 2 ^ d)]
    simp [hpow]
  have hp_dvd : p ∣ 2 ^ d - 1 := (ZMod.natCast_eq_zero_iff (2 ^ d - 1) p).mp hcast
  have hp_le : p ≤ 2 ^ d - 1 := Nat.le_of_dvd (by omega) hp_dvd
  have hd5_nat : 5 ≤ d := by
    by_contra hlt
    have hle4 : 2 ^ d ≤ 2 ^ 4 := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hp.pos
  have hexp2 : Real.exp 2 < (p : ℝ) := by
    rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    have hp17 : (17 : ℝ) ≤ (p : ℝ) := by exact_mod_cast (by omega : 17 ≤ p)
    nlinarith
  have hlogp_gt2 : (2 : ℝ) < Real.log (p : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_lt_log (Real.exp_pos 2) hexp2
  have hloglogp : Real.log 2 < Real.log (Real.log (p : ℝ)) :=
    Real.log_lt_log (by norm_num) hlogp_gt2
  have hlog2 := Real.log_two_gt_d9
  have hdenom_gt1 : (1 : ℝ) < 51.9 * Real.log (Real.log (p : ℝ)) := by linarith
  have hfrac_le : Real.log (p : ℝ) / (51.9 * Real.log (Real.log (p : ℝ))) ≤ Real.log (p : ℝ) :=
    div_le_self (by linarith) hdenom_gt1.le
  have hneg_le : -Real.log (p : ℝ) ≤ -Real.log (p : ℝ) / (51.9 * Real.log (Real.log (p : ℝ))) := by
    rw [neg_div]
    linarith
  have hexp_ge : (p : ℝ)⁻¹ ≤ Real.exp (-Real.log (p : ℝ) / (51.9 * Real.log (Real.log (p : ℝ)))) := by
    calc (p : ℝ)⁻¹ = Real.exp (-Real.log (p : ℝ)) := by rw [Real.exp_neg, Real.exp_log hp_pos]
      _ ≤ Real.exp (-Real.log (p : ℝ) / (51.9 * Real.log (Real.log (p : ℝ)))) := Real.exp_le_exp.mpr hneg_le
  have h1_le : (1 : ℝ) ≤ (p : ℝ) * Real.exp (-Real.log (p : ℝ) / (51.9 * Real.log (Real.log (p : ℝ)))) := by
    calc (1 : ℝ) = (p : ℝ) * (p : ℝ)⁻¹ := (mul_inv_cancel₀ hp_pos.ne').symm
      _ ≤ (p : ℝ) * Real.exp (-Real.log (p : ℝ) / (51.9 * Real.log (Real.log (p : ℝ)))) :=
          mul_le_mul_of_nonneg_left hexp_ge hp_pos.le
  have hexp3 : Real.exp 3 < 25 := by
    rw [show (3 : ℝ) = 1 + (1 + 1) by norm_num, Real.exp_add, Real.exp_add]
    have h1 := Real.exp_one_lt_d9
    have h0 := Real.exp_pos 1
    nlinarith [sq_nonneg (Real.exp 1)]
  have hexp32 : Real.exp (3 / 2 : ℝ) < (d : ℝ) := by
    have hsq : Real.exp (3 / 2 : ℝ) * Real.exp (3 / 2 : ℝ) = Real.exp 3 := by
      rw [← Real.exp_add]; norm_num
    have h0 := Real.exp_pos (3 / 2 : ℝ)
    have hd5 : (5 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd5_nat
    nlinarith
  have hlogd : (3 / 2 : ℝ) < Real.log (d : ℝ) := by
    rw [← Real.log_exp (3 / 2 : ℝ)]
    exact Real.log_lt_log (Real.exp_pos _) hexp32
  have hprod_gt1 : (1 : ℝ) < Real.log 2 * Real.log (d : ℝ) := by nlinarith
  have hv_le : (padicValNat p (2 ^ d - 1) : ℝ) ≤ 1 := by exact_mod_cast hv
  calc (padicValNat p (2 ^ d - 1) : ℝ)
      ≤ 1 := hv_le
    _ < Real.log 2 * Real.log (d : ℝ) := hprod_gt1
    _ = 1 * (Real.log 2 * Real.log (d : ℝ)) := (one_mul _).symm
    _ ≤ ((p : ℝ) * Real.exp (-Real.log (p : ℝ) / (51.9 * Real.log (Real.log (p : ℝ))))) *
          (Real.log 2 * Real.log (d : ℝ)) :=
        mul_le_mul_of_nonneg_right h1_le (by nlinarith)
    _ = (p : ℝ) * Real.exp (-Real.log (p : ℝ) / (51.9 * Real.log (Real.log (p : ℝ)))) *
          Real.log 2 * Real.log (d : ℝ) := by ring
