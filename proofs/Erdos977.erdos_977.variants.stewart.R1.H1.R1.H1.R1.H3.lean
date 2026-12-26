import OMAReductions.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_Erdos977_erdos_977_variants_stewart_R1_H1_R1_H1_R1.H3 := by
  intro p hp hp2
  haveI : Fact p.Prime := ⟨hp⟩
  set d : ℕ := orderOf (2 : ZMod p)
  have h2ne0 : (2 : ZMod p) ≠ 0 := by
    intro h
    rw [show (2 : ZMod p) = ((2 : ℕ) : ZMod p) by norm_num, ZMod.natCast_eq_zero_iff] at h
    have hle := Nat.le_of_dvd (by norm_num) h
    omega
  have hfermat : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne0
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hfermat
  have hd_ne : d ≠ 0 := ne_zero_of_dvd_ne_zero (by omega) hd_dvd
  have h2d_ge : 2 ≤ 2 ^ d := by
    calc 2 = 2 ^ 1 := by simp
      _ ≤ 2 ^ d := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hle : p ^ padicValNat p (2 ^ d - 1) ≤ 2 ^ d - 1 :=
    Nat.le_of_dvd (by omega) pow_padicValNat_dvd
  have hlt_nat : p ^ padicValNat p (2 ^ d - 1) < 2 ^ d := by omega
  have hlt_real : ((p : ℝ) ^ padicValNat p (2 ^ d - 1)) < (2 : ℝ) ^ d := by
    exact_mod_cast hlt_nat
  have hpos_lhs : (0 : ℝ) < (p : ℝ) ^ padicValNat p (2 ^ d - 1) := by
    apply pow_pos
    exact_mod_cast hp.pos
  have hlog := Real.log_lt_log hpos_lhs hlt_real
  simpa [Real.log_pow] using hlog
