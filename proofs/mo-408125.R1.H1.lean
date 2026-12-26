import OMAReductions.R_mo_408125_R1
import Mathlib

open OMA.S_mo_408125 (invPow2) in
theorem OMA.solution : OMA.R_mo_408125_R1.H1 := by
  intro n t hn ht
  have hm : 1 < (3 : ℕ) ^ n := one_lt_pow₀ (by decide) (Nat.ne_of_gt hn)
  haveI : NeZero ((3 : ℕ) ^ n) := ⟨by omega⟩
  have hi : (2 : ZMod (3 ^ n)) * (2 : ZMod (3 ^ n))⁻¹ = 1 :=
    ZMod.coe_mul_inv_eq_one 2 ((by decide : Nat.Coprime 2 3).pow_right n)
  have hcast : ((2 ^ t * invPow2 n t : ℕ) : ZMod (3 ^ n)) = 1 := by
    rw [Nat.cast_mul, Nat.cast_pow, Nat.cast_two, invPow2, ZMod.natCast_zmod_val,
      ← mul_pow, hi, one_pow]
  have hmod := congrArg ZMod.val hcast
  rw [ZMod.val_natCast, ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hm] at hmod
  have heven : 2 ∣ 2 ^ t * invPow2 n t :=
    dvd_mul_of_dvd_left (dvd_pow_self 2 (Nat.ne_of_gt ht)) _
  by_contra! hle
  by_cases hlt : 2 ^ t * invPow2 n t < 3 ^ n
  · rw [Nat.mod_eq_of_lt hlt] at hmod
    norm_num [hmod] at heven
  · have heq : 2 ^ t * invPow2 n t = 3 ^ n := by omega
    simp [heq] at hmod
