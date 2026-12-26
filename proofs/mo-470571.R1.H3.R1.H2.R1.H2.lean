import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of mo-470571.R1.H3.R1.H2.R1.H2:
-- No odd prime p with 2^(ord_p(2)) <= p^2, or with even d = ord_p(2) and 2^(d/2) + 1 < p^2,
-- can satisfy p^2 | 2^(p - 1) - 1.

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H2

private lemma one_add_mul_pow_modEq (p q : ℕ) :
    ∀ k : ℕ, (1 + p * q) ^ k ≡ 1 + k * p * q [MOD p ^ 2]
  | 0 => by simp [Nat.ModEq]
  | k + 1 => by
    have ih := one_add_mul_pow_modEq p q k
    have hmul : (1 + p * q) ^ k * (1 + p * q) ≡ (1 + k * p * q) * (1 + p * q) [MOD p ^ 2] :=
      ih.mul_right (1 + p * q)
    have hstep : (1 + k * p * q) * (1 + p * q) =
        (1 + (k + 1) * p * q) + p ^ 2 * (k * q ^ 2) := by
      ring
    rw [pow_succ]
    refine hmul.trans ?_
    rw [hstep]
    change ((1 + (k + 1) * p * q) + p ^ 2 * (k * q ^ 2)) % p ^ 2 =
      (1 + (k + 1) * p * q) % p ^ 2
    exact Nat.add_mul_mod_self_left _ _ _

private lemma dvd_pow_orderOf_sub_one {p : ℕ} (hp : p.Prime) (hp2 : 2 < p)
    (hdvd : p ^ 2 ∣ 2 ^ (p - 1) - 1) :
    p ^ 2 ∣ 2 ^ orderOf (2 : ZMod p) - 1 := by
  have : Fact p.Prime := ⟨hp⟩
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hflt : (2 : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one h2ne
  set d : ℕ := orderOf (2 : ZMod p) with hd_def
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one hflt
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have hpow_d : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
  have h2d_ge1 : 1 ≤ 2 ^ d := Nat.one_le_pow d 2 (by decide)
  have hp_dvd_2d : p ∣ 2 ^ d - 1 := by
    have hcast : ((2 ^ d - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub h2d_ge1, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one, hpow_d, sub_self]
    exact (ZMod.natCast_eq_zero_iff _ p).mp hcast
  obtain ⟨q, hq⟩ := hp_dvd_2d
  have h2d_eq : 2 ^ d = 1 + p * q := by omega
  obtain ⟨k, hk⟩ := hd_dvd
  have hk_pos : 0 < k := by
    by_contra h0
    have : k = 0 := by omega
    rw [this, mul_zero] at hk
    omega
  have hk_lt : k < p := by
    have : k ≤ d * k := Nat.le_mul_of_pos_left k hd_pos
    omega
  have hnd_k : ¬ (p ∣ k) := by
    intro hpk
    have := Nat.le_of_dvd hk_pos hpk
    omega
  have hmod1 : 2 ^ (p - 1) ≡ 1 [MOD p ^ 2] := by
    obtain ⟨t, ht⟩ := hdvd
    have h1le : 1 ≤ 2 ^ (p - 1) := Nat.one_le_pow (p - 1) 2 (by decide)
    have heq : 2 ^ (p - 1) = 1 + p ^ 2 * t := by omega
    rw [heq]
    change (1 + p ^ 2 * t) % p ^ 2 = 1 % p ^ 2
    exact Nat.add_mul_mod_self_left 1 (p ^ 2) t
  have hmod2 : 2 ^ (p - 1) ≡ 1 + k * p * q [MOD p ^ 2] := by
    rw [hk, pow_mul, h2d_eq]
    exact one_add_mul_pow_modEq p q k
  have hmod3 : 1 + k * p * q ≡ 1 [MOD p ^ 2] := hmod2.symm.trans hmod1
  have hp2_dvd_kpq : p ^ 2 ∣ k * p * q := by
    have hZ : ((1 + k * p * q : ℕ) : ℤ) ≡ ((1 : ℕ) : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] :=
      Int.natCast_modEq_iff.mpr hmod3
    have hdZ : ((p ^ 2 : ℕ) : ℤ) ∣ ((1 : ℕ) : ℤ) - ((1 + k * p * q : ℕ) : ℤ) :=
      Int.modEq_iff_dvd.mp hZ
    have hdZ' : ((p ^ 2 : ℕ) : ℤ) ∣ ((k * p * q : ℕ) : ℤ) := by
      have : ((k * p * q : ℕ) : ℤ) = -(((1 : ℕ) : ℤ) - ((1 + k * p * q : ℕ) : ℤ)) := by
        push_cast; ring
      rw [this]
      exact dvd_neg.mpr hdZ
    exact Int.ofNat_dvd.mp hdZ'
  have hp_dvd_kq : p ∣ k * q := by
    have hrew : p * p ∣ p * (k * q) := by
      have h1 : p ^ 2 = p * p := sq p
      have h2 : k * p * q = p * (k * q) := by ring
      rwa [← h1, ← h2]
    exact (Nat.mul_dvd_mul_iff_left hp.pos).mp hrew
  have hp_dvd_q : p ∣ q := (hp.dvd_mul.mp hp_dvd_kq).resolve_left hnd_k
  obtain ⟨r, hr⟩ := hp_dvd_q
  rw [hq, hr]
  refine ⟨r, ?_⟩
  ring

private lemma pow_two_mul_sub_one (m : ℕ) :
    2 ^ (2 * m) - 1 = (2 ^ m - 1) * (2 ^ m + 1) := by
  have hx : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
  have h1 : 2 ^ (2 * m) = (2 ^ m) ^ 2 := by rw [← pow_mul, mul_comm]
  rw [h1]
  zify [hx, Nat.one_le_pow 2 (2 ^ m) hx]
  ring

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H2

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1.H2 := by
  intro p hp hp2 hcond hdvd
  have : Fact p.Prime := ⟨hp⟩
  have hp2_dvd : p ^ 2 ∣ 2 ^ orderOf (2 : ZMod p) - 1 :=
    OMA.P_mo_470571_R1_H3_R1_H2_R1_H2.dvd_pow_orderOf_sub_one hp hp2 hdvd
  set d : ℕ := orderOf (2 : ZMod p) with hd_def
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hd_dvd : d ∣ p - 1 := orderOf_dvd_of_pow_eq_one (ZMod.pow_card_sub_one_eq_one h2ne)
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  rcases hcond with hle | ⟨⟨m, hm⟩, hlt⟩
  · have h2d_gt : 1 < 2 ^ d := by
      have : 2 ^ 1 ≤ 2 ^ d := Nat.pow_le_pow_right (by decide) hd_pos
      omega
    have hle_sub : p ^ 2 ≤ 2 ^ d - 1 := Nat.le_of_dvd (by omega) hp2_dvd
    omega
  · have hd2m : d = 2 * m := by omega
    have hm_pos : 0 < m := by omega
    have hd_half : d / 2 = m := by omega
    rw [hd_half] at hlt
    have hnd_sub : ¬ (p ∣ 2 ^ m - 1) := by
      intro hpm
      have h1le : 1 ≤ 2 ^ m := Nat.one_le_pow m 2 (by decide)
      have hcast : ((2 ^ m - 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ p).mpr hpm
      rw [Nat.cast_sub h1le, Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one] at hcast
      have hpow1 : (2 : ZMod p) ^ m = 1 := sub_eq_zero.mp hcast
      have hdm : d ∣ m := orderOf_dvd_of_pow_eq_one hpow1
      have hle_m : d ≤ m := Nat.le_of_dvd hm_pos hdm
      omega
    have hcop : Nat.Coprime (p ^ 2) (2 ^ m - 1) :=
      (hp.coprime_iff_not_dvd.mpr hnd_sub).pow_left 2
    rw [hd2m, OMA.P_mo_470571_R1_H3_R1_H2_R1_H2.pow_two_mul_sub_one m] at hp2_dvd
    have hp2_plus : p ^ 2 ∣ 2 ^ m + 1 := hcop.dvd_of_dvd_mul_left hp2_dvd
    have hle_plus : p ^ 2 ≤ 2 ^ m + 1 := Nat.le_of_dvd (by positivity) hp2_plus
    omega
