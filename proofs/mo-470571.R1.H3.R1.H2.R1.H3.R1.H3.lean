import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of mo-470571.R1.H3.R1.H2.R1.H3.R1.H3:
-- Base-m Fermat-quotient dual obstruction for odd m > 1 with p = (2*m)^4 + 1 prime:
-- p^2 | 2^((2*m)^4 / 4) + 1 implies ord_p(2) = 8*k (k odd) and 2^(4*k) = -1 (mod p^2),
-- while (2*m)^(4*k) = (p - 1)^k = -1 + k * p (mod p^2), forcing m^(4*k) + k * p = 1 (mod p^2).

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H3

private def altSum (a : ℤ) : ℕ → ℤ
  | 0 => 1
  | t + 1 => a ^ (2 * t + 2) - a ^ (2 * t + 1) + altSum a t

private lemma mul_altSum (a : ℤ) :
    ∀ t : ℕ, (a + 1) * altSum a t = a ^ (2 * t + 1) + 1
  | 0 => by simp [altSum]
  | t + 1 => by
    simp only [altSum]
    have ih := mul_altSum a t
    linear_combination ih

private lemma altSum_cast_zmod {p : ℕ} (a : ℤ) (ha : (a : ZMod p) = -1) :
    ∀ t : ℕ, (altSum a t : ZMod p) = ((2 * t + 1 : ℕ) : ZMod p)
  | 0 => by simp [altSum]
  | t + 1 => by
    simp only [altSum]
    have ih := altSum_cast_zmod a ha t
    push_cast at ih ⊢
    rw [ha, ih]
    have h1 : (-1 : ZMod p) ^ (2 * t + 2) = 1 := by
      rw [show 2 * t + 2 = 2 * (t + 1) by omega, pow_mul]
      norm_num
    have h2 : (-1 : ZMod p) ^ (2 * t + 1) = -1 := by
      rw [pow_succ, pow_mul]
      norm_num
    rw [h1, h2]
    ring

private lemma even_of_dvd_two_mul_not_dvd {d q : ℕ} (hd1 : d ∣ 2 * q) (hd2 : ¬ (d ∣ q)) :
    2 ∣ d := by
  by_contra h2
  have hcop : Nat.Coprime d 2 := by
    rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    exact h2
  exact hd2 (hcop.dvd_of_dvd_mul_left hd1)

private lemma eight_dvd_of_dvd_eight_mul_not_dvd_four_mul {d q : ℕ}
    (h8 : d ∣ 8 * q) (h4 : ¬ (d ∣ 4 * q)) : ∃ k : ℕ, d = 8 * k ∧ k ∣ q := by
  have h8' : d ∣ 2 * (4 * q) := by simpa [show 2 * (4 * q) = 8 * q by ring] using h8
  obtain ⟨d1, hd1⟩ := even_of_dvd_two_mul_not_dvd h8' h4
  have hd1_4 : d1 ∣ 4 * q := by
    rw [hd1] at h8'
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp h8'
  have hd1_n2 : ¬ (d1 ∣ 2 * q) := by
    intro h
    apply h4
    rw [hd1, show 4 * q = 2 * (2 * q) by ring]
    exact Nat.mul_dvd_mul_left 2 h
  have hd1_4' : d1 ∣ 2 * (2 * q) := by simpa [show 2 * (2 * q) = 4 * q by ring] using hd1_4
  obtain ⟨d2, hd2⟩ := even_of_dvd_two_mul_not_dvd hd1_4' hd1_n2
  have hd2_2 : d2 ∣ 2 * q := by
    rw [hd2] at hd1_4'
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd1_4'
  have hd2_n1 : ¬ (d2 ∣ q) := by
    intro h
    apply hd1_n2
    rw [hd2]
    exact Nat.mul_dvd_mul_left 2 h
  obtain ⟨k, hk⟩ := even_of_dvd_two_mul_not_dvd hd2_2 hd2_n1
  have hkq : k ∣ q := by
    rw [hk] at hd2_2
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hd2_2
  exact ⟨k, by omega, hkq⟩

private lemma odd_of_dvd_odd {a b : ℕ} (hb : Odd b) (h : a ∣ b) : Odd a := by
  obtain ⟨u, hu⟩ := h
  rcases Nat.even_or_odd a with ⟨j, rfl⟩ | ha
  · exfalso
    obtain ⟨r, hr⟩ := hb
    have h2 : 2 ∣ b := ⟨j * u, by rw [hu]; ring⟩
    obtain ⟨s, hs⟩ := h2
    omega
  · exact ha

private lemma int_sq_dvd_of_mul {p : ℕ} (hp : p.Prime) {A B : ℤ}
    (hnd : ¬ ((p : ℤ) ∣ B)) (hdvd : ((p ^ 2 : ℕ) : ℤ) ∣ A * B) :
    ((p ^ 2 : ℕ) : ℤ) ∣ A := by
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have hsq : ((p ^ 2 : ℕ) : ℤ) = (p : ℤ) * (p : ℤ) := by push_cast; ring
  rw [hsq] at hdvd ⊢
  have h1 : (p : ℤ) ∣ A * B := dvd_trans (dvd_mul_right (p : ℤ) (p : ℤ)) hdvd
  have hpA : (p : ℤ) ∣ A := (hpZ.dvd_or_dvd h1).resolve_right hnd
  obtain ⟨A', rfl⟩ := hpA
  have h2 : (p : ℤ) * (p : ℤ) ∣ (p : ℤ) * (A' * B) := by
    simpa [mul_assoc] using hdvd
  have hp_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have h3 : (p : ℤ) ∣ A' * B := (mul_dvd_mul_iff_left hp_ne).mp h2
  have hpA' : (p : ℤ) ∣ A' := (hpZ.dvd_or_dvd h3).resolve_right hnd
  obtain ⟨A'', rfl⟩ := hpA'
  refine ⟨A'', ?_⟩
  ring

private lemma sub_one_pow_odd_modEq (p : ℤ) :
    ∀ t : ℕ, (p - 1) ^ (2 * t + 1) ≡ -1 + (2 * t + 1 : ℤ) * p [ZMOD p ^ 2]
  | 0 => by
    have : (p - 1) ^ 1 = -1 + (2 * (0 : ℕ) + 1 : ℤ) * p := by ring
    rw [this]
  | t + 1 => by
    have ih := sub_one_pow_odd_modEq p t
    have hmul : (p - 1) ^ (2 * t + 1) * (p - 1) ^ 2 ≡
        (-1 + (2 * t + 1 : ℤ) * p) * (p - 1) ^ 2 [ZMOD p ^ 2] :=
      ih.mul_right ((p - 1) ^ 2)
    have hpow : (p - 1) ^ (2 * (t + 1) + 1) = (p - 1) ^ (2 * t + 1) * (p - 1) ^ 2 := by
      rw [← pow_add]
      ring_nf
    rw [hpow]
    refine hmul.trans ?_
    rw [Int.modEq_iff_dvd]
    refine ⟨-(2 * (t : ℤ) + 1) * p + (4 * (t : ℤ) + 3), ?_⟩
    push_cast
    ring

private lemma pow_4k_dvd_of_dvd (m : ℕ) (hm1 : 1 < m) (hodd : Odd m)
    (hp : ((2 * m) ^ 4 + 1).Prime)
    (hdvd : ((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ ((2 * m) ^ 4 / 4) + 1) :
    let p : ℕ := (2 * m) ^ 4 + 1
    let k : ℕ := orderOf (2 : ZMod p) / 8
    Odd k ∧ (((p ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1) := by
  intro p k
  have : Fact p.Prime := ⟨hp⟩
  have hdiv4 : (2 * m) ^ 4 / 4 = 4 * m ^ 4 := by
    have : (2 * m) ^ 4 = 4 * (4 * m ^ 4) := by ring
    omega
  rw [hdiv4] at hdvd
  have hm3 : 3 ≤ m := by
    obtain ⟨j, hj⟩ := hodd
    omega
  have hp_gt : 256 < p := by
    have h1 : 3 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm3 4
    have h2 : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
    omega
  have h2ne : (2 : ZMod p) ≠ 0 := by
    intro h
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have hp_dvd : p ∣ 2 ^ (4 * m ^ 4) + 1 :=
    dvd_trans (dvd_pow_self p (by decide)) hdvd
  have hpow_neg : (2 : ZMod p) ^ (4 * m ^ 4) = -1 := by
    have h0 : ((2 ^ (4 * m ^ 4) + 1 : ℕ) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ p).mpr hp_dvd
    push_cast at h0
    linear_combination h0
  set d : ℕ := orderOf (2 : ZMod p) with hd_def
  have hd_dvd8 : d ∣ 8 * m ^ 4 := by
    apply orderOf_dvd_of_pow_eq_one
    rw [show 8 * m ^ 4 = 4 * m ^ 4 * 2 by ring, pow_mul, hpow_neg]
    norm_num
  have hd_ndvd4 : ¬ (d ∣ 4 * m ^ 4) := by
    intro hd4
    have h1 : (2 : ZMod p) ^ (4 * m ^ 4) = 1 := orderOf_dvd_iff_pow_eq_one.mp hd4
    rw [hpow_neg] at h1
    have h2z : (2 : ZMod p) = 0 := by
      have : (1 : ZMod p) + 1 = 0 := by linear_combination -h1
      simpa [one_add_one_eq_two] using this
    exact h2ne h2z
  obtain ⟨k', hd_eq', hk'_dvd⟩ := eight_dvd_of_dvd_eight_mul_not_dvd_four_mul hd_dvd8 hd_ndvd4
  have hk_eq : k = k' := by
    change d / 8 = k'
    omega
  have hd_eq : d = 8 * k := by omega
  have hk_dvd : k ∣ m ^ 4 := by rwa [hk_eq]
  have hm4_odd : Odd (m ^ 4) := hodd.pow
  have hk_odd : Odd k := odd_of_dvd_odd hm4_odd hk_dvd
  have hk_pos : 0 < k := by
    obtain ⟨j, hj⟩ := hk_odd
    omega
  have h2_4k_neg : (2 : ZMod p) ^ (4 * k) = -1 := by
    have hsq : ((2 : ZMod p) ^ (4 * k)) ^ 2 = 1 := by
      rw [← pow_mul, show 4 * k * 2 = 8 * k by ring, ← hd_eq]
      exact pow_orderOf_eq_one (2 : ZMod p)
    have hfac : ((2 : ZMod p) ^ (4 * k) - 1) * ((2 : ZMod p) ^ (4 * k) + 1) = 0 := by
      linear_combination hsq
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exfalso
      have hpow1 : (2 : ZMod p) ^ (4 * k) = 1 := sub_eq_zero.mp h1
      have hd4k : d ∣ 4 * k := orderOf_dvd_of_pow_eq_one hpow1
      have hle : d ≤ 4 * k := Nat.le_of_dvd (by omega) hd4k
      omega
    · linear_combination h2
  have ⟨u, hu⟩ := hk_dvd
  have hu_dvd : u ∣ m ^ 4 := ⟨k, by rw [hu, mul_comm]⟩
  have hu_odd : Odd u := odd_of_dvd_odd hm4_odd hu_dvd
  obtain ⟨t, ht⟩ := hu_odd
  have hu_pos : 0 < u := by omega
  have hu_lt_p : u < p := by
    have h1 : u ≤ m ^ 4 := by
      rw [hu]
      exact Nat.le_mul_of_pos_left u hk_pos
    have h2 : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
    omega
  have hpow_fac :
      ((2 : ℤ) ^ (4 * k) + 1) * altSum ((2 : ℤ) ^ (4 * k)) t = (2 : ℤ) ^ (4 * m ^ 4) + 1 := by
    rw [mul_altSum, ← pow_mul, ← ht, show 4 * k * u = 4 * (k * u) by ring, ← hu]
  have hdvdZ_full : ((p ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (4 * m ^ 4) + 1 := by
    exact_mod_cast hdvd
  have hnd_alt : ¬ ((p : ℤ) ∣ altSum ((2 : ℤ) ^ (4 * k)) t) := by
    intro hd_alt
    have h0 : (altSum ((2 : ℤ) ^ (4 * k)) t : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hd_alt
    have ha : (((2 : ℤ) ^ (4 * k) : ℤ) : ZMod p) = -1 := by
      push_cast
      exact h2_4k_neg
    rw [altSum_cast_zmod _ ha t, ← ht] at h0
    have hpu : p ∣ u := (ZMod.natCast_eq_zero_iff u p).mp h0
    have hle : p ≤ u := Nat.le_of_dvd hu_pos hpu
    omega
  have hdvdZ_4k : ((p ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 := by
    rw [← hpow_fac] at hdvdZ_full
    exact int_sq_dvd_of_mul hp hnd_alt hdvdZ_full
  exact ⟨hk_odd, hdvdZ_4k⟩

theorem h3_main : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1.H3 := by
  intro m hm1 hodd hp hneq hdvd
  set p : ℕ := (2 * m) ^ 4 + 1 with hp_def
  set k : ℕ := orderOf (2 : ZMod p) / 8 with hk_def
  obtain ⟨hk_odd, hdvd_4k⟩ := pow_4k_dvd_of_dvd m hm1 hodd hp hdvd
  have hk_odd' : Odd k := hk_odd
  have hdvd_4k' : ((p ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 := hdvd_4k
  obtain ⟨t, ht⟩ := hk_odd'
  have h2m_4 : ((2 * m : ℤ) ^ 4) = (p : ℤ) - 1 := by
    simp only [p]
    push_cast
    ring
  have hprod_eq : (2 : ℤ) ^ (4 * k) * (m : ℤ) ^ (4 * k) = ((p : ℤ) - 1) ^ (2 * t + 1) := by
    rw [← mul_pow, ← ht, pow_mul, h2m_4]
  have hmod_rhs : ((p : ℤ) - 1) ^ (2 * t + 1) ≡ -1 + (k : ℤ) * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    have h1 := sub_one_pow_odd_modEq (p : ℤ) t
    have hkcast : (2 * (t : ℤ) + 1 : ℤ) = (k : ℤ) := by
      rw [ht]
      push_cast
      ring
    simpa [hkcast] using h1
  have hmod_2 : (2 : ℤ) ^ (4 * k) ≡ -1 [ZMOD (p : ℤ) ^ 2] := by
    rw [Int.modEq_iff_dvd]
    obtain ⟨q, hq⟩ := hdvd_4k'
    refine ⟨-q, ?_⟩
    push_cast at hq
    linarith
  have hmod_lhs :
      (2 : ℤ) ^ (4 * k) * (m : ℤ) ^ (4 * k) ≡ -(m : ℤ) ^ (4 * k) [ZMOD (p : ℤ) ^ 2] := by
    simpa using hmod_2.mul_right ((m : ℤ) ^ (4 * k))
  have hmod_neg : -(m : ℤ) ^ (4 * k) ≡ -1 + (k : ℤ) * (p : ℤ) [ZMOD (p : ℤ) ^ 2] := by
    rw [hprod_eq] at hmod_lhs
    exact hmod_lhs.symm.trans hmod_rhs
  have hmod_natZ :
      ((m ^ (4 * k) + k * p : ℕ) : ℤ) ≡ (1 : ℤ) [ZMOD ((p ^ 2 : ℕ) : ℤ)] := by
    rw [Int.modEq_iff_dvd] at hmod_neg ⊢
    obtain ⟨q, hq⟩ := hmod_neg
    refine ⟨-q, ?_⟩
    push_cast
    linarith
  have hmod_nat : (m ^ (4 * k) + k * p) ≡ 1 [MOD p ^ 2] :=
    Int.natCast_modEq_iff.mp hmod_natZ
  have hp2_gt1 : 1 < p ^ 2 := by
    have hp2 : 2 ≤ p := hp.two_le
    nlinarith
  have hrem : (m ^ (4 * k) + k * p) % p ^ 2 = 1 := by
    change (m ^ (4 * k) + k * p) % p ^ 2 = 1 % p ^ 2 at hmod_nat
    rw [Nat.mod_eq_of_lt hp2_gt1] at hmod_nat
    exact hmod_nat
  exact hneq hrem

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H3

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1.H3 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H3.h3_main
