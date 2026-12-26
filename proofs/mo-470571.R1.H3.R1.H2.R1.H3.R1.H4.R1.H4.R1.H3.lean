import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Proof of mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4.R1.H3:
-- Quarter-exponent base-2 mod-p^2 law and exponential order bound.
-- From (2*m)^4 = p - 1 and 4*m^k = (-1)^(m/2) * (4 - k*p) (mod p^2), we deduce:
--   16 * 2^k = 4 * (-1)^(m/2 + k/4) * (4 + (k%4)*p) * (2*m)^(k%4) (mod p^2).
-- Canceling 8 (when k % 4 = 1) or 32 (when k % 4 = 3) yields the exact mod-p^2 residue
-- of 2^(k+1) or 2^(k-1). In the k % 4 = 1 case, mod-3 and mod-5 obstructions force the
-- quotient Q >= 7, giving 3 * p^2 < 2^k; in the k % 4 = 3 case, Q >= 1 gives p^2 < 2^k.

namespace OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3

private lemma zmod_sq_zero (p : ℕ) : (p : ZMod (p ^ 2)) ^ 2 = 0 := by
  have h : ((p ^ 2 : ℕ) : ZMod (p ^ 2)) = 0 := ZMod.natCast_self (p ^ 2)
  rw [Nat.cast_pow] at h
  exact h

private lemma sub_one_pow_zmod_sq (p q : ℕ) :
    ((p : ZMod (p ^ 2)) - 1) ^ q =
      (-1 : ZMod (p ^ 2)) ^ q * (1 - (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
  have hp2 : (p : ZMod (p ^ 2)) ^ 2 = 0 := zmod_sq_zero p
  induction q with
  | zero => simp
  | succ n ih =>
    rw [pow_succ ((p : ZMod (p ^ 2)) - 1), ih, pow_succ (-1 : ZMod (p ^ 2))]
    push_cast
    linear_combination (-((-1 : ZMod (p ^ 2)) ^ n) * (n : ZMod (p ^ 2))) * hp2

private lemma cancel_two_zmod_sq {p : ℕ} (hp_odd : Odd p) {a b : ZMod (p ^ 2)}
    (h : 2 * a = 2 * b) : a = b := by
  have hp2_odd : Odd (p ^ 2) := hp_odd.pow
  obtain ⟨t, ht⟩ := hp2_odd
  have hinv : (2 : ZMod (p ^ 2)) * ((t + 1 : ℕ) : ZMod (p ^ 2)) = 1 := by
    have hnat : 2 * (t + 1) = p ^ 2 + 1 := by omega
    have hcast := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) hnat
    rw [Nat.cast_mul, Nat.cast_ofNat] at hcast
    conv_rhs at hcast => rw [Nat.cast_add, ZMod.natCast_self, zero_add, Nat.cast_one]
    exact hcast
  calc a = 1 * a := (one_mul a).symm
    _ = ((t + 1 : ℕ) : ZMod (p ^ 2)) * (2 * a) := by
        rw [← mul_assoc, mul_comm _ (2 : ZMod (p ^ 2)), hinv]
    _ = ((t + 1 : ℕ) : ZMod (p ^ 2)) * (2 * b) := by rw [h]
    _ = 1 * b := by
        rw [← mul_assoc, mul_comm _ (2 : ZMod (p ^ 2)), hinv]
    _ = b := one_mul b

private lemma neg_one_pow_eq {R : Type*} [Ring R] (n : ℕ) :
    (-1 : R) ^ n = if n % 2 = 0 then 1 else -1 := by
  by_cases h : n % 2 = 0
  · rw [if_pos h]
    obtain ⟨t, ht⟩ : ∃ t, n = 2 * t := ⟨n / 2, by omega⟩
    rw [ht, pow_mul]
    norm_num
  · rw [if_neg h]
    obtain ⟨t, ht⟩ : ∃ t, n = 2 * t + 1 := ⟨n / 2, by omega⟩
    rw [ht, pow_succ, pow_mul]
    norm_num

private lemma two_pow_four_mul_add_two_mod5 (q : ℕ) : 2 ^ (4 * q + 2) % 5 = 4 := by
  have h1 : 2 ^ (4 * q + 2) = (2 ^ 4) ^ q * 4 := by
    rw [pow_add, pow_mul]; norm_num
  rw [h1, Nat.mul_mod, Nat.pow_mod]
  norm_num

private lemma two_pow_even_mod3 (t : ℕ) : 2 ^ (2 * t) % 3 = 1 := by
  rw [pow_mul, Nat.pow_mod]
  norm_num

private lemma p_sq_mod3 (m : ℕ) : ((2 * m) ^ 4 + 1) ^ 2 % 3 = 1 := by
  have h1 : (2 * m) ^ 4 + 1 = 16 * m ^ 4 + 1 := by ring
  rw [h1]
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm with h0 | h1' | h2
  · obtain ⟨t, ht⟩ : ∃ t, m = 3 * t := ⟨m / 3, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 3 * t + 1 := ⟨m / 3, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 3 * t + 2 := ⟨m / 3, by omega⟩
    rw [ht]; ring_nf; omega

private lemma m_mul_p_add_four_mod3 (m : ℕ) : m * (((2 * m) ^ 4 + 1) + 4) % 3 = 0 := by
  have h1 : (2 * m) ^ 4 + 1 = 16 * m ^ 4 + 1 := by ring
  rw [h1]
  have hm : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm with h0 | h1' | h2
  · obtain ⟨t, ht⟩ : ∃ t, m = 3 * t := ⟨m / 3, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 3 * t + 1 := ⟨m / 3, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 3 * t + 2 := ⟨m / 3, by omega⟩
    rw [ht]; ring_nf; omega

private lemma q_ne_one_add_mod5 (m : ℕ) :
    (((2 * m) ^ 4 + 1) ^ 2 + m * (((2 * m) ^ 4 + 1) + 4)) % 5 ≠ 4 := by
  have h1 : (2 * m) ^ 4 + 1 = 16 * m ^ 4 + 1 := by ring
  rw [h1]
  have hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hm with h0 | h1' | h2 | h3 | h4
  · obtain ⟨t, ht⟩ : ∃ t, m = 5 * t := ⟨m / 5, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 5 * t + 1 := ⟨m / 5, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 5 * t + 2 := ⟨m / 5, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 5 * t + 3 := ⟨m / 5, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 5 * t + 4 := ⟨m / 5, by omega⟩
    rw [ht]; ring_nf; omega

private lemma q_ne_one_sub_mod5 (m : ℕ) :
    (4 + m * (((2 * m) ^ 4 + 1) + 4)) % 5 ≠ ((2 * m) ^ 4 + 1) ^ 2 % 5 := by
  have h1 : (2 * m) ^ 4 + 1 = 16 * m ^ 4 + 1 := by ring
  rw [h1]
  have hm : m % 5 = 0 ∨ m % 5 = 1 ∨ m % 5 = 2 ∨ m % 5 = 3 ∨ m % 5 = 4 := by omega
  rcases hm with h0 | h1' | h2 | h3 | h4
  · obtain ⟨t, ht⟩ : ∃ t, m = 5 * t := ⟨m / 5, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 5 * t + 1 := ⟨m / 5, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 5 * t + 2 := ⟨m / 5, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 5 * t + 3 := ⟨m / 5, by omega⟩
    rw [ht]; ring_nf; omega
  · obtain ⟨t, ht⟩ : ∃ t, m = 5 * t + 4 := ⟨m / 5, by omega⟩
    rw [ht]; ring_nf; omega

private lemma two_mul_R3_lt (m : ℕ) (hm : 50000 < m) :
    2 * (m ^ 3 * (3 * ((2 * m) ^ 4 + 1) + 4)) < ((2 * m) ^ 4 + 1) ^ 2 := by
  have hm3 : 1 ≤ m ^ 3 := Nat.one_le_pow 3 m (by omega)
  have hm4 : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m (by omega)
  have h1 : 2 * (m ^ 3 * (3 * ((2 * m) ^ 4 + 1) + 4)) = 96 * m ^ 7 + 14 * m ^ 3 := by ring
  have h2 : ((2 * m) ^ 4 + 1) ^ 2 = 256 * m ^ 8 + 32 * m ^ 4 + 1 := by ring
  rw [h1, h2]
  have h78 : 96 * m ^ 7 < 256 * m ^ 8 := by
    have h7pos : 0 < m ^ 7 := by positivity
    calc 96 * m ^ 7 < 256 * (50000 * m ^ 7) := by omega
      _ ≤ 256 * (m * m ^ 7) := Nat.mul_le_mul_left 256 (Nat.mul_le_mul_right (m ^ 7) (by omega))
      _ = 256 * m ^ 8 := by ring
  have h34 : 14 * m ^ 3 < 32 * m ^ 4 := by
    calc 14 * m ^ 3 < 32 * (50000 * m ^ 3) := by omega
      _ ≤ 32 * (m * m ^ 3) := Nat.mul_le_mul_left 32 (Nat.mul_le_mul_right (m ^ 3) (by omega))
      _ = 32 * m ^ 4 := by ring
  omega

theorem h3_main : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 := by
  intro m k hm hodd _hp hk_odd hk41 _hk_dvd hdual
  set p : ℕ := (2 * m) ^ 4 + 1 with hp_def
  set q : ℕ := k / 4 with hq_def
  set r : ℕ := k % 4 with hr_def
  have hp_eq : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
  have hp_odd : Odd p := ⟨8 * m ^ 4, by omega⟩
  have hp2_zero : (p : ZMod (p ^ 2)) ^ 2 = 0 := zmod_sq_zero p
  have h2m4 : ((2 * m : ℕ) : ZMod (p ^ 2)) ^ 4 = (p : ZMod (p ^ 2)) - 1 := by
    have hnat : (2 * m) ^ 4 + 1 = p := rfl
    have hcast := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) hnat
    push_cast at hcast ⊢
    linear_combination hcast
  have hk_eq : k = 4 * q + r := by omega
  have h2mk : ((2 * m : ℕ) : ZMod (p ^ 2)) ^ k =
      (-1 : ZMod (p ^ 2)) ^ q * (1 - (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        ((2 * m : ℕ) : ZMod (p ^ 2)) ^ r := by
    rw [hk_eq, pow_add, pow_mul, h2m4, sub_one_pow_zmod_sq p q]
  have h4mk : (4 : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) ^ k =
      (-1 : ZMod (p ^ 2)) ^ (m / 2) * (4 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) := by
    by_cases hm4 : m % 4 = 1
    · rw [if_pos hm4] at hdual
      have hcast := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) hdual
      rw [ZMod.natCast_mod] at hcast
      push_cast at hcast
      have hev : (m / 2) % 2 = 0 := by omega
      rw [neg_one_pow_eq, if_pos hev]
      linear_combination hcast
    · rw [if_neg hm4] at hdual
      have hcast := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) hdual
      rw [ZMod.natCast_mod] at hcast
      push_cast at hcast
      obtain ⟨j, hj⟩ := hodd
      have hodd_half : (m / 2) % 2 ≠ 0 := by omega
      rw [neg_one_pow_eq, if_neg hodd_half]
      linear_combination hcast
  have h16_eq : (16 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ k =
      4 * (-1 : ZMod (p ^ 2)) ^ (m / 2 + q) *
        (4 + (r : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        ((2 * m : ℕ) : ZMod (p ^ 2)) ^ r := by
    have hmul : (4 : ZMod (p ^ 2)) * ((2 * m : ℕ) : ZMod (p ^ 2)) ^ k =
        (2 : ZMod (p ^ 2)) ^ k * ((4 : ZMod (p ^ 2)) * (m : ZMod (p ^ 2)) ^ k) := by
      rw [Nat.cast_mul, mul_pow]
      ring
    rw [h2mk, h4mk] at hmul
    have hsq_neg : ((-1 : ZMod (p ^ 2)) ^ (m / 2)) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul]
      norm_num
    have hkr : (k : ZMod (p ^ 2)) = 4 * (q : ZMod (p ^ 2)) + (r : ZMod (p ^ 2)) := by
      have := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) hk_eq
      push_cast at this
      exact this
    have hstep := congrArg (fun x : ZMod (p ^ 2) =>
      (-1 : ZMod (p ^ 2)) ^ (m / 2) * (4 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) * x) hmul
    have hlhs : (-1 : ZMod (p ^ 2)) ^ (m / 2) * (4 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        (4 * ((-1 : ZMod (p ^ 2)) ^ q * (1 - (q : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
          ((2 * m : ℕ) : ZMod (p ^ 2)) ^ r)) =
        4 * (-1 : ZMod (p ^ 2)) ^ (m / 2 + q) *
          (4 + (r : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
          ((2 * m : ℕ) : ZMod (p ^ 2)) ^ r := by
      rw [pow_add, hkr]
      linear_combination
        (-4 * (-1 : ZMod (p ^ 2)) ^ (m / 2) * (-1 : ZMod (p ^ 2)) ^ q *
          (4 * (q : ZMod (p ^ 2)) + (r : ZMod (p ^ 2))) * (q : ZMod (p ^ 2)) *
          ((2 * m : ℕ) : ZMod (p ^ 2)) ^ r) * hp2_zero
    have hrhs : (-1 : ZMod (p ^ 2)) ^ (m / 2) * (4 + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))) *
        ((2 : ZMod (p ^ 2)) ^ k *
          ((-1 : ZMod (p ^ 2)) ^ (m / 2) * (4 - (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2))))) =
        (16 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ k := by
      linear_combination
        (16 * (2 : ZMod (p ^ 2)) ^ k -
          (2 : ZMod (p ^ 2)) ^ k * (k : ZMod (p ^ 2)) ^ 2 * (p : ZMod (p ^ 2)) ^ 2) * hsq_neg -
        ((2 : ZMod (p ^ 2)) ^ k * (k : ZMod (p ^ 2)) ^ 2) * hp2_zero
    rw [hlhs, hrhs] at hstep
    exact hstep.symm
  by_cases hr1 : r = 1
  · rw [if_pos hr1]
    have h8 : (2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) *
        (2 : ZMod (p ^ 2)) ^ (k + 1))) =
        (2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) *
        ((-1 : ZMod (p ^ 2)) ^ (m / 2 + q) * (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) + 4)))) := by
      rw [hr1] at h16_eq
      simp only [pow_one, Nat.cast_one, one_mul, Nat.cast_mul, Nat.cast_ofNat] at h16_eq
      rw [pow_succ (2 : ZMod (p ^ 2)) k]
      linear_combination h16_eq
    have hzmod : (2 : ZMod (p ^ 2)) ^ (k + 1) =
        (-1 : ZMod (p ^ 2)) ^ (m / 2 + q) * (m : ZMod (p ^ 2)) * ((p : ZMod (p ^ 2)) + 4) :=
      cancel_two_zmod_sq hp_odd (cancel_two_zmod_sq hp_odd (cancel_two_zmod_sq hp_odd h8))
    set R1 : ℕ := m * (p + 4) with hR1_def
    have hR1_lt : R1 < p ^ 2 := by
      have hm2 : 1 ≤ m := by omega
      have h1 : m * (p + 4) < p * p := by
        have hmp : 2 * m < p := by
          have : m ≤ m ^ 4 := by
            calc m = m ^ 1 := (pow_one m).symm
              _ ≤ m ^ 4 := Nat.pow_le_pow_right hm2 (by decide)
          omega
        have hp5 : 5 < p := by
          have : 1 ≤ m ^ 4 := Nat.one_le_pow 4 m hm2
          omega
        nlinarith
      simpa [sq] using h1
    have hR1_odd : Odd R1 := by
      have hp4_odd : Odd (p + 4) := by obtain ⟨t, ht⟩ := hp_odd; exact ⟨t + 2, by omega⟩
      exact hodd.mul hp4_odd
    have h2k1_mod5 : 2 ^ (k + 1) % 5 = 4 := by
      have : k + 1 = 4 * q + 2 := by omega
      rw [this]
      exact two_pow_four_mul_add_two_mod5 q
    have h2k1_mod3 : 2 ^ (k + 1) % 3 = 1 := by
      have : k + 1 = 2 * (2 * q + 1) := by omega
      rw [this]
      exact two_pow_even_mod3 (2 * q + 1)
    have h2k1_even : Even (2 ^ (k + 1)) := ⟨2 ^ k, by rw [pow_succ]; ring⟩
    have hp2_mod3 : p ^ 2 % 3 = 1 := p_sq_mod3 m
    have hR1_mod3 : R1 % 3 = 0 := m_mul_p_add_four_mod3 m
    by_cases hsgn : (m / 2 + q) % 2 = 0
    · rw [if_pos hsgn]
      rw [neg_one_pow_eq, if_pos hsgn, one_mul] at hzmod
      have hcast_eq : ((2 ^ (k + 1) : ℕ) : ZMod (p ^ 2)) = (R1 : ZMod (p ^ 2)) := by
        simpa [R1, Nat.cast_pow, Nat.cast_mul, Nat.cast_add] using hzmod
      have hmod : 2 ^ (k + 1) % p ^ 2 = R1 := by
        have h := (ZMod.natCast_eq_natCast_iff' (2 ^ (k + 1)) R1 (p ^ 2)).mp hcast_eq
        rwa [Nat.mod_eq_of_lt hR1_lt] at h
      refine ⟨?_, hmod⟩
      set Q : ℕ := 2 ^ (k + 1) / p ^ 2
      have hdiv : 2 ^ (k + 1) = Q * p ^ 2 + R1 := by
        have hdm := Nat.div_add_mod (2 ^ (k + 1)) (p ^ 2)
        rw [hmod, mul_comm] at hdm
        exact hdm.symm
      have hQ_ne0 : Q ≠ 0 := by
        intro hQ0
        rw [hQ0, zero_mul, zero_add] at hdiv
        have hmdvd : m ∣ 2 ^ (k + 1) := ⟨p + 4, hdiv⟩
        have hcop : Nat.Coprime m (2 ^ (k + 1)) :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
            obtain ⟨j, hj⟩ := hodd; omega)).symm.pow_right (k + 1)
        have hm1 : m ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hmdvd)
        have := Nat.le_of_dvd (by decide) hm1
        omega
      have hQ_odd : Odd Q := by
        rcases Nat.even_or_odd Q with hQev | hQodd
        · exfalso
          obtain ⟨a, ha⟩ := h2k1_even
          obtain ⟨b, hb⟩ := hR1_odd
          obtain ⟨c, hc⟩ := hQev.mul_right (p ^ 2)
          omega
        · exact hQodd
      have hQ_ne1 : Q ≠ 1 := by
        intro hQ1
        rw [hQ1, one_mul] at hdiv
        have h5 : (p ^ 2 + R1) % 5 = 4 := by rw [← hdiv]; exact h2k1_mod5
        exact q_ne_one_add_mod5 m h5
      have hQ_mod3 : Q % 3 = 1 := by
        have h3 : (Q * p ^ 2 + R1) % 3 = 1 := by rw [← hdiv]; exact h2k1_mod3
        rw [Nat.add_mod, Nat.mul_mod, hp2_mod3, hR1_mod3] at h3
        omega
      have hQ7 : 7 ≤ Q := by
        obtain ⟨t, ht⟩ := hQ_odd
        omega
      have h2k1_gt : 6 * p ^ 2 < 2 ^ (k + 1) := by
        have hR1_pos : 0 < R1 := by positivity
        have h7p : 7 * p ^ 2 ≤ Q * p ^ 2 := Nat.mul_le_mul_right (p ^ 2) hQ7
        omega
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ, mul_comm]] at h2k1_gt
      omega
    · rw [if_neg hsgn]
      rw [neg_one_pow_eq, if_neg hsgn] at hzmod
      have hcast0 : ((2 ^ (k + 1) + R1 : ℕ) : ZMod (p ^ 2)) = 0 := by
        push_cast [R1]
        linear_combination hzmod
      have hdvd : p ^ 2 ∣ 2 ^ (k + 1) + R1 := (ZMod.natCast_eq_zero_iff _ _).mp hcast0
      have hmod0 : (2 ^ (k + 1) + R1) % p ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      refine ⟨?_, hmod0⟩
      obtain ⟨Q, hQ⟩ := hdvd
      have hQ_ne0 : Q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ
        have : 0 < R1 := by positivity
        omega
      have hQ_odd : Odd Q := by
        rcases Nat.even_or_odd Q with hQev | hQodd
        · exfalso
          obtain ⟨a, ha⟩ := h2k1_even
          obtain ⟨b, hb⟩ := hR1_odd
          obtain ⟨c, hc⟩ := hQev.mul_left (p ^ 2)
          omega
        · exact hQodd
      have hQ_ne1 : Q ≠ 1 := by
        intro hQ1
        rw [hQ1, mul_one] at hQ
        have h5 : (4 + R1) % 5 = p ^ 2 % 5 := by
          calc (4 + R1) % 5 = (2 ^ (k + 1) % 5 + R1 % 5) % 5 := by rw [h2k1_mod5, Nat.add_mod_mod]
            _ = (2 ^ (k + 1) + R1) % 5 := (Nat.add_mod _ _ _).symm
            _ = p ^ 2 % 5 := by rw [hQ]
        exact q_ne_one_sub_mod5 m h5
      have hQ_mod3 : Q % 3 = 1 := by
        have h3 : (p ^ 2 * Q) % 3 = 1 := by
          rw [← hQ, Nat.add_mod, h2k1_mod3, hR1_mod3]
        rw [Nat.mul_mod, hp2_mod3] at h3
        omega
      have hQ7 : 7 ≤ Q := by
        obtain ⟨t, ht⟩ := hQ_odd
        omega
      have h2k1_gt : 6 * p ^ 2 < 2 ^ (k + 1) := by
        have h7p : p ^ 2 * 7 ≤ p ^ 2 * Q := Nat.mul_le_mul_left (p ^ 2) hQ7
        linarith
      rw [show 2 ^ (k + 1) = 2 * 2 ^ k by rw [pow_succ, mul_comm]] at h2k1_gt
      omega
  · rw [if_neg hr1]
    have hr3 : r = 3 := by
      obtain ⟨j, hj⟩ := hk_odd
      omega
    have hk_sub : k = (k - 1) + 1 := by omega
    have h32 : (2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) *
        ((2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) * (2 : ZMod (p ^ 2)) ^ (k - 1))))) =
        (2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) *
        ((2 : ZMod (p ^ 2)) * ((2 : ZMod (p ^ 2)) *
        ((-1 : ZMod (p ^ 2)) ^ (m / 2 + q) * (m : ZMod (p ^ 2)) ^ 3 *
          (3 * (p : ZMod (p ^ 2)) + 4)))))) := by
      rw [hr3] at h16_eq
      push_cast at h16_eq ⊢
      have hkpow : (2 : ZMod (p ^ 2)) ^ k = 2 * (2 : ZMod (p ^ 2)) ^ (k - 1) := by
        conv_lhs => rw [hk_sub, pow_succ, mul_comm]
      rw [hkpow] at h16_eq
      linear_combination h16_eq
    have hzmod : (2 : ZMod (p ^ 2)) ^ (k - 1) =
        (-1 : ZMod (p ^ 2)) ^ (m / 2 + q) * (m : ZMod (p ^ 2)) ^ 3 *
          (3 * (p : ZMod (p ^ 2)) + 4) :=
      cancel_two_zmod_sq hp_odd (cancel_two_zmod_sq hp_odd (cancel_two_zmod_sq hp_odd
        (cancel_two_zmod_sq hp_odd (cancel_two_zmod_sq hp_odd h32))))
    set R3 : ℕ := m ^ 3 * (3 * p + 4) with hR3_def
    have h2R3_lt : 2 * R3 < p ^ 2 := two_mul_R3_lt m hm
    have hR3_lt : R3 < p ^ 2 := by omega
    by_cases hsgn : (m / 2 + q) % 2 = 0
    · rw [if_pos hsgn]
      rw [neg_one_pow_eq, if_pos hsgn, one_mul] at hzmod
      have hcast_eq : ((2 ^ (k - 1) : ℕ) : ZMod (p ^ 2)) = (R3 : ZMod (p ^ 2)) := by
        simpa [R3, Nat.cast_pow, Nat.cast_mul, Nat.cast_add, Nat.cast_ofNat] using hzmod
      have hmod : 2 ^ (k - 1) % p ^ 2 = R3 := by
        have h := (ZMod.natCast_eq_natCast_iff' (2 ^ (k - 1)) R3 (p ^ 2)).mp hcast_eq
        rwa [Nat.mod_eq_of_lt hR3_lt] at h
      refine ⟨?_, hmod⟩
      set Q : ℕ := 2 ^ (k - 1) / p ^ 2
      have hdiv : 2 ^ (k - 1) = Q * p ^ 2 + R3 := by
        have hdm := Nat.div_add_mod (2 ^ (k - 1)) (p ^ 2)
        rw [hmod, mul_comm] at hdm
        exact hdm.symm
      have hQ_ne0 : Q ≠ 0 := by
        intro hQ0
        rw [hQ0, zero_mul, zero_add] at hdiv
        have hmdvd : m ∣ 2 ^ (k - 1) := ⟨m ^ 2 * (3 * p + 4), by rw [hdiv, hR3_def]; ring⟩
        have hcop : Nat.Coprime m (2 ^ (k - 1)) :=
          ((Nat.Prime.coprime_iff_not_dvd Nat.prime_two).mpr (by
            obtain ⟨j, hj⟩ := hodd; omega)).symm.pow_right (k - 1)
        have hm1 : m ∣ 1 := hcop.dvd_of_dvd_mul_right (by simpa using hmdvd)
        have := Nat.le_of_dvd (by decide) hm1
        omega
      have h2k_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [hk_sub, pow_succ, mul_comm]
      have hR3_pos : 0 < R3 := by positivity
      have hQp : p ^ 2 ≤ Q * p ^ 2 := Nat.le_mul_of_pos_left (p ^ 2) (Nat.pos_of_ne_zero hQ_ne0)
      linarith
    · rw [if_neg hsgn]
      rw [neg_one_pow_eq, if_neg hsgn] at hzmod
      have hcast0 : ((2 ^ (k - 1) + R3 : ℕ) : ZMod (p ^ 2)) = 0 := by
        push_cast [R3]
        linear_combination hzmod
      have hdvd : p ^ 2 ∣ 2 ^ (k - 1) + R3 := (ZMod.natCast_eq_zero_iff _ _).mp hcast0
      have hmod0 : (2 ^ (k - 1) + R3) % p ^ 2 = 0 := Nat.mod_eq_zero_of_dvd hdvd
      refine ⟨?_, hmod0⟩
      obtain ⟨Q, hQ⟩ := hdvd
      have hQ_ne0 : Q ≠ 0 := by
        intro h0
        rw [h0, mul_zero] at hQ
        have hpos : 0 < 2 ^ (k - 1) + R3 := by positivity
        rw [hQ] at hpos
        exact Nat.lt_irrefl 0 hpos
      have h2k_eq : 2 ^ k = 2 * 2 ^ (k - 1) := by
        conv_lhs => rw [hk_sub, pow_succ, mul_comm]
      have hQp : p ^ 2 ≤ p ^ 2 * Q := Nat.le_mul_of_pos_right (p ^ 2) (Nat.pos_of_ne_zero hQ_ne0)
      linarith

end OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3

theorem OMA.solution : OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1.H3 :=
  OMA.P_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1_H3.h3_main
