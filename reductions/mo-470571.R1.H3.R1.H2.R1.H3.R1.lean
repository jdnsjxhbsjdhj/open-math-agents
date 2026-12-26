import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-470571.R1.H3.R1.H2.R1.H3:
-- Splits the singly-even prime Wieferich regime p = (2*m)^4 + 1 (m odd > 10000) into:
-- H1: extended bounded odd range 10000 < m <= 30000 (covering 20000 < n <= 60000),
-- H2: cyclotomic and 512-adic/3-adic cofactor obstruction (Phi_{8k}(2) < 241 * p^2),
-- H3: base-m Fermat-quotient dual obstruction (m^(4k) + k * p != 1 mod p^2),
-- H4: sharpened singly-even open core with exact order ord_p(2) = 8*k (k odd > 1, k | m^4),
--     cyclotomic lower bound 241 * p^2 <= Phi_{8k}(2), dual base-m congruence
--     m^(4k) + k * p = 1 (mod p^2), and cyclotomic target p^2 not dividing Phi_{8k}(2).

namespace OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1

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

private lemma not_dvd_prod_of_forall {p : ℕ} (hp : p.Prime) {α : Type*} (s : Finset α)
    (f : α → ℤ) (h : ∀ x ∈ s, ¬ ((p : ℤ) ∣ f x)) :
    ¬ ((p : ℤ) ∣ ∏ x ∈ s, f x) := by
  classical
  have hpZ : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.prod_empty]
    intro hd
    exact hpZ.not_isUnit (isUnit_of_dvd_one hd)
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    intro hd
    rcases hpZ.dvd_or_dvd hd with h1 | h2
    · exact h a (Finset.mem_insert_self a s) h1
    · exact ih (fun x hx => h x (Finset.mem_insert_of_mem hx)) h2

private lemma struct_of_dvd (m : ℕ) (hm1 : 1 < m) (hodd : Odd m)
    (hp : ((2 * m) ^ 4 + 1).Prime)
    (hdvd : ((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ ((2 * m) ^ 4 / 4) + 1) :
    let p : ℕ := (2 * m) ^ 4 + 1
    let k : ℕ := orderOf (2 : ZMod p) / 8
    Odd k ∧ 1 < k ∧ k ∣ m ^ 4 ∧ orderOf (2 : ZMod p) = 8 * k ∧
      (((p ^ 2 : ℕ) : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ)) := by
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
  have hk_gt1 : 1 < k := by
    by_contra hle
    have hk1 : k = 1 := by omega
    have hpow8 : (2 : ZMod p) ^ 8 = 1 := by
      have hord1 : (2 : ZMod p) ^ d = 1 := pow_orderOf_eq_one (2 : ZMod p)
      rwa [hd_eq, hk1] at hord1
    have hcast : ((2 ^ 8 - 1 : ℕ) : ZMod p) = 0 := by
      rw [Nat.cast_sub (by decide : 1 ≤ 2 ^ 8), Nat.cast_pow, Nat.cast_ofNat, Nat.cast_one,
        hpow8, sub_self]
    have hd255 : p ∣ 2 ^ 8 - 1 := (ZMod.natCast_eq_zero_iff _ p).mp hcast
    have hle255 : p ≤ 255 := Nat.le_of_dvd (by decide) hd255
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
  have hdvdZ_8k : ((p ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (8 * k) - 1 := by
    have hmul : (2 : ℤ) ^ (8 * k) - 1 = ((2 : ℤ) ^ (4 * k) + 1) * ((2 : ℤ) ^ (4 * k) - 1) := by
      have : (2 : ℤ) ^ (8 * k) = ((2 : ℤ) ^ (4 * k)) ^ 2 := by
        rw [← pow_mul, show 4 * k * 2 = 8 * k by ring]
      rw [this]
      ring
    rw [hmul]
    exact dvd_mul_of_dvd_left hdvdZ_4k _
  have hprod :
      ∏ s ∈ (8 * k).divisors, Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic s ℤ) =
        (2 : ℤ) ^ (8 * k) - 1 := by
    have hpoly := Polynomial.prod_cyclotomic_eq_X_pow_sub_one (by omega : 0 < 8 * k) ℤ
    have hev := congrArg (Polynomial.eval (2 : ℤ)) hpoly
    simpa [Polynomial.eval_prod] using hev
  have hmem : 8 * k ∈ (8 * k).divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
  have hsplit :
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) *
        ∏ s ∈ (8 * k).divisors.erase (8 * k),
          Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic s ℤ) = (2 : ℤ) ^ (8 * k) - 1 := by
    rw [Finset.mul_prod_erase (8 * k).divisors
      (fun s => Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic s ℤ)) hmem, hprod]
  have hnd_rest :
      ¬ ((p : ℤ) ∣ ∏ s ∈ (8 * k).divisors.erase (8 * k),
        Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic s ℤ)) := by
    apply not_dvd_prod_of_forall hp
    intro s hs
    rw [Finset.mem_erase, Nat.mem_divisors] at hs
    obtain ⟨hne, hsdvd, _⟩ := hs
    have hs_pos : 0 < s := Nat.pos_of_dvd_of_pos hsdvd (by omega)
    have hs_lt : s < 8 * k := lt_of_le_of_ne (Nat.le_of_dvd (by omega) hsdvd) hne
    intro hps
    have hpoly_s := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hs_pos ℤ
    have hmem_s : s ∈ s.divisors := Nat.mem_divisors.mpr ⟨dvd_refl _, by omega⟩
    have hdvd_poly : Polynomial.cyclotomic s ℤ ∣ Polynomial.X ^ s - 1 := by
      rw [← hpoly_s]
      exact Finset.dvd_prod_of_mem _ hmem_s
    have hdvd_eval : Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic s ℤ) ∣ (2 : ℤ) ^ s - 1 := by
      have := map_dvd (Polynomial.evalRingHom (2 : ℤ)) hdvd_poly
      simpa using this
    have hp_sub : (p : ℤ) ∣ (2 : ℤ) ^ s - 1 := dvd_trans hps hdvd_eval
    have h0 : (((2 : ℤ) ^ s - 1 : ℤ) : ZMod p) = 0 :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ p).mpr hp_sub
    push_cast at h0
    have hpow1 : (2 : ZMod p) ^ s = 1 := sub_eq_zero.mp h0
    have hds : d ∣ s := orderOf_dvd_of_pow_eq_one hpow1
    have hle : d ≤ s := Nat.le_of_dvd hs_pos hds
    omega
  have hphi_dvd : ((p ^ 2 : ℕ) : ℤ) ∣ Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) := by
    rw [← hsplit] at hdvdZ_8k
    exact int_sq_dvd_of_mul hp hnd_rest hdvdZ_8k
  exact ⟨hk_odd, hk_gt1, hk_dvd, hd_eq, hphi_dvd⟩

/-- Extended bounded singly-even range: no prime p = (2*m)^4 + 1 with odd m in 10000 < m <= 30000
    satisfies p^2 | 2^((2*m)^4 / 4) + 1. -/
def H1 : Prop :=
  ∀ m : ℕ, 10000 < m → m ≤ 30000 → Odd m → ((2 * m) ^ 4 + 1).Prime →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ ((2 * m) ^ 4 / 4) + 1)

/-- Cyclotomic and 512-adic/3-adic cofactor obstruction: for odd m > 1 with p = (2*m)^4 + 1 prime
    and k = ord_p(2) / 8, if Phi_{8k}(2) < 241 * p^2 then p^2 does not divide 2^((2*m)^4 / 4) + 1. -/
def H2 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ((2 * m) ^ 4 + 1).Prime →
    Polynomial.eval (2 : ℤ)
        (Polynomial.cyclotomic (8 * (orderOf (2 : ZMod ((2 * m) ^ 4 + 1)) / 8)) ℤ) <
      241 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ ((2 * m) ^ 4 / 4) + 1)

/-- Base-m Fermat-quotient dual obstruction: for odd m > 1 with p = (2*m)^4 + 1 prime and
    k = ord_p(2) / 8, p^2 | 2^((2*m)^4 / 4) + 1 forces m^(4*k) + k * p = 1 (mod p^2). -/
def H3 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ((2 * m) ^ 4 + 1).Prime →
    (m ^ (4 * (orderOf (2 : ZMod ((2 * m) ^ 4 + 1)) / 8)) +
      (orderOf (2 : ZMod ((2 * m) ^ 4 + 1)) / 8) * ((2 * m) ^ 4 + 1)) %
        ((2 * m) ^ 4 + 1) ^ 2 ≠ 1 →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ ((2 * m) ^ 4 / 4) + 1)

/-- Sharpened singly-even open core: odd m > 30000 with p = (2*m)^4 + 1 prime,
    exact order ord_p(2) = 8*k (k odd, 1 < k, k | m^4), cyclotomic bound
    241 * p^2 <= Phi_{8k}(2), and base-m dual congruence m^(4*k) + k*p = 1 (mod p^2). -/
def H4 : Prop :=
  ∀ m k : ℕ, 30000 < m → Odd m → ((2 * m) ^ 4 + 1).Prime →
    Odd k → 1 < k → k ∣ m ^ 4 →
    orderOf (2 : ZMod ((2 * m) ^ 4 + 1)) = 8 * k →
    241 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ≤
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) →
    (m ^ (4 * k) + k * ((2 * m) ^ 4 + 1)) % ((2 * m) ^ 4 + 1) ^ 2 = 1 →
    ¬ (((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ∣
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_470571_R1_H3_R1_H2_R1.H3 := by
  intro h1 h2 h3 h4 m hm hodd hp _hord hdvd
  by_cases hle : m ≤ 30000
  · exact h1 m hm hle hodd hp hdvd
  · have hgt : 30000 < m := Nat.lt_of_not_le hle
    have hm1 : 1 < m := by omega
    set p : ℕ := (2 * m) ^ 4 + 1 with hp_def
    set k : ℕ := orderOf (2 : ZMod p) / 8 with hk_def
    obtain ⟨hk_odd, hk_gt1, hk_dvd, hord_eq, hphi_dvd⟩ := struct_of_dvd m hm1 hodd hp hdvd
    by_cases hphi :
        Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) <
          241 * ((p ^ 2 : ℕ) : ℤ)
    · exact h2 m hm1 hodd hp hphi hdvd
    · have hphi_ge :
          241 * ((p ^ 2 : ℕ) : ℤ) ≤
            Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) := not_lt.mp hphi
      by_cases hdual : (m ^ (4 * k) + k * p) % p ^ 2 = 1
      · exact h4 m k hgt hodd hp hk_odd hk_gt1 hk_dvd hord_eq hphi_ge hdual hphi_dvd
      · exact h3 m hm1 hodd hp hdual hdvd

end OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1
