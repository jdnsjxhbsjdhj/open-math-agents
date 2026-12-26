import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-470571.R1.H3.R1.H2.R1.H3.R1.H4:
-- Splits the singly-even prime Wieferich core p = (2*m)^4 + 1 (odd m > 30000) into:
-- H1: extended bounded odd range 30000 < m <= 50000 (covering 60000 < n <= 100000),
-- H2: sharp 7680-adic and cyclotomic cofactor obstruction (Phi_{8k}(2) < 35569 * p^2),
-- H3: 16th-power reciprocity law m^(m^4) = (-1)^((m-1)/2) (mod p) for p = (2*m)^4 + 1 prime,
-- H4: sharpened singly-even open core with m > 50000, 38 <= phi(k), 41 <= k,
--     35569 * p^2 <= Phi_{8k}(2), exact order ord_p(m) in {k, 2*k}, and quarter-exponent
--     mod-p^2 dual congruence 4*m^k = +/- (4 - k*p) (mod p^2).

namespace OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1

private lemma eval_cyclotomic_eight_eq_two (k : ℕ) :
    Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) =
      Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ) := by
  have h1 : Polynomial.expand ℤ 2 (Polynomial.cyclotomic (4 * k) ℤ) =
      Polynomial.cyclotomic (8 * k) ℤ := by
    have := Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two
      (⟨2 * k, by ring⟩ : 2 ∣ 4 * k) ℤ
    simpa [show 4 * k * 2 = 8 * k by ring] using this
  have h2 : Polynomial.expand ℤ 2 (Polynomial.cyclotomic (2 * k) ℤ) =
      Polynomial.cyclotomic (4 * k) ℤ := by
    have := Polynomial.cyclotomic_expand_eq_cyclotomic Nat.prime_two
      (⟨k, by ring⟩ : 2 ∣ 2 * k) ℤ
    simpa [show 2 * k * 2 = 4 * k by ring] using this
  rw [← h1, Polynomial.expand_eval, ← h2, Polynomial.expand_eval]
  norm_num

private lemma prod_cyclotomic_two_mul_eval (k : ℕ) (hk : Odd k) (x : ℤ) (hx : x ≠ 1) (hx' : x ≠ -1) :
    ∏ d ∈ k.divisors, Polynomial.eval x (Polynomial.cyclotomic (2 * d) ℤ) = x ^ k + 1 := by
  have hkpos : 0 < k := by obtain ⟨j, rfl⟩ := hk; omega
  have h2k : 0 < 2 * k := by omega
  have hdiv_mul : (2 * k).divisors =
      k.divisors ∪ k.divisors.image (fun d => 2 * d) := by
    ext s
    simp only [Nat.mem_divisors, Finset.mem_union, Finset.mem_image]
    constructor
    · rintro ⟨hs, _⟩
      by_cases h2s : 2 ∣ s
      · right
        obtain ⟨d, rfl⟩ := h2s
        exact ⟨d, ⟨(Nat.mul_dvd_mul_iff_left (by decide : 0 < 2)).mp hs, by omega⟩, rfl⟩
      · left
        have hcop_s : Nat.Coprime s 2 := by
          rw [Nat.coprime_comm, Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
          exact h2s
        exact ⟨hcop_s.dvd_of_dvd_mul_left hs, by omega⟩
    · rintro (⟨hdk, _⟩ | ⟨d, ⟨hdk, _⟩, rfl⟩)
      · exact ⟨dvd_mul_of_dvd_right hdk 2, by omega⟩
      · exact ⟨Nat.mul_dvd_mul_left 2 hdk, by omega⟩
  have hdisj : Disjoint k.divisors (k.divisors.image (fun d => 2 * d)) := by
    rw [Finset.disjoint_left]
    intro s hs1 hs2
    rw [Nat.mem_divisors] at hs1
    rw [Finset.mem_image] at hs2
    obtain ⟨d, _, rfl⟩ := hs2
    have h2k' : 2 ∣ k := dvd_trans ⟨d, rfl⟩ hs1.1
    obtain ⟨j, rfl⟩ := hk
    omega
  have hprod_2k :
      ∏ s ∈ (2 * k).divisors, Polynomial.eval x (Polynomial.cyclotomic s ℤ) = x ^ (2 * k) - 1 := by
    have hp := Polynomial.prod_cyclotomic_eq_X_pow_sub_one h2k ℤ
    simpa [Polynomial.eval_prod] using congrArg (Polynomial.eval x) hp
  have hprod_k :
      ∏ s ∈ k.divisors, Polynomial.eval x (Polynomial.cyclotomic s ℤ) = x ^ k - 1 := by
    have hp := Polynomial.prod_cyclotomic_eq_X_pow_sub_one hkpos ℤ
    simpa [Polynomial.eval_prod] using congrArg (Polynomial.eval x) hp
  rw [hdiv_mul, Finset.prod_union hdisj, hprod_k,
    Finset.prod_image (fun a _ b _ hab => by omega)] at hprod_2k
  have hx1 : x ^ k - 1 ≠ 0 := by
    intro h0
    have hxk : x ^ k = 1 := sub_eq_zero.mp h0
    have hsq : (x ^ 2) ^ k = 1 := by rw [← pow_mul, mul_comm, pow_mul, hxk, one_pow]
    have hx2 : x ^ 2 = 1 := by
      by_contra hne
      have hnn : 0 ≤ x ^ 2 := sq_nonneg x
      have hge : x ^ 2 = 0 ∨ 2 ≤ x ^ 2 := by omega
      rcases hge with hzero | h2
      · rw [hzero, zero_pow (by omega)] at hsq; omega
      · have hlt : 1 < (x ^ 2) ^ k := one_lt_pow₀ (by omega) (by omega)
        omega
    have : (x - 1) * (x + 1) = 0 := by nlinarith
    rcases mul_eq_zero.mp this with h | h <;> omega
  have hfac : x ^ (2 * k) - 1 = (x ^ k - 1) * (x ^ k + 1) := by
    rw [show x ^ (2 * k) = (x ^ k) ^ 2 by rw [← pow_mul, mul_comm]]
    ring
  rw [hfac] at hprod_2k
  exact mul_left_cancel₀ hx1 hprod_2k

private lemma eval_cyclotomic_eight_dvd_pow_add_one (k : ℕ) (hk : Odd k) :
    Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 := by
  rw [eval_cyclotomic_eight_eq_two]
  have hkpos : 0 < k := by
    obtain ⟨j, rfl⟩ := hk
    omega
  have hprod := prod_cyclotomic_two_mul_eval k hk 16 (by decide) (by decide)
  have hmem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩
  have hdvd : Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ) ∣ (16 : ℤ) ^ k + 1 := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ hmem
  have h16 : (16 : ℤ) ^ k = (2 : ℤ) ^ (4 * k) := by
    rw [show (16 : ℤ) = (2 : ℤ) ^ 4 by norm_num, ← pow_mul]
  rwa [h16] at hdvd

private lemma eval_cyclotomic_eight_lt_pow_totient (k : ℕ) (hk : Odd k) (hk1 : 1 < k) :
    Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) < 17 ^ k.totient := by
  rw [eval_cyclotomic_eight_eq_two]
  have hcop : Nat.Coprime 2 k := by
    rw [Nat.Prime.coprime_iff_not_dvd Nat.prime_two]
    intro h2
    obtain ⟨j, rfl⟩ := hk
    omega
  have htot : (2 * k).totient = k.totient := by
    rw [Nat.totient_mul hcop, Nat.totient_prime Nat.prime_two]
    omega
  have hreal := Polynomial.cyclotomic_eval_lt_add_one_pow_totient
    (n := 2 * k) (q := (16 : ℝ)) (by omega) (by norm_num)
  rw [htot] at hreal
  have hcast : ((Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ) : ℤ) : ℝ) =
      Polynomial.eval (16 : ℝ) (Polynomial.cyclotomic (2 * k) ℝ) := by
    have := Polynomial.cyclotomic.eval_apply (16 : ℤ) (2 * k) (Int.castRingHom ℝ)
    simpa using this.symm
  have hltR : ((Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ) : ℤ) : ℝ) <
      (((17 : ℤ) ^ k.totient : ℤ) : ℝ) := by
    rw [hcast]
    simpa [show (16 : ℝ) + 1 = 17 by norm_num] using hreal
  exact_mod_cast hltR

private lemma totient_ge_38_and_k_ge_41 (m k : ℕ) (hm : 50000 < m) (hk : Odd k) (hk1 : 1 < k)
    (hphi_ge : 35569 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ≤
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ)) :
    38 ≤ k.totient ∧ 41 ≤ k := by
  have hlt := eval_cyclotomic_eight_lt_pow_totient k hk hk1
  have hm_ge : (50001 : ℤ) ≤ (m : ℤ) := by omega
  have hp_ge : (16 * 50001 ^ 4 + 1 : ℤ) ≤ ((2 * m) ^ 4 + 1 : ℕ) := by
    have : 50001 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left (by omega) 4
    have h4 : (2 * m) ^ 4 = 16 * m ^ 4 := by ring
    omega
  have hpow_gt : (17 : ℤ) ^ 36 < (17 : ℤ) ^ k.totient := by
    have hsq : ((16 * 50001 ^ 4 + 1 : ℤ)) ^ 2 ≤ ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) := by
      have h1 : (0 : ℤ) ≤ 16 * 50001 ^ 4 + 1 := by norm_num
      have h2 : ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) = (((2 * m) ^ 4 + 1 : ℕ) : ℤ) ^ 2 := by
        push_cast; rfl
      rw [h2]
      nlinarith
    have hnum : (17 : ℤ) ^ 36 < 35569 * (16 * 50001 ^ 4 + 1 : ℤ) ^ 2 := by norm_num
    linarith
  have htot_gt36 : 36 < k.totient := by
    by_contra hle
    have hle' : k.totient ≤ 36 := not_lt.mp hle
    have hpow_le : (17 : ℤ) ^ k.totient ≤ (17 : ℤ) ^ 36 :=
      pow_le_pow_right₀ (by norm_num) hle'
    linarith
  have hk2 : 2 < k := by obtain ⟨j, rfl⟩ := hk; omega
  have htot_even : Even k.totient := Nat.totient_even hk2
  have htot_ge38 : 38 ≤ k.totient := by
    obtain ⟨r, hr⟩ := htot_even
    omega
  have hk_ge41 : 41 ≤ k := by
    have hlt_k : k.totient < k := Nat.totient_lt k hk1
    by_contra hlt41
    have h39 : k = 39 := by
      obtain ⟨j, hj⟩ := hk
      omega
    rw [h39] at htot_ge38
    have h39_tot : Nat.totient 39 = 24 := by decide
    omega
  exact ⟨htot_ge38, hk_ge41⟩

private lemma dual_quarter_congruence (m k : ℕ) (hm1 : 1 < m) (hodd : Odd m)
    (hp : ((2 * m) ^ 4 + 1).Prime) (hk_odd : Odd k) (hk_gt1 : 1 < k) (hk_dvd : k ∣ m ^ 4)
    (hord2 : orderOf (2 : ZMod ((2 * m) ^ 4 + 1)) = 8 * k)
    (hdual : (m ^ (4 * k) + k * ((2 * m) ^ 4 + 1)) % ((2 * m) ^ 4 + 1) ^ 2 = 1)
    (hrec : (m : ZMod ((2 * m) ^ 4 + 1)) ^ (m ^ 4) = if m % 4 = 1 then 1 else -1) :
    if m % 4 = 1 then
      orderOf (m : ZMod ((2 * m) ^ 4 + 1)) = k ∧
        (4 * m ^ k + k * ((2 * m) ^ 4 + 1)) % ((2 * m) ^ 4 + 1) ^ 2 = 4
    else
      orderOf (m : ZMod ((2 * m) ^ 4 + 1)) = 2 * k ∧
        (4 * m ^ k + 4) % ((2 * m) ^ 4 + 1) ^ 2 = k * ((2 * m) ^ 4 + 1) := by
  set p : ℕ := (2 * m) ^ 4 + 1 with hp_def
  have : Fact p.Prime := ⟨hp⟩
  have hp_gt : 256 < p := by
    have hm3 : 3 ≤ m := by obtain ⟨j, hj⟩ := hodd; omega
    have h1 : 3 ^ 4 ≤ m ^ 4 := Nat.pow_le_pow_left hm3 4
    have h2 : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
    omega
  have hk_lt_p : k < p := by
    have hm4_pos : 0 < m ^ 4 := by positivity
    have h1 : k ≤ m ^ 4 := Nat.le_of_dvd hm4_pos hk_dvd
    have h2 : p = 16 * m ^ 4 + 1 := by simp only [p]; ring
    omega
  have hm4k_mod_p2 : ((m : ZMod (p ^ 2)) ^ (4 * k)) + (k : ZMod (p ^ 2)) * (p : ZMod (p ^ 2)) = 1 := by
    have hcast := congrArg (fun x : ℕ => (x : ZMod (p ^ 2))) hdual
    rw [ZMod.natCast_mod] at hcast
    simpa [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_one] using hcast
  have hm4k_mod_p : (m : ZMod p) ^ (4 * k) = 1 := by
    have hdiv : (m ^ (4 * k) + k * p) % p = 1 := by
      have h1 : (m ^ (4 * k) + k * p) % p = ((m ^ (4 * k) + k * p) % p ^ 2) % p := by
        rw [Nat.mod_mod_of_dvd _ (dvd_pow_self p (by decide))]
      rw [h1, hdual, Nat.mod_eq_of_lt (by omega : 1 < p)]
    have hcast := congrArg (fun x : ℕ => (x : ZMod p)) hdiv
    rw [ZMod.natCast_mod] at hcast
    simp only [Nat.cast_add, Nat.cast_pow, Nat.cast_mul, ZMod.natCast_self, mul_zero, add_zero,
      Nat.cast_one] at hcast
    exact hcast
  obtain ⟨u, hu⟩ := hk_dvd
  have hu_odd : Odd u := by
    have hm4_odd : Odd (m ^ 4) := hodd.pow
    rcases Nat.even_or_odd u with ⟨j, rfl⟩ | h
    · exfalso
      obtain ⟨r, hr⟩ := hm4_odd
      have : 2 ∣ m ^ 4 := ⟨k * j, by rw [hu]; ring⟩
      omega
    · exact h
  have hmk_sq : ((m : ZMod p) ^ k) ^ 2 = 1 := by
    have h4 : (((m : ZMod p) ^ k) ^ 2) ^ 2 = 1 := by
      rw [← pow_mul, ← pow_mul]
      simpa [show k * (2 * 2) = 4 * k by ring] using hm4k_mod_p
    have hfac : (((m : ZMod p) ^ k) ^ 2 - 1) * (((m : ZMod p) ^ k) ^ 2 + 1) = 0 := by
      linear_combination h4
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact sub_eq_zero.mp h1
    · exfalso
      have hneg : ((m : ZMod p) ^ k) ^ 2 = -1 := by linear_combination h2
      have hpow_u : (((m : ZMod p) ^ k) ^ u) ^ 2 = -1 := by
        rw [← pow_mul, mul_comm u 2, pow_mul, hneg, hu_odd.neg_one_pow]
      have hm4_eq : ((m : ZMod p) ^ k) ^ u = (m : ZMod p) ^ (m ^ 4) := by
        rw [← pow_mul, ← hu]
      rw [hm4_eq, hrec] at hpow_u
      split_ifs at hpow_u
      · norm_num at hpow_u
        have h2z : ((2 : ℕ) : ZMod p) = 0 := by
          have : (1 : ZMod p) + 1 = 0 := by linear_combination hpow_u
          simpa [one_add_one_eq_two] using this
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
        have := Nat.le_of_dvd (by decide) hd
        omega
      · norm_num at hpow_u
        have h2z : ((2 : ℕ) : ZMod p) = 0 := by
          have : (1 : ZMod p) + 1 = 0 := by linear_combination hpow_u
          simpa [one_add_one_eq_two] using this
        have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2z
        have := Nat.le_of_dvd (by decide) hd
        omega
  have hmk_val : (m : ZMod p) ^ k = if m % 4 = 1 then 1 else -1 := by
    have hfac : ((m : ZMod p) ^ k - 1) * ((m : ZMod p) ^ k + 1) = 0 := by
      linear_combination hmk_sq
    have hm4_eq : ((m : ZMod p) ^ k) ^ u = (m : ZMod p) ^ (m ^ 4) := by
      rw [← pow_mul, ← hu]
    rcases mul_eq_zero.mp hfac with h1 | h2
    · have hmk1 : (m : ZMod p) ^ k = 1 := sub_eq_zero.mp h1
      rw [hmk1, one_pow] at hm4_eq
      exact hmk1.trans (hm4_eq.trans hrec)
    · have hmkn : (m : ZMod p) ^ k = -1 := by linear_combination h2
      rw [hmkn, hu_odd.neg_one_pow] at hm4_eq
      exact hmkn.trans (hm4_eq.trans hrec)
  have hk_dvd_ordm : k ∣ orderOf (m : ZMod p) := by
    set dm := orderOf (m : ZMod p)
    have h2m8 : (2 * (m : ZMod p)) ^ 8 = 1 := by
      have h2m4 : (2 * (m : ZMod p)) ^ 4 = -1 := by
        have hp0 : (((2 * m) ^ 4 + 1 : ℕ) : ZMod p) = 0 := ZMod.natCast_self p
        push_cast at hp0
        linear_combination hp0
      rw [show (8 : ℕ) = 4 * 2 by rfl, pow_mul, h2m4]
      norm_num
    have hpow2 : (2 : ZMod p) ^ (8 * dm) = 1 := by
      have h1 : (2 * (m : ZMod p)) ^ (8 * dm) = 1 := by
        rw [pow_mul, h2m8, one_pow]
      have h2 : (m : ZMod p) ^ (8 * dm) = 1 := by
        rw [mul_comm, pow_mul, pow_orderOf_eq_one, one_pow]
      rw [mul_pow, h2, mul_one] at h1
      exact h1
    have h8k : 8 * k ∣ 8 * dm := by
      rw [← hord2]
      exact orderOf_dvd_of_pow_eq_one hpow2
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 8)).mp h8k
  split_ifs with hm4
  · have hmk1 : (m : ZMod p) ^ k = 1 := by simpa [hm4] using hmk_val
    have hordm : orderOf (m : ZMod p) = k :=
      Nat.dvd_antisymm (orderOf_dvd_of_pow_eq_one hmk1) hk_dvd_ordm
    have hp_dvd_sub : (p : ℤ) ∣ (m : ℤ) ^ k - 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hmk1, sub_self]
    obtain ⟨t, ht⟩ := hp_dvd_sub
    have hmkZ : (m : ℤ) ^ k = 1 + (p : ℤ) * t := by linarith
    have hm4kZ : (m : ℤ) ^ (4 * k) = 1 + 4 * (p : ℤ) * t +
        (p : ℤ) ^ 2 * (6 * t ^ 2 + 4 * (p : ℤ) * t ^ 3 + (p : ℤ) ^ 2 * t ^ 4) := by
      rw [show (m : ℤ) ^ (4 * k) = ((m : ℤ) ^ k) ^ 4 by rw [← pow_mul, mul_comm], hmkZ]
      ring
    have hp2_dvd_4k : ((p ^ 2 : ℕ) : ℤ) ∣ (m : ℤ) ^ (4 * k) + (k : ℤ) * (p : ℤ) - 1 := by
      have hge : 1 ≤ m ^ (4 * k) + k * p := by
        have : 1 ≤ m ^ (4 * k) := Nat.one_le_pow _ _ (by omega)
        omega
      have hnat : p ^ 2 ∣ m ^ (4 * k) + k * p - 1 := by
        have hdiv := Nat.div_add_mod (m ^ (4 * k) + k * p) (p ^ 2)
        rw [hdual] at hdiv
        exact ⟨(m ^ (4 * k) + k * p) / p ^ 2, by omega⟩
      have hcast : ((p ^ 2 : ℕ) : ℤ) ∣ ((m ^ (4 * k) + k * p - 1 : ℕ) : ℤ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_one] at hcast
      exact hcast
    have hp2_dvd_lin : (p : ℤ) ^ 2 ∣ (p : ℤ) * (4 * t + (k : ℤ)) := by
      have heq : (p : ℤ) * (4 * t + (k : ℤ)) =
          ((m : ℤ) ^ (4 * k) + (k : ℤ) * (p : ℤ) - 1) -
            (p : ℤ) ^ 2 * (6 * t ^ 2 + 4 * (p : ℤ) * t ^ 3 + (p : ℤ) ^ 2 * t ^ 4) := by
        rw [hm4kZ]; ring
      rw [heq]
      have h1 : (p : ℤ) ^ 2 ∣ (m : ℤ) ^ (4 * k) + (k : ℤ) * (p : ℤ) - 1 := by
        simpa [Nat.cast_pow] using hp2_dvd_4k
      exact dvd_sub h1 (dvd_mul_right _ _)
    have hp2_dvd_target : ((p ^ 2 : ℕ) : ℤ) ∣ 4 * (m : ℤ) ^ k + (k : ℤ) * (p : ℤ) - 4 := by
      have heq : 4 * (m : ℤ) ^ k + (k : ℤ) * (p : ℤ) - 4 = (p : ℤ) * (4 * t + (k : ℤ)) := by
        rw [hmkZ]; ring
      rw [heq]
      simpa [Nat.cast_pow] using hp2_dvd_lin
    have hmod4 : (4 * m ^ k + k * p) % p ^ 2 = 4 := by
      have hge4 : 4 ≤ 4 * m ^ k + k * p := by
        have : 1 ≤ m ^ k := Nat.one_le_pow _ _ (by omega)
        omega
      have hnat : p ^ 2 ∣ 4 * m ^ k + k * p - 4 := by
        have hcast : ((p ^ 2 : ℕ) : ℤ) ∣ ((4 * m ^ k + k * p - 4 : ℕ) : ℤ) := by
          rw [Nat.cast_sub hge4]
          push_cast
          exact hp2_dvd_target
        exact_mod_cast hcast
      obtain ⟨q, hq⟩ := hnat
      have heq : 4 * m ^ k + k * p = p ^ 2 * q + 4 := by omega
      have h4lt : 4 < p ^ 2 := by
        have := Nat.mul_le_mul hp_gt.le hp_gt.le
        rw [sq]; omega
      rw [heq, Nat.mul_add_mod, Nat.mod_eq_of_lt h4lt]
    exact ⟨hordm, hmod4⟩
  · have hmkn : (m : ZMod p) ^ k = -1 := by simpa [hm4] using hmk_val
    have h2z : (2 : ZMod p) ≠ 0 := by
      intro h
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by simpa using h)
      have := Nat.le_of_dvd (by decide) hd
      omega
    have hord_dvd_2k : orderOf (m : ZMod p) ∣ 2 * k := by
      apply orderOf_dvd_of_pow_eq_one
      rw [mul_comm, pow_mul, hmkn]
      norm_num
    have hord_ndvd_k : ¬ (orderOf (m : ZMod p) ∣ k) := by
      intro hd
      have h1 : (m : ZMod p) ^ k = 1 := orderOf_dvd_iff_pow_eq_one.mp hd
      rw [hmkn] at h1
      have : (2 : ZMod p) = 0 := by
        have : (1 : ZMod p) + 1 = 0 := by linear_combination -h1
        simpa [one_add_one_eq_two] using this
      exact h2z this
    have hordm : orderOf (m : ZMod p) = 2 * k := by
      obtain ⟨w, hw⟩ := hk_dvd_ordm
      have hw_dvd : w ∣ 2 := by
        rw [hw, mul_comm 2 k] at hord_dvd_2k
        exact (Nat.mul_dvd_mul_iff_left (by omega : 0 < k)).mp hord_dvd_2k
      have hw_ne1 : w ≠ 1 := by
        intro hw1
        apply hord_ndvd_k
        rw [hw, hw1, mul_one]
      have hw2 : w = 2 := by
        rcases (Nat.dvd_prime Nat.prime_two).mp hw_dvd with h1 | h2
        · exact absurd h1 hw_ne1
        · exact h2
      rw [hw, hw2, mul_comm]
    have hp_dvd_add : (p : ℤ) ∣ (m : ℤ) ^ k + 1 := by
      rw [← ZMod.intCast_zmod_eq_zero_iff_dvd]
      push_cast
      rw [hmkn, neg_add_cancel]
    obtain ⟨t, ht⟩ := hp_dvd_add
    have hmkZ : (m : ℤ) ^ k = (p : ℤ) * t - 1 := by linarith
    have hm4kZ : (m : ℤ) ^ (4 * k) = 1 - 4 * (p : ℤ) * t +
        (p : ℤ) ^ 2 * (6 * t ^ 2 - 4 * (p : ℤ) * t ^ 3 + (p : ℤ) ^ 2 * t ^ 4) := by
      rw [show (m : ℤ) ^ (4 * k) = ((m : ℤ) ^ k) ^ 4 by rw [← pow_mul, mul_comm], hmkZ]
      ring
    have hp2_dvd_4k : ((p ^ 2 : ℕ) : ℤ) ∣ (m : ℤ) ^ (4 * k) + (k : ℤ) * (p : ℤ) - 1 := by
      have hge : 1 ≤ m ^ (4 * k) + k * p := by
        have : 1 ≤ m ^ (4 * k) := Nat.one_le_pow _ _ (by omega)
        omega
      have hnat : p ^ 2 ∣ m ^ (4 * k) + k * p - 1 := by
        have hdiv := Nat.div_add_mod (m ^ (4 * k) + k * p) (p ^ 2)
        rw [hdual] at hdiv
        exact ⟨(m ^ (4 * k) + k * p) / p ^ 2, by omega⟩
      have hcast : ((p ^ 2 : ℕ) : ℤ) ∣ ((m ^ (4 * k) + k * p - 1 : ℕ) : ℤ) := by exact_mod_cast hnat
      rw [Nat.cast_sub hge, Nat.cast_add, Nat.cast_pow, Nat.cast_mul, Nat.cast_one] at hcast
      exact hcast
    have hp2_dvd_lin : (p : ℤ) ^ 2 ∣ (p : ℤ) * (4 * t - (k : ℤ)) := by
      have heq : (p : ℤ) * (4 * t - (k : ℤ)) =
          -((m : ℤ) ^ (4 * k) + (k : ℤ) * (p : ℤ) - 1) +
            (p : ℤ) ^ 2 * (6 * t ^ 2 - 4 * (p : ℤ) * t ^ 3 + (p : ℤ) ^ 2 * t ^ 4) := by
        rw [hm4kZ]; ring
      rw [heq]
      have h1 : (p : ℤ) ^ 2 ∣ (m : ℤ) ^ (4 * k) + (k : ℤ) * (p : ℤ) - 1 := by
        simpa [Nat.cast_pow] using hp2_dvd_4k
      exact dvd_add (dvd_neg.mpr h1) (dvd_mul_right _ _)
    have hp2_dvd_target : ((p ^ 2 : ℕ) : ℤ) ∣ 4 * (m : ℤ) ^ k + 4 - (k : ℤ) * (p : ℤ) := by
      have heq : 4 * (m : ℤ) ^ k + 4 - (k : ℤ) * (p : ℤ) = (p : ℤ) * (4 * t - (k : ℤ)) := by
        rw [hmkZ]; ring
      rw [heq]
      simpa [Nat.cast_pow] using hp2_dvd_lin
    have hmod_kp : (4 * m ^ k + 4) % p ^ 2 = k * p := by
      have hkp_lt : k * p < p ^ 2 := by
        rw [sq]
        exact Nat.mul_lt_mul_of_pos_right hk_lt_p (by omega)
      obtain ⟨qZ, hqZ⟩ := hp2_dvd_target
      have hqZ_nn : 0 ≤ qZ := by
        by_contra hlt
        have hle1 : qZ ≤ -1 := by omega
        have hp2_pos : (0 : ℤ) < ((p ^ 2 : ℕ) : ℤ) := by positivity
        have hmul_le : ((p ^ 2 : ℕ) : ℤ) * qZ ≤ -((p ^ 2 : ℕ) : ℤ) := by
          simpa [mul_neg_one] using mul_le_mul_of_nonneg_left hle1 hp2_pos.le
        have hkp_ltZ : ((k : ℤ) * (p : ℤ)) < ((p ^ 2 : ℕ) : ℤ) := by exact_mod_cast hkp_lt
        have hmk_nn : (0 : ℤ) ≤ (m : ℤ) ^ k := by positivity
        linarith
      set qN : ℕ := qZ.toNat
      have hqN_cast : (qN : ℤ) = qZ := Int.toNat_of_nonneg hqZ_nn
      have heqZ : (4 * (m : ℤ) ^ k + 4 : ℤ) = ((p ^ 2 : ℕ) : ℤ) * (qN : ℤ) + (k : ℤ) * (p : ℤ) := by
        rw [hqN_cast]; linarith
      have heqN : 4 * m ^ k + 4 = p ^ 2 * qN + k * p := by exact_mod_cast heqZ
      rw [heqN, Nat.mul_add_mod, Nat.mod_eq_of_lt hkp_lt]
    exact ⟨hordm, hmod_kp⟩

/-- Extended bounded singly-even range: no prime p = (2*m)^4 + 1 with odd m in 30000 < m <= 50000
    satisfies p^2 | 2^(4*m^4) + 1. -/
def H1 : Prop :=
  ∀ m : ℕ, 30000 < m → m ≤ 50000 → Odd m → ((2 * m) ^ 4 + 1).Prime →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1)

/-- Sharp 7680-adic and cyclotomic cofactor obstruction: for odd m > 30000 with p = (2*m)^4 + 1
    prime, odd k > 1, and ord_p(2) = 8*k, if 241 * p^2 <= Phi_{8k}(2) < 35569 * p^2 then
    p^2 does not divide Phi_{8k}(2). -/
def H2 : Prop :=
  ∀ m k : ℕ, 30000 < m → Odd m → ((2 * m) ^ 4 + 1).Prime →
    Odd k → 1 < k →
    orderOf (2 : ZMod ((2 * m) ^ 4 + 1)) = 8 * k →
    241 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ≤
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) →
    Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) <
      35569 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) →
    ¬ (((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ∣
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ))

/-- 16th-power reciprocity law for singly-even generalized Fermat primes p = (2*m)^4 + 1:
    for every odd m > 1 with p prime, m^(m^4) = 1 (mod p) if m % 4 = 1 and -1 (mod p) otherwise. -/
def H3 : Prop :=
  ∀ m : ℕ, 1 < m → Odd m → ((2 * m) ^ 4 + 1).Prime →
    (m : ZMod ((2 * m) ^ 4 + 1)) ^ (m ^ 4) = if m % 4 = 1 then 1 else -1

/-- Sharpened singly-even open core: odd m > 50000 with p = (2*m)^4 + 1 prime,
    exact order ord_p(2) = 8*k (k odd, 38 <= phi(k), 41 <= k, k | m^4),
    cyclotomic cofactor bound 35569 * p^2 <= Phi_{8k}(2), exact order ord_p(m),
    and quarter-exponent base-m dual congruence modulo p^2. -/
def H4 : Prop :=
  ∀ m k : ℕ, 50000 < m → Odd m → ((2 * m) ^ 4 + 1).Prime →
    Odd k → 38 ≤ k.totient → 41 ≤ k → k ∣ m ^ 4 →
    orderOf (2 : ZMod ((2 * m) ^ 4 + 1)) = 8 * k →
    35569 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ≤
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) →
    (if m % 4 = 1 then
      orderOf (m : ZMod ((2 * m) ^ 4 + 1)) = k ∧
        (4 * m ^ k + k * ((2 * m) ^ 4 + 1)) % ((2 * m) ^ 4 + 1) ^ 2 = 4
    else
      orderOf (m : ZMod ((2 * m) ^ 4 + 1)) = 2 * k ∧
        (4 * m ^ k + 4) % ((2 * m) ^ 4 + 1) ^ 2 = k * ((2 * m) ^ 4 + 1)) →
    ¬ (((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ∣
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1.H4 := by
  intro h1 h2 h3 h4 m k hm hodd hp hk_odd hk_gt1 hk_dvd hord2 hphi_ge241 hdual hphi_dvd
  by_cases hle : m ≤ 50000
  · apply h1 m hm hle hodd hp
    have hdvd_4k : ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ∣ (2 : ℤ) ^ (4 * k) + 1 :=
      dvd_trans hphi_dvd (eval_cyclotomic_eight_dvd_pow_add_one k hk_odd)
    obtain ⟨u, hu⟩ := hk_dvd
    have hu_odd : Odd u := by
      have hm4_odd : Odd (m ^ 4) := hodd.pow
      rcases Nat.even_or_odd u with ⟨j, rfl⟩ | h
      · exfalso
        obtain ⟨r, hr⟩ := hm4_odd
        have : 2 ∣ m ^ 4 := ⟨k * j, by rw [hu]; ring⟩
        omega
      · exact h
    have hdvd_4m4 : (2 : ℤ) ^ (4 * k) + 1 ∣ (2 : ℤ) ^ (4 * m ^ 4) + 1 := by
      have h1' : (2 : ℤ) ^ (4 * m ^ 4) + 1 = ((2 : ℤ) ^ (4 * k)) ^ u + 1 ^ u := by
        rw [one_pow, ← pow_mul, show 4 * k * u = 4 * (k * u) by ring, ← hu]
      rw [h1']
      exact hu_odd.add_dvd_pow_add_pow _ _
    have hdvd_Z : ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ∣ ((2 ^ (4 * m ^ 4) + 1 : ℕ) : ℤ) := by
      push_cast
      exact dvd_trans hdvd_4k hdvd_4m4
    exact_mod_cast hdvd_Z
  · have hm_gt50000 : 50000 < m := Nat.lt_of_not_le hle
    by_cases hphi_lt :
        Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) <
          35569 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ)
    · exact h2 m k hm hodd hp hk_odd hk_gt1 hord2 hphi_ge241 hphi_lt hphi_dvd
    · have hphi_ge35569 :
          35569 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ≤
            Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) := not_lt.mp hphi_lt
      obtain ⟨htot38, hk41⟩ := totient_ge_38_and_k_ge_41 m k hm_gt50000 hk_odd hk_gt1 hphi_ge35569
      have hrec := h3 m (by omega) hodd hp
      have hdual_q := dual_quarter_congruence m k (by omega) hodd hp hk_odd hk_gt1 hk_dvd
        hord2 hdual hrec
      exact h4 m k hm_gt50000 hodd hp hk_odd htot38 hk41 hk_dvd hord2 hphi_ge35569 hdual_q hphi_dvd

end OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1
