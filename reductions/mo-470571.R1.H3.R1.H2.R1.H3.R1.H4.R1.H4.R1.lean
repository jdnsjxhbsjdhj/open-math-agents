import OMAReductions.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Sub-reduction of mo-470571.R1.H3.R1.H2.R1.H3.R1.H4.R1.H4:
-- Splits the singly-even prime Wieferich core p = (2*m)^4 + 1 (odd m > 50000) into:
-- H1: extended bounded odd range 50000 < m <= 100000 (covering 100000 < n <= 200000),
-- H2: sharp 130560-adic (7680 * 17) and r^4-adic cyclotomic cofactor obstruction
--     (35569 * p^2 <= Phi_{8k}(2) < 1000000 * p^2),
-- H3: quarter-exponent base-2 mod-p^2 law and exponential order bound
--     (3 * p^2 < 2^k when k % 4 = 1, and p^2 < 2^k when k % 4 = 3),
-- H4: sharpened singly-even open core with m > 100000, 80 <= phi(k), 143 <= k,
--     1000000 * p^2 <= Phi_{8k}(2), exact order ord_p(m) in {k, 2*k},
--     quarter-exponent base-m mod-p^2 dual congruence, and quarter-exponent base-2 mod-p^2 law.

namespace OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1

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
  have hkpos : 0 < k := by obtain ⟨j, rfl⟩ := hk; omega
  have hprod := prod_cyclotomic_two_mul_eval k hk 16 (by decide) (by decide)
  have hmem : k ∈ k.divisors := Nat.mem_divisors.mpr ⟨dvd_refl k, by omega⟩
  have hdvd : Polynomial.eval (16 : ℤ) (Polynomial.cyclotomic (2 * k) ℤ) ∣ (16 : ℤ) ^ k + 1 := by
    rw [← hprod]
    exact Finset.dvd_prod_of_mem _ hmem
  have h16 : (16 : ℤ) ^ k = (2 : ℤ) ^ (4 * k) := by
    rw [show (16 : ℤ) = (2 : ℤ) ^ 4 by norm_num, ← pow_mul]
  rwa [h16] at hdvd

private lemma prime_pow_totient_ge (q e : ℕ) (hq : q.Prime) (he : 1 ≤ e) :
    (q - 1) * q ^ e = q * (q ^ e).totient := by
  rw [Nat.totient_prime_pow hq (by omega)]
  have h1 : q ^ e = q * q ^ (e - 1) := by
    conv_lhs => rw [show e = (e - 1) + 1 by omega, pow_succ, mul_comm]
  rw [h1]
  ring

private lemma totient_ge_ratio_prime_pow (q e : ℕ) (hq : q.Prime) (hql : 11 ≤ q) :
    10 * q ^ e ≤ 11 * (q ^ e).totient := by
  rcases eq_or_lt_of_le (Nat.zero_le e) with rfl | he
  · simp
  · have h := prime_pow_totient_ge q e hq he
    have h1 : 10 * q ≤ 11 * (q - 1) := by omega
    have h2 : q * (10 * q ^ e) ≤ q * (11 * (q ^ e).totient) := by
      calc q * (10 * q ^ e) = (10 * q) * q ^ e := by ring
        _ ≤ (11 * (q - 1)) * q ^ e := Nat.mul_le_mul_right (q ^ e) h1
        _ = 11 * ((q - 1) * q ^ e) := by ring
        _ = 11 * (q * (q ^ e).totient) := by rw [h]
        _ = q * (11 * (q ^ e).totient) := by ring
    exact Nat.le_of_mul_le_mul_left h2 hq.pos

private lemma coprime_of_not_dvd_prime {q n : ℕ} (hq : q.Prime) (hnd : ¬ (q ∣ n)) :
    Nat.Coprime q n :=
  hq.coprime_iff_not_dvd.mpr hnd

private lemma ordProj_totient_ge (q n : ℕ) (hq : q.Prime) :
    (q - 1) * (q ^ n.factorization q) ≤ q * (q ^ n.factorization q).totient := by
  by_cases h0 : n.factorization q = 0
  · rw [h0]; simp
  · have h := prime_pow_totient_ge q (n.factorization q) hq (by omega)
    omega

private lemma totient_ge_80_of_odd_ge_143 (k : ℕ) (hk_odd : Odd k) (hk143 : 143 ≤ k) :
    80 ≤ k.totient := by
  have hk_ne : k ≠ 0 := by omega
  set a := k.factorization 3
  set b := k.factorization 5
  set c := k.factorization 7
  set k1 := k / 3 ^ a
  have hk_eq1 : 3 ^ a * k1 = k := Nat.ordProj_mul_ordCompl_eq_self k 3
  have hnd3_k1 : ¬ (3 ∣ k1) := Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 3) hk_ne
  have hk1_ne : k1 ≠ 0 := by intro h; rw [h, mul_zero] at hk_eq1; omega
  have hb_eq : k1.factorization 5 = b := by
    have hmul : k.factorization 5 = (3 ^ a).factorization 5 + k1.factorization 5 := by
      rw [← hk_eq1, Nat.factorization_mul (by positivity) hk1_ne, Finsupp.add_apply]
    have h0 : (3 ^ a).factorization 5 = 0 := by
      rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)]
      simp [Finsupp.single_apply]
    omega
  set k2 := k1 / 5 ^ b
  have hk1_eq : 5 ^ b * k2 = k1 := by
    simpa [k2, hb_eq] using Nat.ordProj_mul_ordCompl_eq_self k1 5
  have hnd5_k2 : ¬ (5 ∣ k2) := by
    simpa [k2, hb_eq] using Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 5) hk1_ne
  have hnd3_k2 : ¬ (3 ∣ k2) := by
    intro h; exact hnd3_k1 (dvd_trans h ⟨5 ^ b, by rw [← hk1_eq, mul_comm]⟩)
  have hk2_ne : k2 ≠ 0 := by intro h; rw [h, mul_zero] at hk1_eq; omega
  have hc_eq : k2.factorization 7 = c := by
    have h1 : k.factorization 7 = (3 ^ a).factorization 7 + k1.factorization 7 := by
      rw [← hk_eq1, Nat.factorization_mul (by positivity) hk1_ne, Finsupp.add_apply]
    have h2 : k1.factorization 7 = (5 ^ b).factorization 7 + k2.factorization 7 := by
      rw [← hk1_eq, Nat.factorization_mul (by positivity) hk2_ne, Finsupp.add_apply]
    have h03 : (3 ^ a).factorization 7 = 0 := by
      rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 3)]
      simp [Finsupp.single_apply]
    have h05 : (5 ^ b).factorization 7 = 0 := by
      rw [Nat.Prime.factorization_pow (by norm_num : Nat.Prime 5)]
      simp [Finsupp.single_apply]
    omega
  set m := k2 / 7 ^ c
  have hk2_eq : 7 ^ c * m = k2 := by
    simpa [m, hc_eq] using Nat.ordProj_mul_ordCompl_eq_self k2 7
  have hnd7_m : ¬ (7 ∣ m) := by
    simpa [m, hc_eq] using Nat.not_dvd_ordCompl (by norm_num : Nat.Prime 7) hk2_ne
  have hnd5_m : ¬ (5 ∣ m) := fun h => hnd5_k2 (dvd_trans h ⟨7 ^ c, by rw [← hk2_eq, mul_comm]⟩)
  have hnd3_m : ¬ (3 ∣ m) := fun h => hnd3_k2 (dvd_trans h ⟨7 ^ c, by rw [← hk2_eq, mul_comm]⟩)
  have hk_decomp : k = 3 ^ a * (5 ^ b * (7 ^ c * m)) := by
    rw [hk2_eq, hk1_eq, hk_eq1]
  have hm_ne : m ≠ 0 := by intro h; rw [h, mul_zero] at hk2_eq; omega
  have hnd2_m : ¬ (2 ∣ m) := by
    intro h2m
    have h2k : 2 ∣ k := by
      rw [hk_decomp]
      exact dvd_mul_of_dvd_right (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right h2m _) _) _
    obtain ⟨j, hj⟩ := hk_odd
    obtain ⟨u, hu⟩ := h2k
    omega
  have hcop3 : Nat.Coprime (3 ^ a) (5 ^ b * (7 ^ c * m)) := by
    rw [hk2_eq, hk1_eq]
    exact ((by norm_num : Nat.Prime 3).coprime_iff_not_dvd.mpr hnd3_k1).pow_left a
  have hcop5 : Nat.Coprime (5 ^ b) (7 ^ c * m) := by
    rw [hk2_eq]
    exact ((by norm_num : Nat.Prime 5).coprime_iff_not_dvd.mpr hnd5_k2).pow_left b
  have hcop7 : Nat.Coprime (7 ^ c) m :=
    ((by norm_num : Nat.Prime 7).coprime_iff_not_dvd.mpr hnd7_m).pow_left c
  have htot_decomp :
      k.totient = (3 ^ a).totient * (5 ^ b).totient * (7 ^ c).totient * m.totient := by
    rw [hk_decomp, Nat.totient_mul hcop3, Nat.totient_mul hcop5, Nat.totient_mul hcop7]
    ring
  have hm_ge11 : ∀ q : ℕ, q.Prime → q ∣ m → 11 ≤ q := by
    intro q hqp hqm
    have hne2 : q ≠ 2 := by rintro rfl; exact hnd2_m hqm
    have hne3 : q ≠ 3 := by rintro rfl; exact hnd3_m hqm
    have hne5 : q ≠ 5 := by rintro rfl; exact hnd5_m hqm
    have hne7 : q ≠ 7 := by rintro rfl; exact hnd7_m hqm
    have hge2 : 2 ≤ q := hqp.two_le
    by_contra hlt
    have hqle : q ≤ 10 := by omega
    interval_cases q
    · exact hne2 rfl
    · exact hne3 rfl
    · norm_num at hqp
    · exact hne5 rfl
    · norm_num at hqp
    · exact hne7 rfl
    · norm_num at hqp
    · norm_num at hqp
    · norm_num at hqp
  by_cases hm_two : ∃ q1 q2 : ℕ, q1.Prime ∧ q2.Prime ∧ q1 ≠ q2 ∧ q1 ∣ m ∧ q2 ∣ m
  · obtain ⟨q1, q2, hq1, hq2, hne, hd1, hd2⟩ := hm_two
    have h11_1 : 11 ≤ q1 := hm_ge11 q1 hq1 hd1
    have h11_2 : 11 ≤ q2 := hm_ge11 q2 hq2 hd2
    have hcop12 : Nat.Coprime q1 q2 := (Nat.coprime_primes hq1 hq2).mpr hne
    have hmul_dvd : q1 * q2 ∣ m := hcop12.mul_dvd_of_dvd_of_dvd hd1 hd2
    have htot_dvd : (q1 * q2).totient ∣ m.totient := Nat.totient_dvd_of_dvd hmul_dvd
    have hm_tot_pos : 0 < m.totient := Nat.totient_pos.mpr (Nat.pos_of_ne_zero hm_ne)
    have hle : (q1 * q2).totient ≤ m.totient := Nat.le_of_dvd hm_tot_pos htot_dvd
    rw [Nat.totient_mul hcop12, Nat.totient_prime hq1, Nat.totient_prime hq2] at hle
    have h100 : 100 ≤ (q1 - 1) * (q2 - 1) :=
      Nat.mul_le_mul (by omega : 10 ≤ q1 - 1) (by omega : 10 ≤ q2 - 1)
    have hpos3 : 1 ≤ (3 ^ a).totient := Nat.totient_pos.mpr (by positivity)
    have hpos5 : 1 ≤ (5 ^ b).totient := Nat.totient_pos.mpr (by positivity)
    have hpos7 : 1 ≤ (7 ^ c).totient := Nat.totient_pos.mpr (by positivity)
    have hprod_pos : 1 ≤ (3 ^ a).totient * (5 ^ b).totient * (7 ^ c).totient :=
      Nat.mul_le_mul (Nat.mul_le_mul hpos3 hpos5) hpos7
    rw [htot_decomp]
    exact le_trans (by decide : 80 ≤ 1 * 100) (Nat.mul_le_mul hprod_pos (le_trans h100 hle))
  · push Not at hm_two
    have hm_ratio : 10 * m ≤ 11 * m.totient := by
      by_cases hm1 : m = 1
      · rw [hm1]; simp
      · set q := m.minFac
        have hqp : q.Prime := Nat.minFac_prime hm1
        have hqm : q ∣ m := Nat.minFac_dvd m
        have hq11 : 11 ≤ q := hm_ge11 q hqp hqm
        set e := m.factorization q
        have hm_eq_qe : m = q ^ e := by
          set r := m / q ^ e
          have hr_mul : q ^ e * r = m := Nat.ordProj_mul_ordCompl_eq_self m q
          have hr_ndvd : ¬ (q ∣ r) := Nat.not_dvd_ordCompl hqp hm_ne
          have hr1 : r = 1 := by
            by_contra hrne1
            have hr0 : r ≠ 0 := by intro h; rw [h, mul_zero] at hr_mul; omega
            set q2 := r.minFac
            have hq2p : q2.Prime := Nat.minFac_prime hrne1
            have hq2r : q2 ∣ r := Nat.minFac_dvd r
            have hq2m : q2 ∣ m := dvd_trans hq2r ⟨q ^ e, by rw [← hr_mul, mul_comm]⟩
            have hq_ne : q ≠ q2 := by
              intro h
              rw [h] at hr_ndvd
              exact hr_ndvd hq2r
            exact hm_two q q2 hqp hq2p hq_ne hqm hq2m
          rw [← hr_mul, hr1, mul_one]
        rw [hm_eq_qe]
        exact totient_ge_ratio_prime_pow q e hqp hq11
    have h3 : 2 * 3 ^ a ≤ 3 * (3 ^ a).totient := ordProj_totient_ge 3 k (by norm_num)
    have h5 : 4 * 5 ^ b ≤ 5 * (5 ^ b).totient := ordProj_totient_ge 5 k (by norm_num)
    have h7 : 6 * 7 ^ c ≤ 7 * (7 ^ c).totient := ordProj_totient_ge 7 k (by norm_num)
    have hpos3 : 1 ≤ (3 ^ a).totient := Nat.totient_pos.mpr (by positivity)
    have hpos5 : 1 ≤ (5 ^ b).totient := Nat.totient_pos.mpr (by positivity)
    have hpos7 : 1 ≤ (7 ^ c).totient := Nat.totient_pos.mpr (by positivity)
    have hposm : 1 ≤ m.totient := Nat.totient_pos.mpr (by omega)
    by_cases ha : a = 0
    · by_cases hb : b = 0
      · by_cases hc : c = 0
        · have hkm : k = m := by simpa [ha, hb, hc] using hk_decomp
          have hkt : k.totient = m.totient := by simpa [ha, hb, hc] using htot_decomp
          omega
        · rw [ha, hb] at hk_decomp htot_decomp
          simp only [pow_zero, one_mul, Nat.totient_one] at hk_decomp htot_decomp
          have hmul : 60 * k ≤ 77 * k.totient := by
            calc 60 * k = (6 * 7 ^ c) * (10 * m) := by rw [hk_decomp]; ring
              _ ≤ (7 * (7 ^ c).totient) * (11 * m.totient) := Nat.mul_le_mul h7 hm_ratio
              _ = 77 * k.totient := by rw [htot_decomp]; ring
          omega
      · by_cases hc : c = 0
        · rw [ha, hc] at hk_decomp htot_decomp
          simp only [pow_zero, one_mul, Nat.totient_one] at hk_decomp htot_decomp
          have hmul : 40 * k ≤ 55 * k.totient := by
            calc 40 * k = (4 * 5 ^ b) * (10 * m) := by rw [hk_decomp]; ring
              _ ≤ (5 * (5 ^ b).totient) * (11 * m.totient) := Nat.mul_le_mul h5 hm_ratio
              _ = 55 * k.totient := by rw [htot_decomp]; ring
          omega
        · rw [ha] at hk_decomp htot_decomp
          simp only [pow_zero, one_mul, Nat.totient_one] at hk_decomp htot_decomp
          have hmul : 240 * k ≤ 385 * k.totient := by
            calc 240 * k = (4 * 5 ^ b) * ((6 * 7 ^ c) * (10 * m)) := by rw [hk_decomp]; ring
              _ ≤ (5 * (5 ^ b).totient) * ((7 * (7 ^ c).totient) * (11 * m.totient)) :=
                  Nat.mul_le_mul h5 (Nat.mul_le_mul h7 hm_ratio)
              _ = 385 * k.totient := by rw [htot_decomp]; ring
          omega
    · by_cases hb : b = 0
      · by_cases hc : c = 0
        · rw [hb, hc] at hk_decomp htot_decomp
          simp only [pow_zero, one_mul, Nat.totient_one] at hk_decomp htot_decomp
          have hmul : 20 * k ≤ 33 * k.totient := by
            calc 20 * k = (2 * 3 ^ a) * (10 * m) := by rw [hk_decomp]; ring
              _ ≤ (3 * (3 ^ a).totient) * (11 * m.totient) := Nat.mul_le_mul h3 hm_ratio
              _ = 33 * k.totient := by rw [htot_decomp]; ring
          omega
        · rw [hb] at hk_decomp htot_decomp
          simp only [pow_zero, one_mul, Nat.totient_one] at hk_decomp htot_decomp
          have hmul : 120 * k ≤ 231 * k.totient := by
            calc 120 * k = (2 * 3 ^ a) * ((6 * 7 ^ c) * (10 * m)) := by rw [hk_decomp]; ring
              _ ≤ (3 * (3 ^ a).totient) * ((7 * (7 ^ c).totient) * (11 * m.totient)) :=
                  Nat.mul_le_mul h3 (Nat.mul_le_mul h7 hm_ratio)
              _ = 231 * k.totient := by rw [htot_decomp]; ring
          by_cases hk154 : 154 ≤ k
          · omega
          · have h21 : 21 ∣ k := by
              have h3d : 3 ∣ 3 ^ a := dvd_pow_self 3 ha
              have h7d : 7 ∣ 7 ^ c := dvd_pow_self 7 hc
              rw [hk_decomp]
              obtain ⟨u, hu⟩ := h3d
              obtain ⟨v, hv⟩ := h7d
              exact ⟨u * v * m, by rw [hu, hv]; ring⟩
            obtain ⟨t, ht⟩ := h21
            have hk147 : k = 147 := by omega
            rw [hk147]
            decide
      · by_cases hc : c = 0
        · rw [hc] at hk_decomp htot_decomp
          simp only [pow_zero, one_mul, Nat.totient_one] at hk_decomp htot_decomp
          have hmul : 80 * k ≤ 165 * k.totient := by
            calc 80 * k = (2 * 3 ^ a) * ((4 * 5 ^ b) * (10 * m)) := by rw [hk_decomp]; ring
              _ ≤ (3 * (3 ^ a).totient) * ((5 * (5 ^ b).totient) * (11 * m.totient)) :=
                  Nat.mul_le_mul h3 (Nat.mul_le_mul h5 hm_ratio)
              _ = 165 * k.totient := by rw [htot_decomp]; ring
          have h15 : 15 ∣ k := by
            have h3d : 3 ∣ 3 ^ a := dvd_pow_self 3 ha
            have h5d : 5 ∣ 5 ^ b := dvd_pow_self 5 hb
            rw [hk_decomp]
            obtain ⟨u, hu⟩ := h3d
            obtain ⟨v, hv⟩ := h5d
            exact ⟨u * v * m, by rw [hu, hv]; ring⟩
          obtain ⟨t, ht⟩ := h15
          obtain ⟨j, hj⟩ := hk_odd
          have hk165 : 165 ≤ k := by omega
          omega
        · have ht3 : 2 ≤ (3 ^ a).totient := by
            rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
            have : 1 ≤ 3 ^ (a - 1) := Nat.one_le_pow _ _ (by decide)
            omega
          have ht5 : 4 ≤ (5 ^ b).totient := by
            rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by omega)]
            have : 1 ≤ 5 ^ (b - 1) := Nat.one_le_pow _ _ (by decide)
            omega
          have ht7 : 6 ≤ (7 ^ c).totient := by
            rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by omega)]
            have : 1 ≤ 7 ^ (c - 1) := Nat.one_le_pow _ _ (by decide)
            omega
          by_cases hm1 : m = 1
          · have hbig : 2 ≤ a ∨ 2 ≤ b ∨ 2 ≤ c := by
              by_contra hlt
              have ha1 : a = 1 := by omega
              have hb1 : b = 1 := by omega
              have hc1 : c = 1 := by omega
              rw [ha1, hb1, hc1, hm1] at hk_decomp
              omega
            rcases hbig with ha2 | hb2 | hc2
            · have ht3' : 6 ≤ (3 ^ a).totient := by
                rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 3) (by omega)]
                have h3p : 3 ≤ 3 ^ (a - 1) := by
                  calc 3 = 3 ^ 1 := by norm_num
                    _ ≤ 3 ^ (a - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              rw [htot_decomp]
              exact le_trans (by decide : 80 ≤ 6 * 4 * 6 * 1)
                (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ht3' ht5) ht7) hposm)
            · have ht5' : 20 ≤ (5 ^ b).totient := by
                rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 5) (by omega)]
                have h5p : 5 ≤ 5 ^ (b - 1) := by
                  calc 5 = 5 ^ 1 := by norm_num
                    _ ≤ 5 ^ (b - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              rw [htot_decomp]
              exact le_trans (by decide : 80 ≤ 2 * 20 * 6 * 1)
                (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ht3 ht5') ht7) hposm)
            · have ht7' : 42 ≤ (7 ^ c).totient := by
                rw [Nat.totient_prime_pow (by norm_num : Nat.Prime 7) (by omega)]
                have h7p : 7 ≤ 7 ^ (c - 1) := by
                  calc 7 = 7 ^ 1 := by norm_num
                    _ ≤ 7 ^ (c - 1) := Nat.pow_le_pow_right (by decide) (by omega)
                omega
              rw [htot_decomp]
              exact le_trans (by decide : 80 ≤ 2 * 4 * 42 * 1)
                (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ht3 ht5) ht7') hposm)
          · have hm_ge11' : 11 ≤ m := by
              have hqp : m.minFac.Prime := Nat.minFac_prime hm1
              have hqd : m.minFac ∣ m := Nat.minFac_dvd m
              have h11 := hm_ge11 m.minFac hqp hqd
              exact le_trans h11 (Nat.le_of_dvd (by omega) hqd)
            have hmt10 : 10 ≤ m.totient := by omega
            rw [htot_decomp]
            exact le_trans (by decide : 80 ≤ 2 * 4 * 6 * 10)
              (Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul ht3 ht5) ht7) hmt10)

private lemma k_ge_143_of_exp_bound (m k : ℕ) (hm : 100000 < m) (hk_odd : Odd k)
    (hbound : if k % 4 = 1 then 3 * ((2 * m) ^ 4 + 1) ^ 2 < 2 ^ k
      else ((2 * m) ^ 4 + 1) ^ 2 < 2 ^ k) : 143 ≤ k := by
  have hp_ge : (2 * 100001) ^ 4 + 1 ≤ (2 * m) ^ 4 + 1 := by
    have : (2 * 100001) ^ 4 ≤ (2 * m) ^ 4 := Nat.pow_le_pow_left (by omega) 4
    omega
  have hp2_ge : ((2 * 100001) ^ 4 + 1) ^ 2 ≤ ((2 * m) ^ 4 + 1) ^ 2 :=
    Nat.pow_le_pow_left hp_ge 2
  by_cases hmod : k % 4 = 1
  · rw [if_pos hmod] at hbound
    have hnum : 2 ^ 142 < 3 * ((2 * 100001) ^ 4 + 1) ^ 2 := by norm_num
    have hpow : 2 ^ 142 < 2 ^ k := by omega
    have hlt : 142 < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    omega
  · rw [if_neg hmod] at hbound
    have hnum : 2 ^ 140 < ((2 * 100001) ^ 4 + 1) ^ 2 := by norm_num
    have hpow : 2 ^ 140 < 2 ^ k := by omega
    have hlt : 140 < k := (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mp hpow
    obtain ⟨j, hj⟩ := hk_odd
    omega

/-- Extended bounded singly-even range: no prime p = (2*m)^4 + 1 with odd m in 50000 < m <= 100000
    satisfies p^2 | 2^(4*m^4) + 1. -/
def H1 : Prop :=
  ∀ m : ℕ, 50000 < m → m ≤ 100000 → Odd m → ((2 * m) ^ 4 + 1).Prime →
    ¬ (((2 * m) ^ 4 + 1) ^ 2 ∣ 2 ^ (4 * m ^ 4) + 1)

/-- Sharp 130560-adic (7680 * 17) and r^4-adic cyclotomic cofactor obstruction:
    for odd m > 100000 with p = (2*m)^4 + 1 prime, odd k >= 143, 80 <= phi(k), k | m^4,
    and ord_p(2) = 8*k, if 35569 * p^2 <= Phi_{8k}(2) < 1000000 * p^2 then
    p^2 does not divide Phi_{8k}(2). -/
def H2 : Prop :=
  ∀ m k : ℕ, 100000 < m → Odd m → ((2 * m) ^ 4 + 1).Prime →
    Odd k → 80 ≤ k.totient → 143 ≤ k → k ∣ m ^ 4 →
    orderOf (2 : ZMod ((2 * m) ^ 4 + 1)) = 8 * k →
    35569 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ≤
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) →
    Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) <
      1000000 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) →
    ¬ (((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ∣
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ))

/-- Quarter-exponent base-2 mod-p^2 law and exponential order bound:
    from the quarter-exponent base-m mod-p^2 congruence for odd m > 50000 with p = (2*m)^4 + 1
    prime and odd k >= 41 dividing m^4, we deduce the exact base-2 mod-p^2 congruence and
    exponential order lower bound 3*p^2 < 2^k (when k % 4 = 1) or p^2 < 2^k (when k % 4 = 3). -/
def H3 : Prop :=
  ∀ m k : ℕ, 50000 < m → Odd m → ((2 * m) ^ 4 + 1).Prime →
    Odd k → 41 ≤ k → k ∣ m ^ 4 →
    (if m % 4 = 1 then
      (4 * m ^ k + k * ((2 * m) ^ 4 + 1)) % ((2 * m) ^ 4 + 1) ^ 2 = 4
    else
      (4 * m ^ k + 4) % ((2 * m) ^ 4 + 1) ^ 2 = k * ((2 * m) ^ 4 + 1)) →
    if k % 4 = 1 then
      3 * ((2 * m) ^ 4 + 1) ^ 2 < 2 ^ k ∧
      (if (m / 2 + k / 4) % 2 = 0 then
        2 ^ (k + 1) % ((2 * m) ^ 4 + 1) ^ 2 = m * (((2 * m) ^ 4 + 1) + 4)
      else
        (2 ^ (k + 1) + m * (((2 * m) ^ 4 + 1) + 4)) % ((2 * m) ^ 4 + 1) ^ 2 = 0)
    else
      ((2 * m) ^ 4 + 1) ^ 2 < 2 ^ k ∧
      (if (m / 2 + k / 4) % 2 = 0 then
        2 ^ (k - 1) % ((2 * m) ^ 4 + 1) ^ 2 = m ^ 3 * (3 * ((2 * m) ^ 4 + 1) + 4)
      else
        (2 ^ (k - 1) + m ^ 3 * (3 * ((2 * m) ^ 4 + 1) + 4)) % ((2 * m) ^ 4 + 1) ^ 2 = 0)

/-- Sharpened singly-even open core: odd m > 100000 with p = (2*m)^4 + 1 prime,
    exact order ord_p(2) = 8*k (k odd, 80 <= phi(k), 143 <= k, k | m^4),
    cyclotomic cofactor bound 1000000 * p^2 <= Phi_{8k}(2), exact order ord_p(m),
    quarter-exponent base-m dual congruence, and quarter-exponent base-2 mod-p^2 law. -/
def H4 : Prop :=
  ∀ m k : ℕ, 100000 < m → Odd m → ((2 * m) ^ 4 + 1).Prime →
    Odd k → 80 ≤ k.totient → 143 ≤ k → k ∣ m ^ 4 →
    orderOf (2 : ZMod ((2 * m) ^ 4 + 1)) = 8 * k →
    1000000 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ≤
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) →
    (if m % 4 = 1 then
      orderOf (m : ZMod ((2 * m) ^ 4 + 1)) = k ∧
        (4 * m ^ k + k * ((2 * m) ^ 4 + 1)) % ((2 * m) ^ 4 + 1) ^ 2 = 4
    else
      orderOf (m : ZMod ((2 * m) ^ 4 + 1)) = 2 * k ∧
        (4 * m ^ k + 4) % ((2 * m) ^ 4 + 1) ^ 2 = k * ((2 * m) ^ 4 + 1)) →
    (if k % 4 = 1 then
      3 * ((2 * m) ^ 4 + 1) ^ 2 < 2 ^ k ∧
      (if (m / 2 + k / 4) % 2 = 0 then
        2 ^ (k + 1) % ((2 * m) ^ 4 + 1) ^ 2 = m * (((2 * m) ^ 4 + 1) + 4)
      else
        (2 ^ (k + 1) + m * (((2 * m) ^ 4 + 1) + 4)) % ((2 * m) ^ 4 + 1) ^ 2 = 0)
    else
      ((2 * m) ^ 4 + 1) ^ 2 < 2 ^ k ∧
      (if (m / 2 + k / 4) % 2 = 0 then
        2 ^ (k - 1) % ((2 * m) ^ 4 + 1) ^ 2 = m ^ 3 * (3 * ((2 * m) ^ 4 + 1) + 4)
      else
        (2 ^ (k - 1) + m ^ 3 * (3 * ((2 * m) ^ 4 + 1) + 4)) % ((2 * m) ^ 4 + 1) ^ 2 = 0)) →
    ¬ (((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ∣
      Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ))

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1.H4 := by
  intro h1 h2 h3 h4 m k hm hodd hp hk_odd _htot38 hk41 hk_dvd hord2 hphi_ge35569 hdual hphi_dvd
  by_cases hle : m ≤ 100000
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
  · have hm_gt100000 : 100000 < m := Nat.lt_of_not_le hle
    have hdual_cong :
        if m % 4 = 1 then
          (4 * m ^ k + k * ((2 * m) ^ 4 + 1)) % ((2 * m) ^ 4 + 1) ^ 2 = 4
        else
          (4 * m ^ k + 4) % ((2 * m) ^ 4 + 1) ^ 2 = k * ((2 * m) ^ 4 + 1) := by
      split_ifs at hdual ⊢
      · exact hdual.2
      · exact hdual.2
    have hbase2 := h3 m k hm hodd hp hk_odd hk41 hk_dvd hdual_cong
    have hexp :
        if k % 4 = 1 then 3 * ((2 * m) ^ 4 + 1) ^ 2 < 2 ^ k
        else ((2 * m) ^ 4 + 1) ^ 2 < 2 ^ k := by
      by_cases hmod : k % 4 = 1
      · rw [if_pos hmod] at hbase2 ⊢
        exact hbase2.1
      · rw [if_neg hmod] at hbase2 ⊢
        exact hbase2.1
    have hk143 : 143 ≤ k := k_ge_143_of_exp_bound m k hm_gt100000 hk_odd hexp
    have htot80 : 80 ≤ k.totient := totient_ge_80_of_odd_ge_143 k hk_odd hk143
    by_cases hphi_lt :
        Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) <
          1000000 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ)
    · exact h2 m k hm_gt100000 hodd hp hk_odd htot80 hk143 hk_dvd hord2 hphi_ge35569 hphi_lt hphi_dvd
    · have hphi_ge1000000 :
          1000000 * ((((2 * m) ^ 4 + 1) ^ 2 : ℕ) : ℤ) ≤
            Polynomial.eval (2 : ℤ) (Polynomial.cyclotomic (8 * k) ℤ) := not_lt.mp hphi_lt
      exact h4 m k hm_gt100000 hodd hp hk_odd htot80 hk143 hk_dvd hord2 hphi_ge1000000
        hdual hbase2 hphi_dvd

end OMA.R_mo_470571_R1_H3_R1_H2_R1_H3_R1_H4_R1_H4_R1
