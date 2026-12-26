import OMAReductions.R_oeis_a018894_R1_H2_R1
import Mathlib

open OMA.S_oeis_a018894

private lemma ratio_mul_coprime {a b : ℕ} (h : Nat.Coprime a b) :
    ratio (a * b) = ratio a * ratio b := by
  unfold ratio
  rw [ArithmeticFunction.isMultiplicative_sigma.map_mul_of_coprime h, Nat.totient_mul h]
  push_cast
  ring

private lemma ratio_pos_of_pos {k : ℕ} (hk : 0 < k) : 0 < ratio k := by
  unfold ratio
  have h1 : 1 ∈ k.divisors := Nat.one_mem_divisors.mpr hk.ne'
  have hsig : 0 < ArithmeticFunction.sigma 1 k := by
    rw [ArithmeticFunction.sigma_apply]
    exact lt_of_lt_of_le (by norm_num) (Finset.single_le_sum (fun _ _ => Nat.zero_le _) h1)
  have hphi : 0 < Nat.totient k := Nat.totient_pos.mpr hk
  exact div_pos (Nat.cast_pos.mpr hsig) (Nat.cast_pos.mpr hphi)

private lemma sigma_prime_pow (p a : ℕ) (hp : p.Prime) :
    ArithmeticFunction.sigma 1 (p ^ a) = ∑ i ∈ Finset.range (a + 1), p ^ i := by
  rw [ArithmeticFunction.sigma_apply_prime_pow hp]
  simp

private lemma ratio_two_lt (a : ℕ) : ratio (2 ^ a) < 4 := by
  rcases Nat.eq_zero_or_pos a with rfl | ha
  · unfold ratio; norm_num
  · unfold ratio
    rw [sigma_prime_pow 2 a Nat.prime_two, Nat.totient_prime_pow Nat.prime_two ha]
    have hsum : ∑ i ∈ Finset.range (a + 1), 2 ^ i < 2 ^ (a + 1) := by
      clear ha
      induction a with
      | zero => norm_num
      | succ n ih => rw [Finset.sum_range_succ, pow_succ 2 (n + 1)]; omega
    have hphi : (0 : ℚ) < ((2 ^ (a - 1) * (2 - 1) : ℕ) : ℚ) := by positivity
    rw [div_lt_iff₀ hphi]
    have hpow : 2 ^ (a + 1) = 4 * (2 ^ (a - 1) * (2 - 1)) := by
      have : a + 1 = (a - 1) + 2 := by omega
      rw [this, pow_add]; ring
    exact_mod_cast (show ∑ i ∈ Finset.range (a + 1), 2 ^ i < 4 * (2 ^ (a - 1) * (2 - 1)) by omega)

private lemma ratio_three_lt (b : ℕ) : ratio (3 ^ b) < 9 / 4 := by
  rcases Nat.eq_zero_or_pos b with rfl | hb
  · unfold ratio; norm_num
  · unfold ratio
    rw [sigma_prime_pow 3 b Nat.prime_three, Nat.totient_prime_pow Nat.prime_three hb]
    have hsum : 2 * ∑ i ∈ Finset.range (b + 1), 3 ^ i < 3 ^ (b + 1) := by
      clear hb
      induction b with
      | zero => norm_num
      | succ n ih => rw [Finset.sum_range_succ, pow_succ 3 (n + 1)]; omega
    have hphi : (0 : ℚ) < ((3 ^ (b - 1) * (3 - 1) : ℕ) : ℚ) := by positivity
    rw [div_lt_div_iff₀ hphi (by norm_num : (0 : ℚ) < 4)]
    have hpow : 2 * 3 ^ (b + 1) = 9 * (3 ^ (b - 1) * (3 - 1)) := by
      have : b + 1 = (b - 1) + 2 := by omega
      rw [this, pow_add]; ring
    exact_mod_cast (show (∑ i ∈ Finset.range (b + 1), 3 ^ i) * 4 < 9 * (3 ^ (b - 1) * (3 - 1)) by omega)

private lemma ratio_five_lt (c : ℕ) : ratio (5 ^ c) < 25 / 16 := by
  rcases Nat.eq_zero_or_pos c with rfl | hc
  · unfold ratio; norm_num
  · unfold ratio
    rw [sigma_prime_pow 5 c (by norm_num), Nat.totient_prime_pow (by norm_num) hc]
    have hsum : 4 * ∑ i ∈ Finset.range (c + 1), 5 ^ i < 5 ^ (c + 1) := by
      clear hc
      induction c with
      | zero => norm_num
      | succ n ih => rw [Finset.sum_range_succ, pow_succ 5 (n + 1)]; omega
    have hphi : (0 : ℚ) < ((5 ^ (c - 1) * (5 - 1) : ℕ) : ℚ) := by positivity
    rw [div_lt_div_iff₀ hphi (by norm_num : (0 : ℚ) < 16)]
    have hpow : 4 * 5 ^ (c + 1) = 25 * (5 ^ (c - 1) * (5 - 1)) := by
      have : c + 1 = (c - 1) + 2 := by omega
      rw [this, pow_add]; ring
    exact_mod_cast (show (∑ i ∈ Finset.range (c + 1), 5 ^ i) * 16 < 25 * (5 ^ (c - 1) * (5 - 1)) by omega)

theorem OMA.solution : OMA.R_oeis_a018894_R1_H2_R1.H1 := by
  intro t ht840 hrec h30 hclosed
  have ht0 : t ≠ 0 := by omega
  have h7 : 7 ∣ t := by
    by_contra h7
    set a := t.factorization 2
    set m1 := t / 2 ^ a
    set b := m1.factorization 3
    set m2 := m1 / 3 ^ b
    set c := m2.factorization 5
    set m3 := m2 / 5 ^ c
    have hm1_eq : 2 ^ a * m1 = t := Nat.ordProj_mul_ordCompl_eq_self t 2
    have hm2_eq : 3 ^ b * m2 = m1 := Nat.ordProj_mul_ordCompl_eq_self m1 3
    have hm3_eq : 5 ^ c * m3 = m2 := Nat.ordProj_mul_ordCompl_eq_self m2 5
    have hm1_ne0 : m1 ≠ 0 := fun h => ht0 (by rw [← hm1_eq, h, mul_zero])
    have hm2_ne0 : m2 ≠ 0 := fun h => hm1_ne0 (by rw [← hm2_eq, h, mul_zero])
    have hm3_eq1 : m3 = 1 := by
      by_contra hm3_ne1
      have hp : m3.minFac.Prime := Nat.minFac_prime hm3_ne1
      have hpm3 : m3.minFac ∣ m3 := Nat.minFac_dvd m3
      have hpm2 : m3.minFac ∣ m2 := dvd_trans hpm3 (by rw [← hm3_eq]; exact dvd_mul_left _ _)
      have hpm1 : m3.minFac ∣ m1 := dvd_trans hpm2 (by rw [← hm2_eq]; exact dvd_mul_left _ _)
      have hpt : m3.minFac ∣ t := dvd_trans hpm1 (by rw [← hm1_eq]; exact dvd_mul_left _ _)
      have hp_ne2 : m3.minFac ≠ 2 := by
        intro heq
        have hcop := Nat.coprime_ordCompl Nat.prime_two ht0
        have := Nat.dvd_gcd (dvd_refl 2) (heq ▸ hpm1)
        rw [hcop.gcd_eq_one] at this; omega
      have hp_ne3 : m3.minFac ≠ 3 := by
        intro heq
        have hcop := Nat.coprime_ordCompl Nat.prime_three hm1_ne0
        have := Nat.dvd_gcd (dvd_refl 3) (heq ▸ hpm2)
        rw [hcop.gcd_eq_one] at this; omega
      have hp_ne5 : m3.minFac ≠ 5 := by
        intro heq
        have hcop := Nat.coprime_ordCompl (by norm_num : Nat.Prime 5) hm2_ne0
        have := Nat.dvd_gcd (dvd_refl 5) (heq ▸ hpm3)
        rw [hcop.gcd_eq_one] at this; omega
      have hp7 : 7 ≤ m3.minFac := by
        have := hp.two_le
        have hne4 : m3.minFac ≠ 4 := fun h => by rw [h] at hp; norm_num at hp
        have hne6 : m3.minFac ≠ 6 := fun h => by rw [h] at hp; norm_num at hp
        omega
      rcases eq_or_lt_of_le hp7 with heq7 | hlt7
      · exact h7 (heq7 ▸ hpt)
      · exact h7 (hclosed 7 m3.minFac (by norm_num) hp hlt7 hpt)
    have ht_eq : t = 2 ^ a * (3 ^ b * 5 ^ c) := by
      rw [← hm1_eq, ← hm2_eq, ← hm3_eq, hm3_eq1, mul_one]
    have hcop35 : Nat.Coprime (3 ^ b) (5 ^ c) := (by decide : Nat.Coprime 3 5).pow b c
    have hcop2_35 : Nat.Coprime (2 ^ a) (3 ^ b * 5 ^ c) :=
      Nat.Coprime.mul_right ((by decide : Nat.Coprime 2 3).pow a b)
        ((by decide : Nat.Coprime 2 5).pow a c)
    have hrt : ratio t < 225 / 16 := by
      rw [ht_eq, ratio_mul_coprime hcop2_35, ratio_mul_coprime hcop35]
      have h2 := ratio_two_lt a
      have h3 := ratio_three_lt b
      have h5 := ratio_five_lt c
      have hp2 := ratio_pos_of_pos (pow_pos (by norm_num : 0 < 2) a)
      have hp3 := ratio_pos_of_pos (pow_pos (by norm_num : 0 < 3) b)
      have hp5 := ratio_pos_of_pos (pow_pos (by norm_num : 0 < 5) c)
      have h35 : ratio (3 ^ b) * ratio (5 ^ c) < (9 / 4 : ℚ) * (25 / 16) := by nlinarith
      have h35pos : 0 < ratio (3 ^ b) * ratio (5 ^ c) := mul_pos hp3 hp5
      nlinarith
    have hr840 : ratio 840 = 15 := by
      have h840 : (840 : ℕ) = 2 ^ 3 * (3 ^ 1 * (5 ^ 1 * 7 ^ 1)) := by norm_num
      rw [h840,
        ratio_mul_coprime (by decide : Nat.Coprime (2 ^ 3) (3 ^ 1 * (5 ^ 1 * 7 ^ 1))),
        ratio_mul_coprime (by decide : Nat.Coprime (3 ^ 1) (5 ^ 1 * 7 ^ 1)),
        ratio_mul_coprime (by decide : Nat.Coprime (5 ^ 1) (7 ^ 1))]
      unfold ratio
      rw [sigma_prime_pow 2 3 Nat.prime_two, Nat.totient_prime_pow Nat.prime_two (by omega),
          sigma_prime_pow 3 1 Nat.prime_three, Nat.totient_prime_pow Nat.prime_three (by omega),
          sigma_prime_pow 5 1 (by norm_num), Nat.totient_prime_pow (by norm_num) (by omega),
          sigma_prime_pow 7 1 (by norm_num), Nat.totient_prime_pow (by norm_num) (by omega)]
      norm_num [Finset.sum_range_succ]
    have hlt840 := hrec.2 840 (by omega) ht840
    linarith
  exact (by decide : Nat.Coprime 30 7).mul_dvd_of_dvd_of_dvd h30 h7
