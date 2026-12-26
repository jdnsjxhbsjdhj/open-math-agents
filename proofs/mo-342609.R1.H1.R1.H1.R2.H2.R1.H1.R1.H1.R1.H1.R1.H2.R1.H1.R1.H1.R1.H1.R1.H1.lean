import OMAReductions.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy
-- Source: proofs/mo-342609.R1.H1.R1.H1.R2.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H1.R1.H2.lean

namespace OMA.P_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1

open ArithmeticFunction Finset

private def ratio (p e : ℕ) : ℚ :=
  (∑ j ∈ range (e + 1), (p : ℚ) ^ j) / (p : ℚ) ^ e

private theorem ratio_eq {p : ℕ} (hp : p.Prime) (e : ℕ) :
    ratio p e = (sigma 1 (p ^ e) : ℚ) / (p ^ e : ℚ) := by
  rw [sigma_one_apply_prime_pow hp]
  simp [ratio]

private theorem ratio_nonneg (p e : ℕ) : 0 ≤ ratio p e := by
  unfold ratio
  positivity

private theorem ratio_mono {p : ℕ} (hp : 0 < p) : Monotone (ratio p) := by
  apply monotone_nat_of_le_succ
  intro e
  have hpq : (p : ℚ) ≠ 0 := by exact_mod_cast hp.ne'
  have hstep : ratio p (e + 1) = ratio p e + 1 / (p : ℚ) ^ (e + 1) := by
    unfold ratio
    rw [sum_range_succ']
    simp only [pow_zero, pow_succ _ (_ : ℕ), ← sum_mul]
    field_simp
  rw [hstep]
  exact le_add_of_nonneg_right (by positivity)

private theorem ratio_le {p : ℕ} (hp : 1 < p) (e : ℕ) :
    ratio p e ≤ (p : ℚ) / ((p : ℚ) - 1) := by
  have hpq : (1 : ℚ) < p := by exact_mod_cast hp
  unfold ratio
  apply (div_le_div_iff₀ (by positivity) (by linarith)).mpr
  rw [geom_sum_mul, pow_succ]
  linarith

private theorem ratio_ge_one (p e : ℕ) (hp : 0 < p) : 1 ≤ ratio p e := by
  have h0 : ratio p 0 = 1 := by simp [ratio]
  rw [← h0]
  exact ratio_mono hp (Nat.zero_le e)

private theorem exponent_even {u p : ℕ} (hu : u ≠ 0) (hs : IsSquare u) :
    Even (u.factorization p) := by
  obtain ⟨r, hr⟩ := hs
  have hr0 : r ≠ 0 := by rintro rfl; simp at hr; exact hu hr
  rw [hr, Nat.factorization_mul hr0 hr0, Finsupp.add_apply]
  exact ⟨_, rfl⟩

private def targetRatio (s : Finset ℕ) : ℚ :=
  1 + ∏ p ∈ s, (1 - (p : ℚ)⁻¹)

private theorem ratio_product {u : ℕ} (hu : u ≠ 0)
    (heq : sigma 1 u = u + u.totient) :
    (∏ p ∈ u.primeFactors, ratio p (u.factorization p)) = targetRatio u.primeFactors := by
  have hs : sigma 1 u = ∏ p ∈ u.primeFactors, sigma 1 (p ^ u.factorization p) := by
    rw [isMultiplicative_sigma.multiplicative_factorization (sigma 1) hu]
    rfl
  have hprod : (∏ p ∈ u.primeFactors, ratio p (u.factorization p)) =
      (sigma 1 u : ℚ) / (u : ℚ) := by
    calc
      _ = ∏ p ∈ u.primeFactors,
          (sigma 1 (p ^ u.factorization p) : ℚ) / (p : ℚ) ^ u.factorization p :=
        Finset.prod_congr rfl (fun p hp => ratio_eq (Nat.prime_of_mem_primeFactors hp) _)
      _ = _ := by
        have hden : (∏ p ∈ u.primeFactors, (p : ℚ) ^ u.factorization p) = (u : ℚ) := by
          exact_mod_cast (Nat.prod_primeFactors_pow_factorization hu).symm
        have hnum : (∏ p ∈ u.primeFactors, (sigma 1 (p ^ u.factorization p) : ℚ)) =
            (sigma 1 u : ℚ) := by exact_mod_cast hs.symm
        rw [Finset.prod_div_distrib, hnum, hden]
  rw [hprod, heq, Nat.cast_add, add_div, div_self (by exact_mod_cast hu)]
  unfold targetRatio
  congr 1
  apply (div_eq_iff (by exact_mod_cast hu)).mpr
  rw [mul_comm]
  exact Nat.totient_eq_mul_prod_factors u

private theorem one_sub_inv_mono {a b : ℕ} (ha : 0 < a) (hab : a ≤ b) :
    (1 : ℚ) - (a : ℚ)⁻¹ ≤ 1 - (b : ℚ)⁻¹ := by
  have haq : (0 : ℚ) < a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  have hinv : (b : ℚ)⁻¹ ≤ (a : ℚ)⁻¹ := inv_anti₀ haq habq
  linarith

private theorem frac_div_sub_anti {a b : ℕ} (ha : 1 < a) (hab : a ≤ b) :
    (b : ℚ) / ((b : ℚ) - 1) ≤ (a : ℚ) / ((a : ℚ) - 1) := by
  have ha1 : (1 : ℚ) < a := by exact_mod_cast ha
  have habq : (a : ℚ) ≤ b := by exact_mod_cast hab
  rw [div_le_div_iff₀ (by linarith) (by linarith)]
  nlinarith

private theorem upper_quad_mono {p1 q1 p2 q2 : ℕ}
    (hp1 : 1 < p1) (hq1 : 1 < q1) (hp : p1 ≤ p2) (hq : q1 ≤ q2)
    (h : (385 * p1 * q1) * (385 * p1 * q1) ≤
      (240 * (p1 - 1) * (q1 - 1)) * (385 * p1 * q1 + 240 * (p1 - 1) * (q1 - 1))) :
    (385 * p2 * q2) * (385 * p2 * q2) ≤
      (240 * (p2 - 1) * (q2 - 1)) * (385 * p2 * q2 + 240 * (p2 - 1) * (q2 - 1)) := by
  have hp1_pos : (0 : ℚ) < p1 := by exact_mod_cast (by omega : 0 < p1)
  have hq1_pos : (0 : ℚ) < q1 := by exact_mod_cast (by omega : 0 < q1)
  have hp2_pos : (0 : ℚ) < p2 := by exact_mod_cast (by omega : 0 < p2)
  have hq2_pos : (0 : ℚ) < q2 := by exact_mod_cast (by omega : 0 < q2)
  have hq_nat : ((385 * p1 * q1 : ℕ) : ℚ) * ((385 * p1 * q1 : ℕ) : ℚ) ≤
      ((240 * (p1 - 1) * (q1 - 1) : ℕ) : ℚ) *
        (((385 * p1 * q1 : ℕ) : ℚ) + ((240 * (p1 - 1) * (q1 - 1) : ℕ) : ℚ)) := by
    exact_mod_cast h
  have hsub1p : ((p1 - 1 : ℕ) : ℚ) = (p1 : ℚ) - 1 := Nat.cast_sub (by omega)
  have hsub1q : ((q1 - 1 : ℕ) : ℚ) = (q1 : ℚ) - 1 := Nat.cast_sub (by omega)
  have hsub2p : ((p2 - 1 : ℕ) : ℚ) = (p2 : ℚ) - 1 := Nat.cast_sub (by omega)
  have hsub2q : ((q2 - 1 : ℕ) : ℚ) = (q2 : ℚ) - 1 := Nat.cast_sub (by omega)
  set r1 : ℚ := (240 / 385 : ℚ) * (1 - (p1 : ℚ)⁻¹) * (1 - (q1 : ℚ)⁻¹)
  set r2 : ℚ := (240 / 385 : ℚ) * (1 - (p2 : ℚ)⁻¹) * (1 - (q2 : ℚ)⁻¹)
  have h1p_nn : 0 ≤ 1 - (p1 : ℚ)⁻¹ := by
    have : (p1 : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ p1))
    linarith
  have h1q_nn : 0 ≤ 1 - (q1 : ℚ)⁻¹ := by
    have : (q1 : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast (by omega : 1 ≤ q1))
    linarith
  have h2p_nn : 0 ≤ 1 - (p2 : ℚ)⁻¹ := le_trans h1p_nn (one_sub_inv_mono (by omega) hp)
  have hr1_nn : 0 ≤ r1 := by dsimp [r1]; positivity
  have hr_le : r1 ≤ r2 := by
    dsimp [r1, r2]
    have hm1 := one_sub_inv_mono (by omega : 0 < p1) hp
    have hm2 := one_sub_inv_mono (by omega : 0 < q1) hq
    have hmul : (1 - (p1 : ℚ)⁻¹) * (1 - (q1 : ℚ)⁻¹) ≤ (1 - (p2 : ℚ)⁻¹) * (1 - (q2 : ℚ)⁻¹) :=
      mul_le_mul hm1 hm2 h1q_nn h2p_nn
    linarith
  have hr1_eq : r1 = ((240 * (p1 - 1) * (q1 - 1) : ℕ) : ℚ) / ((385 * p1 * q1 : ℕ) : ℚ) := by
    dsimp [r1]; push_cast [hsub1p, hsub1q]; field_simp
  have hr2_eq : r2 = ((240 * (p2 - 1) * (q2 - 1) : ℕ) : ℚ) / ((385 * p2 * q2 : ℕ) : ℚ) := by
    dsimp [r2]; push_cast [hsub2p, hsub2q]; field_simp
  have hP1 : (0 : ℚ) < ((385 * p1 * q1 : ℕ) : ℚ) := by push_cast; positivity
  have hP2 : (0 : ℚ) < ((385 * p2 * q2 : ℕ) : ℚ) := by push_cast; positivity
  have hr1_ge : 1 ≤ r1 * (1 + r1) := by
    rw [hr1_eq]
    have hdiv : 1 ≤ (((240 * (p1 - 1) * (q1 - 1) : ℕ) : ℚ) / ((385 * p1 * q1 : ℕ) : ℚ)) *
        (1 + ((240 * (p1 - 1) * (q1 - 1) : ℕ) : ℚ) / ((385 * p1 * q1 : ℕ) : ℚ)) := by
      field_simp
      linarith
    exact hdiv
  have hr2_ge : 1 ≤ r2 * (1 + r2) := by
    nlinarith
  rw [hr2_eq] at hr2_ge
  have hq2 : ((385 * p2 * q2 : ℕ) : ℚ) * ((385 * p2 * q2 : ℕ) : ℚ) ≤
      ((240 * (p2 - 1) * (q2 - 1) : ℕ) : ℚ) *
        (((385 * p2 * q2 : ℕ) : ℚ) + ((240 * (p2 - 1) * (q2 - 1) : ℕ) : ℚ)) := by
    have hP2sq : (0 : ℚ) < ((385 * p2 * q2 : ℕ) : ℚ) * ((385 * p2 * q2 : ℕ) : ℚ) := by positivity
    have := mul_le_mul_of_nonneg_right hr2_ge hP2sq.le
    field_simp at this
    linarith
  exact_mod_cast hq2

private def checkModRange (p qhi : ℕ) : Bool :=
  (List.range (qhi - p)).all fun i =>
    let q := p + 1 + i
    (385 * p * q + 240 * (p - 1) * (q - 1)) % 228691 != 0

private def smallPrimes : List ℕ := [97, 101, 103, 107, 109, 113]

private def midPrimes : List ℕ :=
  [127, 131, 137, 139, 149, 151, 157, 163, 167, 173, 179, 181, 191, 193, 197, 199, 211, 223, 227, 229]

private lemma small_primes_complete :
    ∀ k : Fin 17, Nat.Prime (97 + k.val) → (97 + k.val) ∈ smallPrimes := by
  decide +kernel

private lemma no_prime_114_126 :
    ∀ k : Fin 13, ¬ Nat.Prime (114 + k.val) := by
  decide +kernel

private lemma mid_primes_complete :
    ∀ k : Fin 106, Nat.Prime (127 + k.val) → (127 + k.val) ∈ midPrimes := by
  decide +kernel

private lemma check_small_ok :
    (smallPrimes.all fun p => checkModRange p 2795) = true := by
  decide +kernel

private lemma check_mid_ok :
    (midPrimes.all fun p => checkModRange p 1424) = true := by
  decide +kernel

private lemma mod_ne_zero_of_check {p q qhi : ℕ} (hpq : p < q) (hq : q ≤ qhi)
    (hok : checkModRange p qhi = true) :
    (385 * p * q + 240 * (p - 1) * (q - 1)) % 228691 ≠ 0 := by
  have hall := List.all_eq_true.mp hok (q - (p + 1)) (List.mem_range.mpr (by omega))
  have heq : p + 1 + (q - (p + 1)) = q := by omega
  simp only [heq, bne_iff_ne, ne_eq] at hall
  exact hall

private lemma prod_five_nat {p q : ℕ} (hp97 : 97 ≤ p) (hpq : p < q) (f : ℕ → ℕ) :
    ∏ r ∈ ({5, 7, 11, p, q} : Finset ℕ), f r = f 5 * f 7 * f 11 * f p * f q := by
  have h1 : (5 : ℕ) ∉ ({7, 11, p, q} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h2 : (7 : ℕ) ∉ ({11, p, q} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h3 : (11 : ℕ) ∉ ({p, q} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h4 : p ∉ ({q} : Finset ℕ) := by simp only [mem_singleton]; omega
  rw [prod_insert h1, prod_insert h2, prod_insert h3, prod_insert h4, prod_singleton]
  ring

private lemma prod_five_rat {p q : ℕ} (hp97 : 97 ≤ p) (hpq : p < q) (f : ℕ → ℚ) :
    ∏ r ∈ ({5, 7, 11, p, q} : Finset ℕ), f r = f 5 * f 7 * f 11 * f p * f q := by
  have h1 : (5 : ℕ) ∉ ({7, 11, p, q} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h2 : (7 : ℕ) ∉ ({11, p, q} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h3 : (11 : ℕ) ∉ ({p, q} : Finset ℕ) := by simp only [mem_insert, mem_singleton]; omega
  have h4 : p ∉ ({q} : Finset ℕ) := by simp only [mem_singleton]; omega
  rw [prod_insert h1, prod_insert h2, prod_insert h3, prod_insert h4, prod_singleton]
  ring

private lemma case_e7_eq_2 {p q e5 e11 ep eq : ℕ}
    (hp_prime : p.Prime) (hq_prime : q.Prime) (hp97 : 97 ≤ p)
    (ht : ratio 5 e5 * ratio 7 2 * ratio 11 e11 * ratio p ep * ratio q eq =
      1 + (48 / 77 : ℚ) * (1 - (p : ℚ)⁻¹) * (1 - (q : ℚ)⁻¹)) :
    q ≤ 2795 := by
  by_contra! hq2796
  have h5_le : ratio 5 e5 ≤ (5 : ℚ) / 4 :=
    (ratio_le (by omega : 1 < 5) e5).trans (by norm_num)
  have h7_eq : ratio 7 2 = 57 / 49 := by
    unfold ratio; norm_num [Finset.sum_range_succ]
  have h11_le : ratio 11 e11 ≤ (11 : ℚ) / 10 :=
    (ratio_le (by omega : 1 < 11) e11).trans (by norm_num)
  have hp_le : ratio p ep ≤ (97 : ℚ) / 96 :=
    ((ratio_le hp_prime.one_lt _).trans (frac_div_sub_anti (by omega : 1 < 97) hp97)).trans (by norm_num)
  have hq_le' : ratio q eq ≤ (2796 : ℚ) / 2795 :=
    ((ratio_le hq_prime.one_lt _).trans (frac_div_sub_anti (by omega : 1 < 2796) hq2796)).trans (by norm_num)
  have hlhs_le : ratio 5 e5 * ratio 7 2 * ratio 11 e11 * ratio p ep * ratio q eq ≤
      (5 / 4 : ℚ) * (57 / 49) * (11 / 10) * (97 / 96) * (2796 / 2795) := by
    have h12 : ratio 5 e5 * ratio 7 2 ≤ (5 / 4 : ℚ) * (57 / 49) := by
      rw [h7_eq]; exact mul_le_mul_of_nonneg_right h5_le (by norm_num)
    have h123 : ratio 5 e5 * ratio 7 2 * ratio 11 e11 ≤
        (5 / 4 : ℚ) * (57 / 49) * (11 / 10) :=
      mul_le_mul h12 h11_le (ratio_nonneg 11 e11) (by norm_num)
    have h1234 : ratio 5 e5 * ratio 7 2 * ratio 11 e11 * ratio p ep ≤
        (5 / 4 : ℚ) * (57 / 49) * (11 / 10) * (97 / 96) :=
      mul_le_mul h123 hp_le (ratio_nonneg p ep) (by norm_num)
    exact mul_le_mul h1234 hq_le' (ratio_nonneg q eq) (by norm_num)
  have hrhs_ge : 1 + (48 / 77 : ℚ) * (1 - (97 : ℚ)⁻¹) * (1 - (2796 : ℚ)⁻¹) ≤
      1 + (48 / 77 : ℚ) * (1 - (p : ℚ)⁻¹) * (1 - (q : ℚ)⁻¹) := by
    have hm1 := one_sub_inv_mono (by omega : 0 < 97) hp97
    have hm2 := one_sub_inv_mono (by omega : 0 < 2796) hq2796
    have hmul : (1 - (97 : ℚ)⁻¹) * (1 - (2796 : ℚ)⁻¹) ≤ (1 - (p : ℚ)⁻¹) * (1 - (q : ℚ)⁻¹) :=
      mul_le_mul hm1 hm2 (by norm_num) (le_trans (by norm_num) hm1)
    linarith
  have hgap : (5 / 4 : ℚ) * (57 / 49) * (11 / 10) * (97 / 96) * (2796 / 2795) <
      1 + (48 / 77 : ℚ) * (1 - (97 : ℚ)⁻¹) * (1 - (2796 : ℚ)⁻¹) := by norm_num
  linarith

private lemma case_e7_ge_4 {p q e5 e7 e11 ep eq : ℕ}
    (hp_prime : p.Prime) (hq_prime : q.Prime) (hp113 : p ≤ 113)
    (he5 : 4 ≤ e5) (he7 : 4 ≤ e7) (he11 : 4 ≤ e11) (hep : 2 ≤ ep)
    (ht : ratio 5 e5 * ratio 7 e7 * ratio 11 e11 * ratio p ep * ratio q eq =
      1 + (48 / 77 : ℚ) * (1 - (p : ℚ)⁻¹) * (1 - (q : ℚ)⁻¹)) :
    False := by
  have h5_ge : (781 / 625 : ℚ) ≤ ratio 5 e5 := by
    have hval : ratio 5 4 = 781 / 625 := by unfold ratio; norm_num [Finset.sum_range_succ]
    rw [← hval]; exact ratio_mono (by omega) he5
  have h7_ge : (2801 / 2401 : ℚ) ≤ ratio 7 e7 := by
    have hval : ratio 7 4 = 2801 / 2401 := by unfold ratio; norm_num [Finset.sum_range_succ]
    rw [← hval]; exact ratio_mono (by omega) he7
  have h11_ge : (16105 / 14641 : ℚ) ≤ ratio 11 e11 := by
    have hval : ratio 11 4 = 16105 / 14641 := by unfold ratio; norm_num [Finset.sum_range_succ]
    rw [← hval]; exact ratio_mono (by omega) he11
  have hp_ge : (12883 / 12769 : ℚ) ≤ ratio p ep := by
    have h2 := ratio_mono hp_prime.pos hep
    have hrat2 : ratio p 2 = 1 + (p : ℚ)⁻¹ + ((p : ℚ)⁻¹) ^ 2 := by
      unfold ratio
      have hp0 : (p : ℚ) ≠ 0 := by exact_mod_cast hp_prime.ne_zero
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add]
      field_simp
      ring
    have hinv : (113 : ℚ)⁻¹ ≤ (p : ℚ)⁻¹ := inv_anti₀ (by exact_mod_cast hp_prime.pos) (by exact_mod_cast hp113)
    have hinv2 : ((113 : ℚ)⁻¹) ^ 2 ≤ ((p : ℚ)⁻¹) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) hinv 2
    have hnum : (12883 / 12769 : ℚ) = 1 + (113 : ℚ)⁻¹ + ((113 : ℚ)⁻¹) ^ 2 := by norm_num
    linarith
  have hq_ge : (1 : ℚ) ≤ ratio q eq := ratio_ge_one q eq hq_prime.pos
  have hlhs_ge : (781 / 625 : ℚ) * (2801 / 2401) * (16105 / 14641) * (12883 / 12769) ≤
      ratio 5 e5 * ratio 7 e7 * ratio 11 e11 * ratio p ep * ratio q eq := by
    have h12 : (781 / 625 : ℚ) * (2801 / 2401) ≤ ratio 5 e5 * ratio 7 e7 :=
      mul_le_mul h5_ge h7_ge (by norm_num) (le_trans (by norm_num) h5_ge)
    have h123 : (781 / 625 : ℚ) * (2801 / 2401) * (16105 / 14641) ≤
        ratio 5 e5 * ratio 7 e7 * ratio 11 e11 :=
      mul_le_mul h12 h11_ge (by norm_num) (le_trans (by norm_num) h12)
    have h1234 : (781 / 625 : ℚ) * (2801 / 2401) * (16105 / 14641) * (12883 / 12769) ≤
        ratio 5 e5 * ratio 7 e7 * ratio 11 e11 * ratio p ep :=
      mul_le_mul h123 hp_ge (by norm_num) (le_trans (by norm_num) h123)
    have h12345 := mul_le_mul h1234 hq_ge (by norm_num) (le_trans (by norm_num) h1234)
    linarith
  have hrhs_le : 1 + (48 / 77 : ℚ) * (1 - (p : ℚ)⁻¹) * (1 - (q : ℚ)⁻¹) ≤
      1 + (48 / 77 : ℚ) * (1 - (113 : ℚ)⁻¹) := by
    have hmp := one_sub_inv_mono hp_prime.pos hp113
    have hqpos : (0 : ℚ) < (q : ℚ)⁻¹ := inv_pos.mpr (by exact_mod_cast hq_prime.pos)
    have hq1 : 1 - (q : ℚ)⁻¹ ≤ 1 := by linarith
    have hq_nn : 0 ≤ 1 - (q : ℚ)⁻¹ := by
      have : (q : ℚ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hq_prime.one_lt.le)
      linarith
    have hmul : (1 - (p : ℚ)⁻¹) * (1 - (q : ℚ)⁻¹) ≤ (1 - (113 : ℚ)⁻¹) * 1 :=
      mul_le_mul hmp hq1 hq_nn (by norm_num)
    linarith
  have hgap : 1 + (48 / 77 : ℚ) * (1 - (113 : ℚ)⁻¹) <
      (781 / 625 : ℚ) * (2801 / 2401) * (16105 / 14641) * (12883 / 12769) := by norm_num
  linarith

theorem solve :
    OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro u ho hs u1 u2 u3 h5 u4 h7 u5 h11 u6 u7 hup u8 u9 h11mod u10 ⟨u11, h3221, u12⟩ ⟨h5mod, u13⟩ h97 h71 hcard heq
  clear u1 u2 u3 u4 u5 u6 u7 u8 u9 u10 u11 u12 u13
  have hu : u ≠ 0 := by rintro rfl; exact absurd ho (by decide)
  have m5 := Nat.mem_primeFactors.mpr ⟨by norm_num, h5, hu⟩
  have m7 := Nat.mem_primeFactors.mpr ⟨by norm_num, h7, hu⟩
  have m11 := Nat.mem_primeFactors.mpr ⟨by norm_num, h11, hu⟩
  have hsub3 : ({5, 7, 11} : Finset ℕ) ⊆ u.primeFactors := by
    intro x hx; simp only [mem_insert, mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have hcard_sdiff : (u.primeFactors \ {5, 7, 11}).card = 2 := by
    rw [card_sdiff_of_subset hsub3, hcard]; decide
  obtain ⟨a, b, hab, hsdiff⟩ := Finset.card_eq_two.mp hcard_sdiff
  obtain ⟨p, q, hpq, hsdiff_pq⟩ : ∃ p q, p < q ∧ u.primeFactors \ {5, 7, 11} = {p, q} := by
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · exact ⟨a, b, hlt, hsdiff⟩
    · exact ⟨b, a, hlt, by rw [hsdiff, pair_comm]⟩
  have mp : p ∈ u.primeFactors := (mem_sdiff.mp (hsdiff_pq ▸ mem_insert_self p {q})).1
  have mq : q ∈ u.primeFactors := (mem_sdiff.mp (hsdiff_pq ▸ mem_insert_of_mem (mem_singleton_self q))).1
  have hp_not3 : p ∉ ({5, 7, 11} : Finset ℕ) := (mem_sdiff.mp (hsdiff_pq ▸ mem_insert_self p {q})).2
  have hp_prime : p.Prime := Nat.prime_of_mem_primeFactors mp
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors mq
  have hp97 : 97 ≤ p := by
    rcases h97 p mp with rfl | rfl | rfl | h
    · exact (hp_not3 (by decide)).elim
    · exact (hp_not3 (by decide)).elim
    · exact (hp_not3 (by decide)).elim
    · exact h
  have hsupp : u.primeFactors = {5, 7, 11, p, q} := by
    ext x
    constructor
    · intro hx
      by_cases hx3 : x ∈ ({5, 7, 11} : Finset ℕ)
      · simp only [mem_insert, mem_singleton] at hx3 ⊢
        rcases hx3 with rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
      · have hxs : x ∈ u.primeFactors \ {5, 7, 11} := mem_sdiff.mpr ⟨hx, hx3⟩
        rw [hsdiff_pq, mem_insert, mem_singleton] at hxs
        simp only [mem_insert, mem_singleton]
        rcases hxs with rfl | rfl
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
        · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · intro hx
      simp only [mem_insert, mem_singleton] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption
  have hP : ∏ r ∈ u.primeFactors, r = 385 * p * q := by
    rw [hsupp, prod_five_nat hp97 hpq (fun r => r)]
  have hPhi : ∏ r ∈ u.primeFactors, (r - 1) = 240 * (p - 1) * (q - 1) := by
    rw [hsupp, prod_five_nat hp97 hpq (fun r => r - 1)]
  rw [hP, hPhi] at hup h71 h3221
  have h228691 : 228691 ∣ 385 * p * q + 240 * (p - 1) * (q - 1) := by
    have hcop : Nat.Coprime 71 3221 := by decide
    simpa [show 71 * 3221 = 228691 by norm_num] using hcop.mul_dvd_of_dvd_of_dvd h71 h3221
  have hmod0 : (385 * p * q + 240 * (p - 1) * (q - 1)) % 228691 = 0 :=
    Nat.mod_eq_zero_of_dvd h228691
  have hp_lt233 : p < 233 := by
    by_contra! hp233
    have hbase : (385 * 233 * 234) * (385 * 233 * 234) ≤
        (240 * (233 - 1) * (234 - 1)) * (385 * 233 * 234 + 240 * (233 - 1) * (234 - 1)) := by
      norm_num
    have hge := upper_quad_mono (by omega : 1 < 233) (by omega : 1 < 234) hp233 (by omega : 234 ≤ q) hbase
    omega
  by_cases hp113 : p ≤ 113
  · have hsm : p ∈ smallPrimes := by
      have hk := small_primes_complete ⟨p - 97, by omega⟩
      have hidx : 97 + (p - 97) = p := by omega
      rw [hidx] at hk
      exact hk hp_prime
    have hexp (r : ℕ) (hr : r ∈ u.primeFactors) :
        2 ≤ u.factorization r ∧ (u.factorization r ≠ 2 → 4 ≤ u.factorization r) := by
      change r ∈ u.factorization.support at hr
      have hpos : 0 < u.factorization r := Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp hr)
      obtain ⟨t, ht⟩ := exponent_even hu hs (p := r)
      omega
    have ht := ratio_product hu heq
    have ht_eq : targetRatio u.primeFactors =
        1 + (48 / 77 : ℚ) * (1 - (p : ℚ)⁻¹) * (1 - (q : ℚ)⁻¹) := by
      unfold targetRatio
      rw [hsupp, prod_five_rat hp97 hpq (fun r => 1 - (r : ℚ)⁻¹)]
      norm_num
    have hprod_eq : ∏ r ∈ u.primeFactors, ratio r (u.factorization r) =
        ratio 5 (u.factorization 5) * ratio 7 (u.factorization 7) *
          ratio 11 (u.factorization 11) * ratio p (u.factorization p) *
          ratio q (u.factorization q) := by
      rw [hsupp, prod_five_rat hp97 hpq (fun r => ratio r (u.factorization r))]
    rw [hprod_eq, ht_eq] at ht
    by_cases he7 : u.factorization 7 = 2
    · rw [he7] at ht
      have hq_le : q ≤ 2795 := case_e7_eq_2 hp_prime hq_prime hp97 ht
      exact mod_ne_zero_of_check hpq hq_le (List.all_eq_true.mp check_small_ok p hsm) hmod0
    · exact case_e7_ge_4 hp_prime hq_prime hp113 (by omega) ((hexp 7 m7).2 he7)
        (by omega) (hexp p mp).1 ht
  · have hp127 : 127 ≤ p := by
      by_contra! hp_lt127
      have hnp := no_prime_114_126 ⟨p - 114, by omega⟩
      have hidx : 114 + (p - 114) = p := by omega
      rw [hidx] at hnp
      exact hnp hp_prime
    have hq1424 : q ≤ 1424 := by
      by_contra! hq1425
      have hbase : (385 * 127 * 1425) * (385 * 127 * 1425) ≤
          (240 * (127 - 1) * (1425 - 1)) * (385 * 127 * 1425 + 240 * (127 - 1) * (1425 - 1)) := by
        norm_num
      have hge := upper_quad_mono (by omega : 1 < 127) (by omega : 1 < 1425) hp127 hq1425 hbase
      omega
    have hmid : p ∈ midPrimes := by
      have hk := mid_primes_complete ⟨p - 127, by omega⟩
      have hidx : 127 + (p - 127) = p := by omega
      rw [hidx] at hk
      exact hk hp_prime
    exact mod_ne_zero_of_check hpq hq1424 (List.all_eq_true.mp check_mid_ok p hmid) hmod0

end OMA.P_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1

theorem OMA.solution :
    OMA.R_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 :=
  OMA.P_mo_342609_R1_H1_R1_H1_R2_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H1.solve
