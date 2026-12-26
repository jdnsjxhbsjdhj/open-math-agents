import OMAReductions.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.NumberTheory.LucasPrimality

-- Reduction Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1.H2.R1
-- Splits step H2 of Erdos1052.erdos_1052.R1.H2.R1.H1.R1.H1.R1.H1.R1.H2.R1.H2.R1
-- (3 is the only repeated odd prime of the unitary perfect number n, its exponent is 7, a = padicValNat 2 n >= 262, a = 4 mod 8, and a avoids the classes excluded there)
-- by whether a = padicValNat 2 n is an odd multiple of 292 (the smallest class d = 4 mod 8 that is still open),
-- with new excluded classes proved below. Proving H1 and H2 proves the step.
--
-- Notation as in the parent files: a is an ODD MULTIPLE of d when a mod 2d = d; then 2^d + 1 divides 2^a + 1.
-- Balance equation: (2^a + 1)(3^7 + 1) prod (p + 1) = 2^(a+1) 3^7 prod p over the simple primes p.
-- Since a = 4 mod 8, only classes d = 4 mod 8 matter. Writing d = 4k, the parent's list of excluded d
-- becomes the list of k in the hypotheses below (a mod 8k <> 4k), which leaves room for the new classes.
--
-- PROVED BELOW (no hypothesis needed), by the forced-root method of the parent files (shared lemmas reused):
--   x53_sieve: a is no odd multiple of any of 67 new values d = 4 mod 8, 16004 <= d <= 24268,
--   none of them an odd multiple of a class excluded by the parent or of an earlier new one.
--   Each case: primes q of 2^d + 1 (and of 3^7 + 1) other than 3 are simple primes of n, odd primes other than 3
--   of q + 1 are simple again, and the chain ends in more than 7 factors of 3 on the left (15), a prime with two sources (23), a prime dividing both 2^d+1 and some p+1 (8), a square dividing some p+1 (20), a prime dividing both 3^7+1 and some p+1 (1).
--   All primes used are below 4.3 * 10^7 (norm_num checks them). The comment on each case names the contradiction.
--   main: the parent's list and the new classes give every k listed (checked by decide +kernel), then the case split.
--
-- H1 (OPEN): a mod 584 = 292.   H2 (OPEN): a mod 584 <> 292.
-- Both keep all parent conditions (the parent's list in the shorter form) and add the new classes.
-- No known unitary perfect number satisfies the hypotheses of the step.

namespace OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1 hiding H1 H2 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1 hiding H1 H2 H3 main
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1 hiding H1 H2 H3 main

-- H1: a is bounded when a mod 584 = 292.
def H1 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 584 = 292 →
    (∀ k ∈ ({67, 71, 79, 97, 103, 107, 109, 113, 127, 137, 151, 157, 163, 181, 197, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 547, 571, 577, 587, 593, 599, 607, 617} ∪
      {631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 811, 821, 823, 829, 853, 857, 907, 911, 937, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279} ∪
      {1297, 1301, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083} ∪
      {2099, 2113, 2131, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2633, 2647, 2671, 2683, 2699, 2719, 2729, 2731, 2789, 2791, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953} ∪
      {3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3691, 3701, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931} ∪
      {3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523, 4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969} ∪
      {5023, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n ≤ A

-- H2: a is bounded when a mod 584 <> 292.
def H2 : Prop :=
  ∃ A : ℕ, ∀ n : ℕ, Erdos1052.IsUnitaryPerfect n →
    (∀ p, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3) →
    n.factorization 3 = 7 →
    262 ≤ padicValNat 2 n →
    padicValNat 2 n % 8 = 4 →
    (∀ d, 10 ≤ d → d ≤ 257 → d ∉ ({11, 13} : Finset ℕ) → padicValNat 2 n % (2 * d) ≠ d) →
    padicValNat 2 n % 584 ≠ 292 →
    (∀ k ∈ ({67, 71, 79, 97, 103, 107, 109, 113, 127, 137, 151, 157, 163, 181, 197, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 547, 571, 577, 587, 593, 599, 607, 617} ∪
      {631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 811, 821, 823, 829, 853, 857, 907, 911, 937, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279} ∪
      {1297, 1301, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083} ∪
      {2099, 2113, 2131, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2633, 2647, 2671, 2683, 2699, 2719, 2729, 2731, 2789, 2791, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953} ∪
      {3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3691, 3701, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931} ∪
      {3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523, 4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969} ∪
      {5023, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k) →
    padicValNat 2 n ≤ A

-- Section 1. The new sieve.

theorem x53_c0 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({16004, 16012, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16532, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564, 17764, 17788, 17804, 17828} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16004) h  -- d = 16004: 3^8 | (2^16004+1) prod (p+1), p in {17, 128033, 137, 593}
    rw [show (2:ℕ) ^ 16004 = (2 ^ 200) ^ 80 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g128033 : 128033 ∈ P := S2 128033 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 128033 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g2371 : 2371 ∈ P := S1 2371 (by norm_num) (by norm_num) (hnz (by norm_num)) 128033 g128033 (by norm_num)
    have g593 : 593 ∈ P := S1 593 (by norm_num) (by norm_num) (hnz (by norm_num)) 2371 g2371 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g128033 (by simp) (by norm_num : 3 ^ 3 ∣ 128033 + 1)
    have b3 := bud_cons b2 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b4 := bud_cons b3 g593 (by simp) (by norm_num : 3 ^ 3 ∣ 593 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16012) h  -- d = 16012: 3^8 | (2^16012+1) prod (p+1), p in {17, 19854881, 122561}
    rw [show (2:ℕ) ^ 16012 = (2 ^ 200) ^ 80 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g19854881 : 19854881 ∈ P := S2 19854881 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 19854881 (by norm_num))
    have g122561 : 122561 ∈ P := S1 122561 (by norm_num) (by norm_num) (hnz (by norm_num)) 19854881 g19854881 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g19854881 (by simp) (by norm_num : 3 ^ 4 ∣ 19854881 + 1)
    have b3 := bud_cons b2 g122561 (by simp) (by norm_num : 3 ^ 2 ∣ 122561 + 1)
    exact budget_kernel3 hP h3P E b3.1 ((pow_dvd_pow 3 (by norm_num)).trans b3.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16028) h  -- d = 16028: 5 | 577009+1, 229+1
    rw [show (2:ℕ) ^ 16028 = (2 ^ 200) ^ 80 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1154017 : 1154017 ∈ P := S2 1154017 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1154017 (by norm_num))
    have g577009 : 577009 ∈ P := S1 577009 (by norm_num) (by norm_num) (hnz (by norm_num)) 1154017 g1154017 (by norm_num)
    have g8243 : 8243 ∈ P := S1 8243 (by norm_num) (by norm_num) (hnz (by norm_num)) 577009 g577009 (by norm_num)
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 8243 g8243 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 577009 g577009 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16052) h  -- d = 16052: 3^8 | (2^16052+1) prod (p+1), p in {17, 37882721, 6313787, 137}
    rw [show (2:ℕ) ^ 16052 = (2 ^ 200) ^ 80 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g37882721 : 37882721 ∈ P := S2 37882721 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 37882721 (by norm_num))
    have g6313787 : 6313787 ∈ P := S1 6313787 (by norm_num) (by norm_num) (hnz (by norm_num)) 37882721 g37882721 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g37882721 (by simp) (by norm_num : 3 ^ 1 ∣ 37882721 + 1)
    have b3 := bud_cons b2 g6313787 (by simp) (by norm_num : 3 ^ 4 ∣ 6313787 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16108) h  -- d = 16108: 5^2 | 7345249+1
    rw [show (2:ℕ) ^ 16108 = (2 ^ 200) ^ 80 * 2 ^ 108 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 108 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g7345249 : 7345249 ∈ P := S2 7345249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7345249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7345249 g7345249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16196) h  -- d = 16196: 23 | 1295681+1, 229+1
    rw [show (2:ℕ) ^ 16196 = (2 ^ 200) ^ 80 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 80 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1295681 : 1295681 ∈ P := S2 1295681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1295681 (by norm_num))
    have g229 : 229 ∈ P := S1 229 (by norm_num) (by norm_num) (hnz (by norm_num)) 1295681 g1295681 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 1295681 g1295681 229 g229 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16292) h  -- d = 16292: 5 | 1368529+1, 1279+1
    rw [show (2:ℕ) ^ 16292 = (2 ^ 200) ^ 81 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1368529 : 1368529 ∈ P := S2 1368529 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1368529 (by norm_num))
    have g1279 : 1279 ∈ P := S1 1279 (by norm_num) (by norm_num) (hnz (by norm_num)) 1368529 g1368529 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1368529 g1368529 1279 g1279 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16372) h  -- d = 16372: 5^2 | 1496149+1
    rw [show (2:ℕ) ^ 16372 = (2 ^ 200) ^ 81 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 81 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g38899873 : 38899873 ∈ P := S2 38899873 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 38899873 (by norm_num))
    have g1496149 : 1496149 ∈ P := S1 1496149 (by norm_num) (by norm_num) (hnz (by norm_num)) 38899873 g38899873 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1496149 g1496149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16444) h  -- d = 16444: 5 | 855089+1, 19+1
    rw [show (2:ℕ) ^ 16444 = (2 ^ 200) ^ 82 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g855089 : 855089 ∈ P := S2 855089 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 855089 (by norm_num))
    have g65777 : 65777 ∈ P := S2 65777 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 65777 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 65777 g65777 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 855089 g855089 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16532) h  -- d = 16532: 3^8 | (2^16532+1) prod (p+1), p in {17, 330641, 137, 23}
    rw [show (2:ℕ) ^ 16532 = (2 ^ 200) ^ 82 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 82 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g330641 : 330641 ∈ P := S2 330641 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 330641 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g330641 (by simp) (by norm_num : 3 ^ 4 ∣ 330641 + 1)
    have b3 := bud_cons b2 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b4 := bud_cons b3 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16612) h  -- d = 16612: 5^2 | 66449+1
    rw [show (2:ℕ) ^ 16612 = (2 ^ 200) ^ 83 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g66449 : 66449 ∈ P := S2 66449 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 66449 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 66449 g66449 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16628) h  -- d = 16628: 43 | 332561+1, 1289+1
    rw [show (2:ℕ) ^ 16628 = (2 ^ 200) ^ 83 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 83 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g332561 : 332561 ∈ P := S2 332561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 332561 (by norm_num))
    have g1289 : 1289 ∈ P := S1 1289 (by norm_num) (by norm_num) (hnz (by norm_num)) 332561 g332561 (by norm_num)
    exact absurd (S3 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 332561 g332561 1289 g1289 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16804) h  -- d = 16804: 5^2 | 5242849+1
    rw [show (2:ℕ) ^ 16804 = (2 ^ 200) ^ 84 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5242849 : 5242849 ∈ P := S2 5242849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5242849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5242849 g5242849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16844) h  -- d = 16844: 19 | 37+1, 607+1
    rw [show (2:ℕ) ^ 16844 = (2 ^ 200) ^ 84 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g134753 : 134753 ∈ P := S2 134753 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 134753 (by norm_num))
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 134753 g134753 (by norm_num)
    have g607 : 607 ∈ P := S1 607 (by norm_num) (by norm_num) (hnz (by norm_num)) 134753 g134753 (by norm_num)
    exact absurd (S3 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 607 g607 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16916) h  -- d = 16916: 5 | 135329+1, 19+1
    rw [show (2:ℕ) ^ 16916 = (2 ^ 200) ^ 84 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g135329 : 135329 ∈ P := S2 135329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 135329 (by norm_num))
    have g2029921 : 2029921 ∈ P := S2 2029921 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2029921 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2029921 g2029921 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 135329 g135329 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 16972) h  -- d = 16972: 5 | 45259+1, 19+1
    rw [show (2:ℕ) ^ 16972 = (2 ^ 200) ^ 84 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 84 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g271553 : 271553 ∈ P := S2 271553 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 271553 (by norm_num))
    have g45259 : 45259 ∈ P := S1 45259 (by norm_num) (by norm_num) (hnz (by norm_num)) 271553 g271553 (by norm_num)
    have g73 : 73 ∈ P := S1 73 (by norm_num) (by norm_num) (hnz (by norm_num)) 45259 g45259 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 73 g73 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 45259 g45259 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17084) h  -- d = 17084: 31 | 2460097+1, 39679+1
    rw [show (2:ℕ) ^ 17084 = (2 ^ 200) ^ 85 * 2 ^ 84 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 85 * 2 ^ 84 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2460097 : 2460097 ∈ P := S2 2460097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2460097 (by norm_num))
    have g39679 : 39679 ∈ P := S1 39679 (by norm_num) (by norm_num) (hnz (by norm_num)) 2460097 g2460097 (by norm_num)
    exact absurd (S3 31 (by norm_num) (by norm_num) (hnz (by norm_num)) 2460097 g2460097 39679 g39679 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17428) h  -- d = 17428: 5 | 739+1, 19+1
    rw [show (2:ℕ) ^ 17428 = (2 ^ 200) ^ 87 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g418273 : 418273 ∈ P := S2 418273 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 418273 (by norm_num))
    have g739 : 739 ∈ P := S1 739 (by norm_num) (by norm_num) (hnz (by norm_num)) 418273 g418273 (by norm_num)
    have g37 : 37 ∈ P := S1 37 (by norm_num) (by norm_num) (hnz (by norm_num)) 739 g739 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 37 g37 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 739 g739 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17452) h  -- d = 17452: 5 | 69809+1, 179+1
    rw [show (2:ℕ) ^ 17452 = (2 ^ 200) ^ 87 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g69809 : 69809 ∈ P := S2 69809 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 69809 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 69809 g69809 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 69809 g69809 179 g179 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17492) h  -- d = 17492: 3^8 | (2^17492+1) prod (p+1), p in {17, 8326193, 53, 26183, 137}
    rw [show (2:ℕ) ^ 17492 = (2 ^ 200) ^ 87 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g8326193 : 8326193 ∈ P := S2 8326193 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 8326193 (by norm_num))
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 8326193 g8326193 (by norm_num)
    have g26183 : 26183 ∈ P := S1 26183 (by norm_num) (by norm_num) (hnz (by norm_num)) 8326193 g8326193 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g8326193 (by simp) (by norm_num : 3 ^ 1 ∣ 8326193 + 1)
    have b3 := bud_cons b2 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    have b4 := bud_cons b3 g26183 (by simp) (by norm_num : 3 ^ 1 ∣ 26183 + 1)
    have b5 := bud_cons b4 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17564) h  -- d = 17564: 5^2 | 499+1
    rw [show (2:ℕ) ^ 17564 = (2 ^ 200) ^ 87 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 87 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4426129 : 4426129 ∈ P := S2 4426129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4426129 (by norm_num))
    have g499 : 499 ∈ P := S1 499 (by norm_num) (by norm_num) (hnz (by norm_num)) 4426129 g4426129 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 499 g499 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17764) h  -- d = 17764: 17 | 2^17764+1, 271+1
    rw [show (2:ℕ) ^ 17764 = (2 ^ 200) ^ 88 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g710561 : 710561 ∈ P := S2 710561 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 710561 (by norm_num))
    have g271 : 271 ∈ P := S1 271 (by norm_num) (by norm_num) (hnz (by norm_num)) 710561 g710561 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 271 g271 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17788) h  -- d = 17788: 3^8 | (2^17788+1) prod (p+1), p in {17, 2205713, 52517, 137, 8753, 23, 5}
    rw [show (2:ℕ) ^ 17788 = (2 ^ 200) ^ 88 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 88 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g2205713 : 2205713 ∈ P := S2 2205713 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2205713 (by norm_num))
    have g52517 : 52517 ∈ P := S1 52517 (by norm_num) (by norm_num) (hnz (by norm_num)) 2205713 g2205713 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g8753 : 8753 ∈ P := S1 8753 (by norm_num) (by norm_num) (hnz (by norm_num)) 52517 g52517 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g1459 : 1459 ∈ P := S1 1459 (by norm_num) (by norm_num) (hnz (by norm_num)) 8753 g8753 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 1459 g1459 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g2205713 (by simp) (by norm_num : 3 ^ 1 ∣ 2205713 + 1)
    have b3 := bud_cons b2 g52517 (by simp) (by norm_num : 3 ^ 1 ∣ 52517 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g8753 (by simp) (by norm_num : 3 ^ 1 ∣ 8753 + 1)
    have b6 := bud_cons b5 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b7 := bud_cons b6 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17804) h  -- d = 17804: 7 | 569729+1, 41+1
    rw [show (2:ℕ) ^ 17804 = (2 ^ 200) ^ 89 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g569729 : 569729 ∈ P := S2 569729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 569729 (by norm_num))
    have g142433 : 142433 ∈ P := S2 142433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 142433 (by norm_num))
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 142433 g142433 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 569729 g569729 41 g41 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 17828) h  -- d = 17828: 547 | 3^7+1, 122527+1
    rw [show (2:ℕ) ^ 17828 = (2 ^ 200) ^ 89 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 89 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13477969 : 13477969 ∈ P := S2 13477969 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13477969 (by norm_num))
    have g122527 : 122527 ∈ P := S1 122527 (by norm_num) (by norm_num) (hnz (by norm_num)) 13477969 g13477969 (by norm_num)
    exact S8 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num) 122527 g122527 (by norm_num)

theorem x53_c1 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({18092, 18188, 18364, 18388, 18572, 18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20452, 20476, 20836, 20924, 21092, 21292, 21332, 21628, 21748, 21932} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18092) h  -- d = 18092: 17 | 2^18092+1, 144737+1
    rw [show (2:ℕ) ^ 18092 = (2 ^ 200) ^ 90 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 90 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g144737 : 144737 ∈ P := S2 144737 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 144737 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 144737 g144737 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18188) h  -- d = 18188: 5^2 | 5383649+1
    rw [show (2:ℕ) ^ 18188 = (2 ^ 200) ^ 90 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 90 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g5383649 : 5383649 ∈ P := S2 5383649 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 5383649 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 5383649 g5383649 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18364) h  -- d = 18364: 3^8 | (2^18364+1) prod (p+1), p in {17, 5, 22037, 137, 23, 11, 167}
    rw [show (2:ℕ) ^ 18364 = (2 ^ 200) ^ 91 * 2 ^ 164 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 164 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g220369 : 220369 ∈ P := S2 220369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 220369 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 220369 g220369 (by norm_num)
    have g22037 : 22037 ∈ P := S1 22037 (by norm_num) (by norm_num) (hnz (by norm_num)) 220369 g220369 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g3673 : 3673 ∈ P := S1 3673 (by norm_num) (by norm_num) (hnz (by norm_num)) 22037 g22037 (by norm_num)
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3673 g3673 (by norm_num)
    have g167 : 167 ∈ P := S1 167 (by norm_num) (by norm_num) (hnz (by norm_num)) 3673 g3673 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b3 := bud_cons b2 g22037 (by simp) (by norm_num : 3 ^ 1 ∣ 22037 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b5 := bud_cons b4 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b6 := bud_cons b5 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    have b7 := bud_cons b6 g167 (by simp) (by norm_num : 3 ^ 1 ∣ 167 + 1)
    exact budget_kernel3 hP h3P E b7.1 ((pow_dvd_pow 3 (by norm_num)).trans b7.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18388) h  -- d = 18388: 3^8 | (2^18388+1) prod (p+1), p in {17, 131, 4211, 137}
    rw [show (2:ℕ) ^ 18388 = (2 ^ 200) ^ 91 * 2 ^ 188 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 91 * 2 ^ 188 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g1103281 : 1103281 ∈ P := S2 1103281 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1103281 (by norm_num))
    have g131 : 131 ∈ P := S1 131 (by norm_num) (by norm_num) (hnz (by norm_num)) 1103281 g1103281 (by norm_num)
    have g4211 : 4211 ∈ P := S1 4211 (by norm_num) (by norm_num) (hnz (by norm_num)) 1103281 g1103281 (by norm_num)
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g131 (by simp) (by norm_num : 3 ^ 1 ∣ 131 + 1)
    have b3 := bud_cons b2 g4211 (by simp) (by norm_num : 3 ^ 4 ∣ 4211 + 1)
    have b4 := bud_cons b3 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18572) h  -- d = 18572: 7^2 | 13033+1
    rw [show (2:ℕ) ^ 18572 = (2 ^ 200) ^ 92 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 92 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1485761 : 1485761 ∈ P := S2 1485761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1485761 (by norm_num))
    have g13033 : 13033 ∈ P := S1 13033 (by norm_num) (by norm_num) (hnz (by norm_num)) 1485761 g1485761 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13033 g13033 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 18916) h  -- d = 18916: 5^2 | 162749+1
    rw [show (2:ℕ) ^ 18916 = (2 ^ 200) ^ 94 * 2 ^ 116 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 94 * 2 ^ 116 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17251393 : 17251393 ∈ P := S2 17251393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17251393 (by norm_num))
    have g162749 : 162749 ∈ P := S1 162749 (by norm_num) (by norm_num) (hnz (by norm_num)) 17251393 g17251393 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 162749 g162749 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19036) h  -- d = 19036: 3^8 | (2^19036+1) prod (p+1), p in {17, 3045761}
    rw [show (2:ℕ) ^ 19036 = (2 ^ 200) ^ 95 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 95 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g3045761 : 3045761 ∈ P := S2 3045761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3045761 (by norm_num))
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g3045761 (by simp) (by norm_num : 3 ^ 6 ∣ 3045761 + 1)
    exact budget_kernel3 hP h3P E b2.1 ((pow_dvd_pow 3 (by norm_num)).trans b2.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19268) h  -- d = 19268: 17 | 2^19268+1, 2427769+1
    rw [show (2:ℕ) ^ 19268 = (2 ^ 200) ^ 96 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 96 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4855537 : 4855537 ∈ P := S2 4855537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4855537 (by norm_num))
    have g2427769 : 2427769 ∈ P := S1 2427769 (by norm_num) (by norm_num) (hnz (by norm_num)) 4855537 g4855537 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 2427769 g2427769 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19444) h  -- d = 19444: 3^8 | (2^19444+1) prod (p+1), p in {17, 777761, 5, 23333}
    rw [show (2:ℕ) ^ 19444 = (2 ^ 200) ^ 97 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 97 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g777761 : 777761 ∈ P := S2 777761 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 777761 (by norm_num))
    have g233329 : 233329 ∈ P := S2 233329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 233329 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 233329 g233329 (by norm_num)
    have g23333 : 23333 ∈ P := S1 23333 (by norm_num) (by norm_num) (hnz (by norm_num)) 233329 g233329 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g777761 (by simp) (by norm_num : 3 ^ 4 ∣ 777761 + 1)
    have b3 := bud_cons b2 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b4 := bud_cons b3 g23333 (by simp) (by norm_num : 3 ^ 1 ∣ 23333 + 1)
    exact budget_kernel3 hP h3P E b4.1 ((pow_dvd_pow 3 (by norm_num)).trans b4.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19556) h  -- d = 19556: 5^2 | 199+1
    rw [show (2:ℕ) ^ 19556 = (2 ^ 200) ^ 97 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 97 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2737841 : 2737841 ∈ P := S2 2737841 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2737841 (by norm_num))
    have g199 : 199 ∈ P := S1 199 (by norm_num) (by norm_num) (hnz (by norm_num)) 2737841 g2737841 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 199 g199 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19724) h  -- d = 19724: 17^2 | 157793+1
    rw [show (2:ℕ) ^ 19724 = (2 ^ 200) ^ 98 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 98 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g157793 : 157793 ∈ P := S2 157793 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 157793 (by norm_num))
    exact S6 17 (by norm_num) (by norm_num) (hnz (by norm_num)) 157793 g157793 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19804) h  -- d = 19804: 17 | 2^19804+1, 67+1
    rw [show (2:ℕ) ^ 19804 = (2 ^ 200) ^ 99 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g475297 : 475297 ∈ P := S2 475297 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 475297 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 475297 g475297 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19868) h  -- d = 19868: 23 | 238417+1, 137+1
    rw [show (2:ℕ) ^ 19868 = (2 ^ 200) ^ 99 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g238417 : 238417 ∈ P := S2 238417 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 238417 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 238417 g238417 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 19876) h  -- d = 19876: 17 | 2^19876+1, 6519329+1
    rw [show (2:ℕ) ^ 19876 = (2 ^ 200) ^ 99 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 99 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6519329 : 6519329 ∈ P := S2 6519329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6519329 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 6519329 g6519329 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20092) h  -- d = 20092: 5 | 80369+1, 19+1
    rw [show (2:ℕ) ^ 20092 = (2 ^ 200) ^ 100 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 100 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g80369 : 80369 ∈ P := S2 80369 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 80369 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 80369 g80369 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 80369 g80369 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20452) h  -- d = 20452: 7 | 13+1, 660757+1
    rw [show (2:ℕ) ^ 20452 = (2 ^ 200) ^ 102 * 2 ^ 52 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 102 * 2 ^ 52 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17179681 : 17179681 ∈ P := S2 17179681 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17179681 (by norm_num))
    have g13 : 13 ∈ P := S1 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 17179681 g17179681 (by norm_num)
    have g660757 : 660757 ∈ P := S1 660757 (by norm_num) (by norm_num) (hnz (by norm_num)) 17179681 g17179681 (by norm_num)
    exact absurd (S3 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 13 g13 660757 g660757 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20476) h  -- d = 20476: 5 | 573329+1, 29+1
    rw [show (2:ℕ) ^ 20476 = (2 ^ 200) ^ 102 * 2 ^ 76 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 102 * 2 ^ 76 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g573329 : 573329 ∈ P := S2 573329 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 573329 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 573329 g573329 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 573329 g573329 29 g29 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20836) h  -- d = 20836: 5^2 | 375049+1
    rw [show (2:ℕ) ^ 20836 = (2 ^ 200) ^ 104 * 2 ^ 36 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 36 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g750097 : 750097 ∈ P := S2 750097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 750097 (by norm_num))
    have g375049 : 375049 ∈ P := S1 375049 (by norm_num) (by norm_num) (hnz (by norm_num)) 750097 g750097 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 375049 g375049 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 20924) h  -- d = 20924: 23 | 167393+1, 137+1
    rw [show (2:ℕ) ^ 20924 = (2 ^ 200) ^ 104 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 104 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g167393 : 167393 ∈ P := S2 167393 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 167393 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    exact absurd (S3 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 167393 g167393 137 g137 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21092) h  -- d = 21092: 3^8 | (2^21092+1) prod (p+1), p in {17, 12317729, 5, 53, 11}
    rw [show (2:ℕ) ^ 21092 = (2 ^ 200) ^ 105 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 105 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g12317729 : 12317729 ∈ P := S2 12317729 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 12317729 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 12317729 g12317729 (by norm_num)
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 12317729 g12317729 (by norm_num)
    have g31638001 : 31638001 ∈ P := S2 31638001 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 31638001 (by norm_num))
    have g11 : 11 ∈ P := S1 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 31638001 g31638001 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g12317729 (by simp) (by norm_num : 3 ^ 1 ∣ 12317729 + 1)
    have b3 := bud_cons b2 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b4 := bud_cons b3 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    have b5 := bud_cons b4 g11 (by simp) (by norm_num : 3 ^ 1 ∣ 11 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21292) h  -- d = 21292: 7^2 | 1362689+1
    rw [show (2:ℕ) ^ 21292 = (2 ^ 200) ^ 106 * 2 ^ 92 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 106 * 2 ^ 92 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1362689 : 1362689 ∈ P := S2 1362689 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1362689 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1362689 g1362689 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21332) h  -- d = 21332: 17 | 2^21332+1, 13311169+1
    rw [show (2:ℕ) ^ 21332 = (2 ^ 200) ^ 106 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 106 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g13311169 : 13311169 ∈ P := S2 13311169 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 13311169 (by norm_num))
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 13311169 g13311169 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21628) h  -- d = 21628: 5 | 129769+1, 19+1
    rw [show (2:ℕ) ^ 21628 = (2 ^ 200) ^ 108 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 108 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g259537 : 259537 ∈ P := S2 259537 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 259537 (by norm_num))
    have g129769 : 129769 ∈ P := S1 129769 (by norm_num) (by norm_num) (hnz (by norm_num)) 259537 g259537 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 129769 g129769 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 129769 g129769 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21748) h  -- d = 21748: 3^8 | (2^21748+1) prod (p+1), p in {17, 86993, 179}
    rw [show (2:ℕ) ^ 21748 = (2 ^ 200) ^ 108 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 108 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g86993 : 86993 ∈ P := S2 86993 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 86993 (by norm_num))
    have g179 : 179 ∈ P := S1 179 (by norm_num) (by norm_num) (hnz (by norm_num)) 86993 g86993 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g86993 (by simp) (by norm_num : 3 ^ 5 ∣ 86993 + 1)
    have b3 := bud_cons b2 g179 (by simp) (by norm_num : 3 ^ 2 ∣ 179 + 1)
    exact budget_kernel3 hP h3P E b3.1 ((pow_dvd_pow 3 (by norm_num)).trans b3.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 21932) h  -- d = 21932: 5 | 33863009+1, 29+1
    rw [show (2:ℕ) ^ 21932 = (2 ^ 200) ^ 109 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 109 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g33863009 : 33863009 ∈ P := S2 33863009 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 33863009 (by norm_num))
    have g29 : 29 ∈ P := S1 29 (by norm_num) (by norm_num) (hnz (by norm_num)) 33863009 g33863009 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 33863009 g33863009 29 g29 (by norm_num) (by norm_num)) (by norm_num)

theorem x53_c2 {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ ({22004, 22324, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268} : Finset ℕ),
      m % (2 * d) ≠ d := by
  have hK : ∀ c : ℕ, c.Prime → c ∣ 3 ^ 7 → c ∈ ({3} : Finset ℕ) :=
    prime_dvd_prime_pow (by norm_num)
  have hnz : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, S5, S6, S7, S8⟩ := facts hP hK E
  intro d hd h
  simp only [Finset.mem_insert, Finset.mem_singleton] at hd
  rcases hd with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22004) h  -- d = 22004: 3^8 | (2^22004+1) prod (p+1), p in {17, 4400801, 71, 3719, 53}
    rw [show (2:ℕ) ^ 22004 = (2 ^ 200) ^ 110 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 110 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g4400801 : 4400801 ∈ P := S2 4400801 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4400801 (by norm_num))
    have g528097 : 528097 ∈ P := S2 528097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 528097 (by norm_num))
    have g71 : 71 ∈ P := S1 71 (by norm_num) (by norm_num) (hnz (by norm_num)) 528097 g528097 (by norm_num)
    have g3719 : 3719 ∈ P := S1 3719 (by norm_num) (by norm_num) (hnz (by norm_num)) 528097 g528097 (by norm_num)
    have g53 : 53 ∈ P := S1 53 (by norm_num) (by norm_num) (hnz (by norm_num)) 4400801 g4400801 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g4400801 (by simp) (by norm_num : 3 ^ 2 ∣ 4400801 + 1)
    have b3 := bud_cons b2 g71 (by simp) (by norm_num : 3 ^ 2 ∣ 71 + 1)
    have b4 := bud_cons b3 g3719 (by simp) (by norm_num : 3 ^ 1 ∣ 3719 + 1)
    have b5 := bud_cons b4 g53 (by simp) (by norm_num : 3 ^ 3 ∣ 53 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22324) h  -- d = 22324: 13^2 | 26878097+1
    rw [show (2:ℕ) ^ 22324 = (2 ^ 200) ^ 111 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 111 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g26878097 : 26878097 ∈ P := S2 26878097 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 26878097 (by norm_num))
    exact S6 13 (by norm_num) (by norm_num) (hnz (by norm_num)) 26878097 g26878097 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22612) h  -- d = 22612: 3^8 | (2^22612+1) prod (p+1), p in {17, 137, 23, 5, 41, 107}
    rw [show (2:ℕ) ^ 22612 = (2 ^ 200) ^ 113 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g547 : 547 ∈ P := S7 547 (by norm_num) (by norm_num) (hnz (by norm_num)) (by norm_num)
    have g137 : 137 ∈ P := S1 137 (by norm_num) (by norm_num) (hnz (by norm_num)) 547 g547 (by norm_num)
    have g23 : 23 ∈ P := S1 23 (by norm_num) (by norm_num) (hnz (by norm_num)) 137 g137 (by norm_num)
    have g29305153 : 29305153 ∈ P := S2 29305153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29305153 (by norm_num))
    have g14652577 : 14652577 ∈ P := S1 14652577 (by norm_num) (by norm_num) (hnz (by norm_num)) 29305153 g29305153 (by norm_num)
    have g7326289 : 7326289 ∈ P := S1 7326289 (by norm_num) (by norm_num) (hnz (by norm_num)) 14652577 g14652577 (by norm_num)
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7326289 g7326289 (by norm_num)
    have g41 : 41 ∈ P := S1 41 (by norm_num) (by norm_num) (hnz (by norm_num)) 7326289 g7326289 (by norm_num)
    have g107 : 107 ∈ P := S1 107 (by norm_num) (by norm_num) (hnz (by norm_num)) 7326289 g7326289 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g137 (by simp) (by norm_num : 3 ^ 1 ∣ 137 + 1)
    have b3 := bud_cons b2 g23 (by simp) (by norm_num : 3 ^ 1 ∣ 23 + 1)
    have b4 := bud_cons b3 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b5 := bud_cons b4 g41 (by simp) (by norm_num : 3 ^ 1 ∣ 41 + 1)
    have b6 := bud_cons b5 g107 (by simp) (by norm_num : 3 ^ 3 ∣ 107 + 1)
    exact budget_kernel3 hP h3P E b6.1 ((pow_dvd_pow 3 (by norm_num)).trans b6.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22628) h  -- d = 22628: 11^2 | 5430721+1
    rw [show (2:ℕ) ^ 22628 = (2 ^ 200) ^ 113 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g10861441 : 10861441 ∈ P := S2 10861441 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 10861441 (by norm_num))
    have g5430721 : 5430721 ∈ P := S1 5430721 (by norm_num) (by norm_num) (hnz (by norm_num)) 10861441 g10861441 (by norm_num)
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 5430721 g5430721 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22732) h  -- d = 22732: 5^2 | 6001249+1
    rw [show (2:ℕ) ^ 22732 = (2 ^ 200) ^ 113 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g6001249 : 6001249 ∈ P := S2 6001249 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 6001249 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 6001249 g6001249 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22756) h  -- d = 22756: 7^2 | 587+1
    rw [show (2:ℕ) ^ 22756 = (2 ^ 200) ^ 113 * 2 ^ 156 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 156 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1365361 : 1365361 ∈ P := S2 1365361 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1365361 (by norm_num))
    have g587 : 587 ∈ P := S1 587 (by norm_num) (by norm_num) (hnz (by norm_num)) 1365361 g1365361 (by norm_num)
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 587 g587 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22772) h  -- d = 22772: 7^2 | 1548497+1
    rw [show (2:ℕ) ^ 22772 = (2 ^ 200) ^ 113 * 2 ^ 172 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 113 * 2 ^ 172 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g1548497 : 1548497 ∈ P := S2 1548497 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 1548497 (by norm_num))
    exact S6 7 (by norm_num) (by norm_num) (hnz (by norm_num)) 1548497 g1548497 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22804) h  -- d = 22804: 5 | 839+1, 19+1
    rw [show (2:ℕ) ^ 22804 = (2 ^ 200) ^ 114 * 2 ^ 4 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 114 * 2 ^ 4 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2280401 : 2280401 ∈ P := S2 2280401 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2280401 (by norm_num))
    have g839 : 839 ∈ P := S1 839 (by norm_num) (by norm_num) (hnz (by norm_num)) 2280401 g2280401 (by norm_num)
    have g151 : 151 ∈ P := S1 151 (by norm_num) (by norm_num) (hnz (by norm_num)) 2280401 g2280401 (by norm_num)
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 151 g151 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 839 g839 19 g19 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 22844) h  -- d = 22844: 11 | 3198161+1, 43+1
    rw [show (2:ℕ) ^ 22844 = (2 ^ 200) ^ 114 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 114 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g3198161 : 3198161 ∈ P := S2 3198161 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 3198161 (by norm_num))
    have g1031 : 1031 ∈ P := S1 1031 (by norm_num) (by norm_num) (hnz (by norm_num)) 3198161 g3198161 (by norm_num)
    have g43 : 43 ∈ P := S1 43 (by norm_num) (by norm_num) (hnz (by norm_num)) 1031 g1031 (by norm_num)
    exact absurd (S3 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 3198161 g3198161 43 g43 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23132) h  -- d = 23132: 5^2 | 149+1
    rw [show (2:ℕ) ^ 23132 = (2 ^ 200) ^ 115 * 2 ^ 132 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 115 * 2 ^ 132 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g185057 : 185057 ∈ P := S2 185057 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 185057 (by norm_num))
    have g149 : 149 ∈ P := S1 149 (by norm_num) (by norm_num) (hnz (by norm_num)) 185057 g185057 (by norm_num)
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 149 g149 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23396) h  -- d = 23396: 5 | 19+1, 79+1
    rw [show (2:ℕ) ^ 23396 = (2 ^ 200) ^ 116 * 2 ^ 196 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 116 * 2 ^ 196 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2152433 : 2152433 ∈ P := S2 2152433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2152433 (by norm_num))
    have g19 : 19 ∈ P := S1 19 (by norm_num) (by norm_num) (hnz (by norm_num)) 2152433 g2152433 (by norm_num)
    have g79 : 79 ∈ P := S1 79 (by norm_num) (by norm_num) (hnz (by norm_num)) 2152433 g2152433 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 19 g19 79 g79 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23428) h  -- d = 23428: 5^2 | 374849+1
    rw [show (2:ℕ) ^ 23428 = (2 ^ 200) ^ 117 * 2 ^ 28 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 28 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g374849 : 374849 ∈ P := S2 374849 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 374849 (by norm_num))
    exact S6 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 374849 g374849 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23444) h  -- d = 23444: 3^8 | (2^23444+1) prod (p+1), p in {17, 7783409, 5, 401, 647}
    rw [show (2:ℕ) ^ 23444 = (2 ^ 200) ^ 117 * 2 ^ 44 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 44 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g17 : 17 ∈ P := S2 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num))
    have g7783409 : 7783409 ∈ P := S2 7783409 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 7783409 (by norm_num))
    have g5 : 5 ∈ P := S1 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 7783409 g7783409 (by norm_num)
    have g401 : 401 ∈ P := S1 401 (by norm_num) (by norm_num) (hnz (by norm_num)) 7783409 g7783409 (by norm_num)
    have g647 : 647 ∈ P := S1 647 (by norm_num) (by norm_num) (hnz (by norm_num)) 7783409 g7783409 (by norm_num)
    have b0 : (∅ : Finset ℕ) ⊆ P ∧ 3 ^ 0 ∣ (2 ^ m + 1) * ∏ p ∈ (∅ : Finset ℕ), (p + 1) :=
      ⟨Finset.empty_subset _, by rw [Finset.prod_empty, mul_one]; exact (R (3 ^ 0) (by norm_num))⟩
    have b1 := bud_cons b0 g17 (by simp) (by norm_num : 3 ^ 2 ∣ 17 + 1)
    have b2 := bud_cons b1 g7783409 (by simp) (by norm_num : 3 ^ 1 ∣ 7783409 + 1)
    have b3 := bud_cons b2 g5 (by simp) (by norm_num : 3 ^ 1 ∣ 5 + 1)
    have b4 := bud_cons b3 g401 (by simp) (by norm_num : 3 ^ 1 ∣ 401 + 1)
    have b5 := bud_cons b4 g647 (by simp) (by norm_num : 3 ^ 4 ∣ 647 + 1)
    exact budget_kernel3 hP h3P E b5.1 ((pow_dvd_pow 3 (by norm_num)).trans b5.2)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23524) h  -- d = 23524: 17 | 2^23524+1, 67+1
    rw [show (2:ℕ) ^ 23524 = (2 ^ 200) ^ 117 * 2 ^ 124 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 117 * 2 ^ 124 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g4046129 : 4046129 ∈ P := S2 4046129 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 4046129 (by norm_num))
    have g67 : 67 ∈ P := S1 67 (by norm_num) (by norm_num) (hnz (by norm_num)) 4046129 g4046129 (by norm_num)
    exact S4 17 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 17 (by norm_num)) 67 g67 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 23812) h  -- d = 23812: 5 | 2000209+1, 139+1
    rw [show (2:ℕ) ^ 23812 = (2 ^ 200) ^ 119 * 2 ^ 12 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 119 * 2 ^ 12 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g2000209 : 2000209 ∈ P := S2 2000209 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 2000209 (by norm_num))
    have g139 : 139 ∈ P := S1 139 (by norm_num) (by norm_num) (hnz (by norm_num)) 2000209 g2000209 (by norm_num)
    exact absurd (S3 5 (by norm_num) (by norm_num) (hnz (by norm_num)) 2000209 g2000209 139 g139 (by norm_num) (by norm_num)) (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24148) h  -- d = 24148: 11^2 | 29557153+1
    rw [show (2:ℕ) ^ 24148 = (2 ^ 200) ^ 120 * 2 ^ 148 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 120 * 2 ^ 148 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g29557153 : 29557153 ∈ P := S2 29557153 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 29557153 (by norm_num))
    exact S6 11 (by norm_num) (by norm_num) (hnz (by norm_num)) 29557153 g29557153 (by norm_num)
  · have hd := two_pow_add_one_dvd_of_odd_mul (d := 24268) h  -- d = 24268: 291217 | 2^24268+1, 582433+1
    rw [show (2:ℕ) ^ 24268 = (2 ^ 200) ^ 121 * 2 ^ 68 by rw [← pow_mul, ← pow_add]] at hd
    have R : ∀ x : ℕ, x ∣ (2 ^ 200) ^ 121 * 2 ^ 68 + 1 → x ∣ 2 ^ m + 1 := fun x hx => hx.trans hd
    have g582433 : 582433 ∈ P := S2 582433 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 582433 (by norm_num))
    exact S4 291217 (by norm_num) (by norm_num) (hnz (by norm_num)) (R 291217 (by norm_num)) 582433 g582433 (by norm_num)

theorem x53_sieve {m : ℕ} {P : Finset ℕ} (hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2) (h3P : 3 ∉ P)
    (E : (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p) :
    ∀ d ∈ (({16004, 16012, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16532, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564, 17764, 17788, 17804, 17828} : Finset ℕ) ∪
      ({18092, 18188, 18364, 18388, 18572, 18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20452, 20476, 20836, 20924, 21092, 21292, 21332, 21628, 21748, 21932} : Finset ℕ) ∪
      ({22004, 22324, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268} : Finset ℕ)),
      m % (2 * d) ≠ d := by
  intro d hd
  simp only [Finset.mem_union] at hd
  rcases hd with (h | h) | h
  · exact x53_c0 hP h3P E d h
  · exact x53_c1 hP h3P E d h
  · exact x53_c2 hP h3P E d h

-- Section 2. The step.
set_option maxHeartbeats 4000000 in
theorem main : H1 → H2 → OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  rintro ⟨A1, h1⟩ ⟨A2, h2⟩
  refine ⟨max A1 A2, fun n h hiff he b2 b3 b4 hf => ?_⟩
  have hn0 : n ≠ 0 := h.2.ne'
  have hsimple : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hiff r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have h3n : 3 ∣ n := Nat.dvd_of_factorization_pos (by omega)
  have h3pf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨Nat.prime_three, h3n, hn0⟩
  have ha : n.factorization 2 = padicValNat 2 n := Nat.factorization_def n Nat.prime_two
  obtain ⟨hP, E⟩ := kernel_balance_one h h3pf (by norm_num) hsimple
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) := by simp
  rw [he] at E
  have t1 := x53_sieve hP h3P E
  rw [ha] at t1
  have hall : ∀ d ∈ ((({268, 284, 316, 388, 412, 428, 436, 452, 508, 548, 604, 628, 652, 724, 788, 892, 908, 932, 1076, 1084, 1172, 1324, 1388, 1396, 1468} : Finset ℕ) ∪
      ({1492, 1604, 1636, 1756, 1796, 1844, 1868, 2188, 2284, 2308, 2348, 2372, 2396, 2428, 2468, 2524, 2564, 2572, 2612, 2636, 2644, 2692, 2764, 2908, 2932} : Finset ℕ) ∪
      ({2972} : Finset ℕ)) ∪
      (({3028, 3076, 3092, 3244, 3284, 3292, 3316, 3412, 3428, 3628, 3644, 3748, 4084, 4132, 4204, 4348, 4364, 4372, 4412, 4436, 4492, 4516, 4684, 4868, 4924} : Finset ℕ) ∪
      ({4996, 5036, 5108, 5116, 5188, 5204, 5212, 5276, 5308, 5492, 5524, 5716, 5732, 5804, 5836, 5932, 5948, 5996, 6124, 6268, 6388, 6404, 6428, 6652, 6676} : Finset ℕ) ∪
      ({6884, 6932, 7108, 7132, 7324, 7444, 7516, 7556, 7796, 7804, 7892, 7916, 7948, 7988, 7996, 8212, 8276, 8324, 8332, 8396, 8452, 8524, 8612, 8644, 8812} : Finset ℕ) ∪
      ({8852, 9068, 9124, 9172, 9388, 9572, 9692, 9748, 9788, 9892, 9908, 10012, 10084, 10172, 10204, 10228, 10532, 10588, 10684, 10732, 10796, 10876, 10916, 10924, 11156} : Finset ℕ) ∪
      ({11164, 11188, 11276, 11516, 11548, 11612, 11636, 11668, 11812, 12004, 12044, 12076, 12148, 12356, 12484, 12668, 12724, 12748, 12868, 13004, 13204, 13228, 13316, 13444, 13484} : Finset ℕ) ∪
      ({13564, 13796, 13852, 13996, 14068, 14108, 14228, 14284, 14428, 14452, 14524, 14764, 14804, 14836, 14876, 14932, 15076, 15292, 15388, 15404, 15452, 15628, 15692, 15724, 15772} : Finset ℕ))) ∪
      (({16004, 16012, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16532, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564, 17764, 17788, 17804, 17828} : Finset ℕ) ∪
      ({18092, 18188, 18364, 18388, 18572, 18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20452, 20476, 20836, 20924, 21092, 21292, 21332, 21628, 21748, 21932} : Finset ℕ) ∪
      ({22004, 22324, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268} : Finset ℕ)), padicValNat 2 n % (2 * d) ≠ d :=
    fun d hd => (Finset.mem_union.mp hd).elim (hf d) (t1 d)
  have hsub : ∀ k ∈ ({67, 71, 79, 97, 103, 107, 109, 113, 127, 137, 151, 157, 163, 181, 197, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 547, 571, 577, 587, 593, 599, 607, 617} ∪
      {631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 811, 821, 823, 829, 853, 857, 907, 911, 937, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279} ∪
      {1297, 1301, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083} ∪
      {2099, 2113, 2131, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2633, 2647, 2671, 2683, 2699, 2719, 2729, 2731, 2789, 2791, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953} ∪
      {3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3691, 3701, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931} ∪
      {3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523, 4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969} ∪
      {5023, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067} : Finset ℕ),
      4 * k ∈ ((({268, 284, 316, 388, 412, 428, 436, 452, 508, 548, 604, 628, 652, 724, 788, 892, 908, 932, 1076, 1084, 1172, 1324, 1388, 1396, 1468} : Finset ℕ) ∪
      ({1492, 1604, 1636, 1756, 1796, 1844, 1868, 2188, 2284, 2308, 2348, 2372, 2396, 2428, 2468, 2524, 2564, 2572, 2612, 2636, 2644, 2692, 2764, 2908, 2932} : Finset ℕ) ∪
      ({2972} : Finset ℕ)) ∪
      (({3028, 3076, 3092, 3244, 3284, 3292, 3316, 3412, 3428, 3628, 3644, 3748, 4084, 4132, 4204, 4348, 4364, 4372, 4412, 4436, 4492, 4516, 4684, 4868, 4924} : Finset ℕ) ∪
      ({4996, 5036, 5108, 5116, 5188, 5204, 5212, 5276, 5308, 5492, 5524, 5716, 5732, 5804, 5836, 5932, 5948, 5996, 6124, 6268, 6388, 6404, 6428, 6652, 6676} : Finset ℕ) ∪
      ({6884, 6932, 7108, 7132, 7324, 7444, 7516, 7556, 7796, 7804, 7892, 7916, 7948, 7988, 7996, 8212, 8276, 8324, 8332, 8396, 8452, 8524, 8612, 8644, 8812} : Finset ℕ) ∪
      ({8852, 9068, 9124, 9172, 9388, 9572, 9692, 9748, 9788, 9892, 9908, 10012, 10084, 10172, 10204, 10228, 10532, 10588, 10684, 10732, 10796, 10876, 10916, 10924, 11156} : Finset ℕ) ∪
      ({11164, 11188, 11276, 11516, 11548, 11612, 11636, 11668, 11812, 12004, 12044, 12076, 12148, 12356, 12484, 12668, 12724, 12748, 12868, 13004, 13204, 13228, 13316, 13444, 13484} : Finset ℕ) ∪
      ({13564, 13796, 13852, 13996, 14068, 14108, 14228, 14284, 14428, 14452, 14524, 14764, 14804, 14836, 14876, 14932, 15076, 15292, 15388, 15404, 15452, 15628, 15692, 15724, 15772} : Finset ℕ))) ∪
      (({16004, 16012, 16028, 16052, 16108, 16196, 16292, 16372, 16444, 16532, 16612, 16628, 16804, 16844, 16916, 16972, 17084, 17428, 17452, 17492, 17564, 17764, 17788, 17804, 17828} : Finset ℕ) ∪
      ({18092, 18188, 18364, 18388, 18572, 18916, 19036, 19268, 19444, 19556, 19724, 19804, 19868, 19876, 20092, 20452, 20476, 20836, 20924, 21092, 21292, 21332, 21628, 21748, 21932} : Finset ℕ) ∪
      ({22004, 22324, 22612, 22628, 22732, 22756, 22772, 22804, 22844, 23132, 23396, 23428, 23444, 23524, 23812, 24148, 24268} : Finset ℕ)) := by decide +kernel
  have hK : ∀ k ∈ ({67, 71, 79, 97, 103, 107, 109, 113, 127, 137, 151, 157, 163, 181, 197, 223, 227, 233, 269, 271, 293, 331, 347, 349, 367, 373, 401, 409, 439, 449, 461, 467, 547, 571, 577, 587, 593, 599, 607, 617} ∪
      {631, 641, 643, 653, 659, 661, 673, 691, 727, 733, 743, 757, 769, 773, 811, 821, 823, 829, 853, 857, 907, 911, 937, 1021, 1033, 1051, 1087, 1091, 1093, 1103, 1109, 1123, 1129, 1171, 1217, 1231, 1249, 1259, 1277, 1279} ∪
      {1297, 1301, 1303, 1319, 1327, 1373, 1381, 1429, 1433, 1451, 1459, 1483, 1487, 1499, 1531, 1567, 1597, 1601, 1607, 1663, 1669, 1721, 1733, 1777, 1783, 1831, 1861, 1879, 1889, 1949, 1951, 1973, 1979, 1987, 1997, 1999, 2053, 2069, 2081, 2083} ∪
      {2099, 2113, 2131, 2153, 2161, 2203, 2213, 2267, 2281, 2293, 2347, 2393, 2423, 2437, 2447, 2473, 2477, 2503, 2521, 2543, 2551, 2557, 2633, 2647, 2671, 2683, 2699, 2719, 2729, 2731, 2789, 2791, 2797, 2819, 2879, 2887, 2903, 2909, 2917, 2953} ∪
      {3001, 3011, 3019, 3037, 3089, 3121, 3167, 3181, 3187, 3217, 3251, 3301, 3307, 3329, 3361, 3371, 3391, 3449, 3463, 3499, 3517, 3527, 3557, 3571, 3607, 3613, 3631, 3691, 3701, 3709, 3719, 3733, 3769, 3823, 3847, 3851, 3863, 3907, 3923, 3931} ∪
      {3943, 4001, 4003, 4007, 4013, 4027, 4049, 4073, 4093, 4111, 4133, 4153, 4157, 4201, 4211, 4229, 4243, 4271, 4357, 4363, 4373, 4391, 4441, 4447, 4451, 4457, 4523, 4547, 4591, 4597, 4643, 4729, 4759, 4817, 4861, 4889, 4931, 4951, 4967, 4969} ∪
      {5023, 5113, 5119, 5209, 5231, 5273, 5323, 5333, 5407, 5437, 5483, 5501, 5581, 5653, 5657, 5683, 5689, 5693, 5701, 5711, 5783, 5849, 5857, 5861, 5881, 5953, 6037, 6067} : Finset ℕ),
      padicValNat 2 n % (8 * k) ≠ 4 * k := fun k hk => by
    have := hall _ (hsub k hk)
    rwa [show 2 * (4 * k) = 8 * k by ring] at this
  by_cases hc : padicValNat 2 n % 584 = 292
  · exact (h1 n h hiff he b2 b3 b4 hc hK).trans (le_max_left _ _)
  · exact (h2 n h hiff he b2 b3 b4 hc hK).trans (le_max_right _ _)

end OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1

namespace CH1
open OMA.R_Erdos1052_erdos_1052_R1 (prod_eq_two_mul)
open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (two_dvd_of_isUnitaryPerfect)

/-!
Odd multiples of 292 force the primes 17 and 19602880710043505617 into a unitary perfect n,
and 17 divides the second prime plus one, so 17^2 divides n. The squareful hypothesis
allows only the odd prime 3 to divide n to a power at least 2.
-/

def seed : ℕ := 19602880710043505617

theorem zmod_ne_one {p c : ℕ} (h : c % p ≠ 1 % p) : ((c : ℕ) : ZMod p) ≠ 1 := by
  intro h'
  apply h
  have h2 : ((c : ℕ) : ZMod p) = ((1 : ℕ) : ZMod p) := by simpa using h'
  exact (ZMod.natCast_eq_natCast_iff' c 1 p).mp h2

theorem prime_2347 : Nat.Prime 2347 := by norm_num

theorem prime_26717 : Nat.Prime 26717 := by norm_num

theorem prime_1416167 : Nat.Prime 1416167 := by norm_num

theorem prime_seed : Nat.Prime seed := by
  unfold seed
  refine lucas_primality 19602880710043505617 (11 : ZMod 19602880710043505617) ?_ (fun q hq hd => ?_)
  · rw [show 19602880710043505617 - 1 = 19602880710043505616 from by norm_num]
    reduce_mod_char
  · have e : 19602880710043505617 - 1 = [2 ^ 4, 3 ^ 3, 7 ^ 1, 73 ^ 1, 2347 ^ 1, 26717 ^ 1, 1416167 ^ 1].prod := by
      norm_num
    rw [e] at hd
    obtain ⟨x, hx, hqx⟩ := (Prime.dvd_prod_iff hq.prime).mp hd
    simp only [List.mem_cons, List.mem_nil_iff, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 2 = 9801440355021752808 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 9801440355021752808 = ((19602880710043505616 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 3 = 6534293570014501872 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 6534293570014501872 = ((4941238039005650678 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 7 = 2800411530006215088 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 2800411530006215088 = ((18155219356987506185 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 73 = 268532612466349392 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 268532612466349392 = ((15787037513506703924 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (prime_2347)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 2347 = 8352313894351728 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 8352313894351728 = ((11069746094553276543 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (prime_26717)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 26717 = 733723124229648 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 733723124229648 = ((15371605479806332038 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)
    · have h1 := (Nat.prime_dvd_prime_iff_eq hq (prime_1416167)).mp (hq.dvd_of_dvd_pow hqx)
      subst h1
      rw [show (19602880710043505617 - 1) / 1416167 = 13842209788848 from by norm_num]
      have h2 : (11 : ZMod 19602880710043505617) ^ 13842209788848 = ((3416496384498556845 : ℕ) : ZMod 19602880710043505617) := by
        push_cast
        reduce_mod_char
      rw [h2]
      exact zmod_ne_one (by norm_num)

theorem odd_mul_pow_add_one {b d e : ℕ} (he : e % (2 * d) = d) : b ^ d + 1 ∣ b ^ e + 1 := by
  have hd : e = d * (2 * (e / (2 * d)) + 1) := by
    have hdiv := Nat.div_add_mod e (2 * d)
    rw [he] at hdiv
    linarith
  rw [hd, pow_mul]
  have h := Odd.nat_add_dvd_pow_add_pow (b ^ d) 1 ⟨e / (2 * d), rfl⟩
  rwa [one_pow] at h

theorem dvd_n_of_dvd_two_pow_add_one {n q : ℕ} (h : Erdos1052.IsUnitaryPerfect n) (hq : q.Prime)
    (hq2 : q ≠ 2) (hd : q ∣ 2 ^ padicValNat 2 n + 1) : q ∣ n := by
  have hn : n ≠ 0 := h.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect h, hn⟩
  have E := prod_eq_two_mul h
  rw [← Finset.mul_prod_erase _ _ h2pf, Nat.factorization_def n Nat.prime_two, add_comm 1] at E
  have hd2n : q ∣ 2 * n := E ▸ hd.mul_right _
  rcases hq.dvd_mul.mp hd2n with hq_2 | hqn
  · exact absurd ((Nat.prime_dvd_prime_iff_eq hq Nat.prime_two).mp hq_2) hq2
  · exact hqn

theorem solution :
    OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
  refine ⟨0, ?_⟩
  intro n hUP hsquare _ _ _ _ h292 _
  have hdiv : 2 ^ 292 + 1 ∣ 2 ^ padicValNat 2 n + 1 := odd_mul_pow_add_one (b := 2) (d := 292) h292
  have h17d : 17 ∣ 2 ^ 292 + 1 := by
    apply (ZMod.natCast_eq_zero_iff (2 ^ 292 + 1) 17).mp
    push_cast
    reduce_mod_char
  have hPd : seed ∣ 2 ^ 292 + 1 := by
    unfold seed
    apply (ZMod.natCast_eq_zero_iff (2 ^ 292 + 1) 19602880710043505617).mp
    push_cast
    reduce_mod_char
  have h17a : 17 ∣ 2 ^ padicValNat 2 n + 1 := dvd_trans h17d hdiv
  have hPa : seed ∣ 2 ^ padicValNat 2 n + 1 := dvd_trans hPd hdiv
  have h17n : 17 ∣ n := dvd_n_of_dvd_two_pow_add_one hUP (by decide) (by decide) h17a
  have hPn : seed ∣ n := dvd_n_of_dvd_two_pow_add_one hUP prime_seed (by decide) hPa
  have hne3 : seed ≠ 3 := by
    unfold seed
    decide
  have hsqnot : ¬ seed ^ 2 ∣ n := by
    intro hd
    exact hne3 ((hsquare seed).mp ⟨prime_seed, by decide, hd⟩)
  have hexp : n.factorization seed = 1 := by
    have hmem : seed ∈ n.factorization.support := by
      have hpf : seed ∈ n.primeFactors :=
        Nat.mem_primeFactors.mpr ⟨prime_seed, hPn, hUP.2.ne'⟩
      rwa [Nat.support_factorization]
    have hpos : 1 ≤ n.factorization seed := by
      have := Finsupp.mem_support_iff.mp hmem
      omega
    have hle : n.factorization seed ≤ 1 := by
      by_contra hgt
      have hge : 2 ≤ n.factorization seed := by omega
      exact hsqnot ((pow_dvd_pow seed hge).trans (Nat.ordProj_dvd n seed))
    omega
  have hn : n ≠ 0 := hUP.2.ne'
  have h2pf : 2 ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨Nat.prime_two, two_dvd_of_isUnitaryPerfect hUP, hn⟩
  have hPpf : seed ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨prime_seed, hPn, hn⟩
  have hPne2 : seed ≠ 2 := by
    unfold seed
    decide
  have hPerase : seed ∈ n.primeFactors.erase 2 := Finset.mem_erase.mpr ⟨hPne2, hPpf⟩
  have E := prod_eq_two_mul hUP
  rw [← Finset.mul_prod_erase _ _ h2pf] at E
  rw [Nat.factorization_def n Nat.prime_two] at E
  rw [← Finset.mul_prod_erase _ _ hPerase] at E
  have hleft : 17 ∣ 1 + 2 ^ padicValNat 2 n := by
    rw [add_comm]
    exact h17a
  have hright : 17 ∣ 1 + seed ^ n.factorization seed := by
    rw [hexp, pow_one, add_comm]
    unfold seed
    decide
  have hpair : 17 * 17 ∣ (1 + 2 ^ padicValNat 2 n) * (1 + seed ^ n.factorization seed) :=
    mul_dvd_mul hleft hright
  have hsq2n : 17 * 17 ∣ 2 * n := by
    rw [← E, ← mul_assoc]
    exact dvd_mul_of_dvd_left hpair _
  have hcop : Nat.Coprime (17 ^ 2) 2 := by decide
  have hsqn : 17 ^ 2 ∣ n := hcop.dvd_of_dvd_mul_left (by simpa [pow_two] using hsq2n)
  have h17eq : 17 = 3 := (hsquare 17).mp ⟨by decide, by decide, hsqn⟩
  norm_num at h17eq
end CH1

namespace CH2
/-!
# A corollary of the three verified bounds for the exponent of two

Corollary integration by @minchaowu. The search certificates and the bounds
used below are @Saevarl's, adapted from @aroth01's finite-search method.
This file specializes their results to the
current step by splitting on divisibility by 19 and 47. The common proofs are
shared so that all three certificates can be replayed in a single submission.

Saevarl's three case proofs are upstream PRs 55491, 55864 and 56502.
aroth01's original search is upstream PR 46524 in lefttosolve2/open-math-agents.
See the upstream Apache-2.0 LICENSE and NOTICE.
This step omits the two additional residue exclusions in descendant PR
#104430. The search and list traversal use primitive recursion to reduce
the cost of replay. Each case keeps its intermediate results local.
-/


namespace OMA.Corollary1052.Residue

theorem dvd17 {m : ℕ} (hm : m % 8 = 4) : 17 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 4 * k := ⟨m / 4, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 16 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

theorem dvd257 {m : ℕ} (hm : m % 16 = 8) : 257 ∣ 2 ^ m + 1 := by
  obtain ⟨k, rfl⟩ : ∃ k, m = 8 * k := ⟨m / 8, by omega⟩
  have h := Odd.nat_add_dvd_pow_add_pow 256 1 (n := k) (Nat.odd_iff.mpr (by omega))
  rw [one_pow] at h
  rw [pow_mul]
  exact h

end OMA.Corollary1052.Residue

namespace OMA.Corollary1052.Core

open OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1 (facts path_bound tail_bound exists_child two_mul_le B_step B_anti
  B_nonneg one_add_le_B kernel_balance_one two_pow_of_no_odd_prime five_dvd_two_pow_add_one
  three_dvd_two_pow_add_one prime_dvd_prime_pow)
open OMA.Corollary1052.Residue (dvd17 dvd257)

variable {excluded : ℕ → Bool}

-- Section 1. The checks, as functions that the kernel evaluates. They are written with the kernel's own
-- arithmetic on numerals (`Nat.mul`, `Nat.beq`, ...) and avoid `Nat.log2`.

/-- The product of the odd primes up to 47. -/
def PRIM : ℕ := 307444891294245705

/-- `powMod v f b e` is `b ^ e % v` when `e < 256 ^ f` (eight bits of the exponent at a time). -/
def powMod (v : ℕ) : ℕ → ℕ → ℕ → ℕ
  | 0, _, _ => Nat.mod 1 v
  | Nat.succ f, b, e => Nat.mod (Nat.mul (Nat.pow (powMod v f b (Nat.div e 256)) 256) (Nat.pow b (Nat.mod e 256))) v

/-- A certificate that `v` is not prime: a prime factor up to 47 (for `v > 47`), or the failure of Fermat's test
to the base 3. -/
def comp (fu v : ℕ) : Bool :=
  or (and (Nat.blt 47 v) (not (Nat.beq (Nat.gcd v PRIM) 1)))
    (and (Nat.blt 3 v) (not (Nat.beq (powMod v fu 3 (Nat.sub v 1)) 1)))

/-- Membership in a list of numbers. -/
def memB (v : ℕ) : List ℕ → Bool
  | [] => false
  | x :: t => or (Nat.beq v x) (memB v t)

/-- From the power of two `pw` that brings `w` into `(N, 2 * N]`, the one for `cw = c * w`, where `pc` is the power
of two with `pc ≤ c < 2 * pc`. -/
def stepP (N cw pc pw : ℕ) : ℕ :=
  cond (Nat.ble (Nat.mul (Nat.div pw pc) cw) (Nat.mul 2 N)) (Nat.div pw pc) (Nat.div (Nat.div pw pc) 2)

/-- The candidates `2 ^ i * (w * d) - 1` of the window `(N, 2 * N)`, for the products `d` of the first components
of a sublist; `pw` is the power of two for `w`. -/
noncomputable def gen (N : ℕ) : List (ℕ × ℕ) → ℕ → ℕ → List ℕ → List ℕ :=
  List.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ)
    (fun w pw acc =>
    cond (and (Nat.blt N (Nat.mul pw w)) (Nat.blt (Nat.mul pw w) (Nat.mul 2 N))) (Nat.sub (Nat.mul pw w) 1 :: acc) acc)
    (fun e _ prev w pw acc =>
    cond (Nat.ble (Nat.mul e.1 w) N)
      (prev (Nat.mul e.1 w) (stepP N (Nat.mul e.1 w) e.2 pw) (prev w pw acc))
      (prev w pw acc))
/-- The same for `w`, `3 * w`, `3 ^ 2 * w`, ... as long as the ledger allows the power of `3`. -/
noncomputable def genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ℕ → ℕ → ℕ → List ℕ → List ℕ :=
  Nat.rec (motive := fun _ => ℕ → ℕ → List ℕ → List ℕ) (fun _ _ acc => acc)
    (fun _ prev w pw acc =>
    cond (and (Nat.ble w N) (not (Nat.beq (Nat.mod (Nat.mul w S) (Nat.pow 3 8)) 0)))
      (prev (Nat.mul 3 w) (stepP N (Nat.mul 3 w) 2 pw) (gen N OQ w pw acc))
      acc)
/-- The open members that do not divide `y1`. -/
def keepO (y1 : ℕ) : List (ℕ × ℕ) → List (ℕ × ℕ)
  | [] => []
  | e :: t => cond (Nat.beq (Nat.mod y1 e.1) 0) (keepO y1 t) (e :: keepO y1 t)

/-- The primes known to divide no `p + 1`. -/
def isClosed (y : ℕ) : Bool := or (Nat.beq y 547) (Nat.beq y 17)

/-- The new member `y` of the window of `N` joins the open members, with its power of two, unless it is closed. -/
def consO (y PN : ℕ) (OQ : List (ℕ × ℕ)) : List (ℕ × ℕ) :=
  cond (isClosed y) OQ ((y, cond (Nat.ble (Nat.mul 2 PN) y) (Nat.mul 2 PN) PN) :: OQ)

/-- The candidates that remain possible once `y` is a member: not `y`, sharing no member with `y + 1` (`D` is
`gcd (y + 1) Pi`), and within the ledger. -/
def keepR (y D S2 : ℕ) : List ℕ → List ℕ
  | [] => []
  | v :: t =>
    cond (and (not (Nat.beq v y)) (and (Nat.beq (Nat.gcd (Nat.succ v) D) 1)
        (not (Nat.beq (Nat.mod (Nat.mul (Nat.succ v) S2) (Nat.pow 3 8)) 0))))
      (v :: keepR y D S2 t) (keepR y D S2 t)

/-- The members that are at least `N`. -/
def keepGe (N : ℕ) : List ℕ → List ℕ
  | [] => []
  | x :: t => cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t)

/-- The weight of the known members alone is already too large. -/
def upOkA (Pi S : ℕ) : Bool := Nat.ble (Nat.mul (Nat.mul 2 2187) Pi) (Nat.mul 2188 S)

/-- `ledgerGo S k r`: the first `t ≥ r` with `3 ^ (8)` dividing `3 ^ (t + 1) * S`, at most `r + k`. -/
def ledgerGo (S : ℕ) : ℕ → ℕ → ℕ
  | 0, r => r
  | Nat.succ k, r =>
    cond (Nat.beq (Nat.mod (Nat.mul (Nat.pow 3 (Nat.succ r)) S) (Nat.pow 3 8)) 0) r (ledgerGo S k (Nat.succ r))

/-- How many more simple primes `q` can have `3 ∣ q + 1`. -/
def ledgerLeftA (S : ℕ) : ℕ := ledgerGo S 7 0

/-- The weight of the known members together with everything that can still come above `N` is too small. -/
def lowOkA (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : Bool :=
  and (Nat.ble 5 N)
    (Nat.blt (Nat.mul (Nat.mul (Nat.mul (Nat.add (Nat.pow 2 64) 1) 2188) S)
        (Nat.pow (Nat.succ N) (Nat.succ (Nat.add (List.length OQ) (ledgerLeftA S)))))
      (Nat.mul (Nat.mul (Nat.mul (Nat.mul (Nat.mul 2 (Nat.pow 2 64)) 2187) Pi)
        (Nat.pow (Nat.sub N 1) (Nat.add (List.length OQ) (ledgerLeftA S)))) (Nat.sub N 3)))

/-- The next window starts at `2 * N - 1`. -/
def advN (N : ℕ) : ℕ := Nat.sub (Nat.mul 2 N) 1

/-- The power of two of the next window. -/
def advP (PN N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 PN) N') (Nat.mul 2 PN) PN

/-- The number of steps of the Fermat test in the next window. -/
def advFu (fu N' : ℕ) : ℕ := cond (Nat.ble (Nat.mul 2 N') (Nat.pow 256 fu)) fu (Nat.succ fu)

/-- Equality of lists of numbers. -/
def eqL : List ℕ → List ℕ → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a b) (eqL s t)
  | _, _ => false

/-- Equality of lists of pairs of numbers. -/
def eqP : List (ℕ × ℕ) → List (ℕ × ℕ) → Bool
  | [], [] => true
  | a :: s, b :: t => and (Nat.beq a.1 b.1) (and (Nat.beq a.2 b.2) (eqP s t))
  | _, _ => false

/-- Is the state at the start of a window one of the listed states (proved by another evaluation)? -/
def isHole : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)) → ℕ → ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → Bool
  | [], _, _, _, _, _, _, _ => false
  | h :: t, Pi, N, S, PN, fu, F, OQ =>
    or (and (Nat.beq h.1 Pi) (and (Nat.beq h.2.1 N) (and (Nat.beq h.2.2.1 S) (and (Nat.beq h.2.2.2.1 PN)
        (and (Nat.beq h.2.2.2.2.1 fu) (and (eqL h.2.2.2.2.2.1 F) (eqP h.2.2.2.2.2.2 OQ)))))))
      (isHole t Pi N S PN fu F OQ)

-- Section 2. The same functions in the usual notation (all by unfolding).

theorem powMod_zero (v b e : ℕ) : powMod v 0 b e = 1 % v := rfl

theorem powMod_succ (v f b e : ℕ) :
    powMod v (f + 1) b e = (powMod v f b (e / 256)) ^ 256 * b ^ (e % 256) % v := rfl

theorem comp_eq (fu v : ℕ) : comp fu v =
    ((Nat.blt 47 v && !(Nat.beq (Nat.gcd v PRIM) 1)) || (Nat.blt 3 v && !(Nat.beq (powMod v fu 3 (v - 1)) 1))) := rfl

theorem memB_cons (v x : ℕ) (t : List ℕ) : memB v (x :: t) = (Nat.beq v x || memB v t) := rfl

theorem stepP_eq (N cw pc pw : ℕ) :
    stepP N cw pc pw = cond (Nat.ble (pw / pc * cw) (2 * N)) (pw / pc) (pw / pc / 2) := rfl

theorem gen_nil (N w pw : ℕ) (acc : List ℕ) : gen N [] w pw acc =
    cond (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N)) ((pw * w - 1) :: acc) acc := rfl

theorem gen_cons (N : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) : gen N (e :: t) w pw acc =
    cond (Nat.ble (e.1 * w) N) (gen N t (e.1 * w) (stepP N (e.1 * w) e.2 pw) (gen N t w pw acc))
      (gen N t w pw acc) := rfl

theorem genZ_zero (N : ℕ) (OQ : List (ℕ × ℕ)) (S w pw : ℕ) (acc : List ℕ) : genZ N OQ S 0 w pw acc = acc := rfl

theorem genZ_succ (N : ℕ) (OQ : List (ℕ × ℕ)) (S k w pw : ℕ) (acc : List ℕ) : genZ N OQ S (k + 1) w pw acc =
    cond (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
      (genZ N OQ S k (3 * w) (stepP N (3 * w) 2 pw) (gen N OQ w pw acc)) acc := rfl

theorem keepO_cons (y1 : ℕ) (e : ℕ × ℕ) (t : List (ℕ × ℕ)) :
    keepO y1 (e :: t) = cond (Nat.beq (y1 % e.1) 0) (keepO y1 t) (e :: keepO y1 t) := rfl

theorem consO_eq (y PN : ℕ) (OQ : List (ℕ × ℕ)) :
    consO y PN OQ = cond (isClosed y) OQ ((y, cond (Nat.ble (2 * PN) y) (2 * PN) PN) :: OQ) := rfl

theorem keepR_cons (y D S2 v : ℕ) (t : List ℕ) : keepR y D S2 (v :: t) =
    cond (!(Nat.beq v y) && (Nat.beq (Nat.gcd (v + 1) D) 1 && !(Nat.beq ((v + 1) * S2 % 3 ^ 8) 0)))
      (v :: keepR y D S2 t) (keepR y D S2 t) := rfl

theorem keepGe_cons (N x : ℕ) (t : List ℕ) :
    keepGe N (x :: t) = cond (Nat.ble N x) (x :: keepGe N t) (keepGe N t) := rfl

theorem upOkA_eq (Pi S : ℕ) : upOkA Pi S = Nat.ble (2 * 2187 * Pi) (2188 * S) := rfl

theorem ledgerGo_succ (S k r : ℕ) : ledgerGo S (k + 1) r =
    cond (Nat.beq (3 ^ (r + 1) * S % 3 ^ 8) 0) r (ledgerGo S k (r + 1)) := rfl

theorem lowOkA_eq (OQ : List (ℕ × ℕ)) (S Pi N : ℕ) : lowOkA OQ S Pi N =
    (Nat.ble 5 N && Nat.blt ((2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (OQ.length + ledgerLeftA S + 1))
      (2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ (OQ.length + ledgerLeftA S) * (N - 3))) := rfl

theorem advN_eq (N : ℕ) : advN N = 2 * N - 1 := rfl

theorem advP_eq (PN N' : ℕ) : advP PN N' = cond (Nat.ble (2 * PN) N') (2 * PN) PN := rfl

theorem advFu_eq (fu N' : ℕ) : advFu fu N' = cond (Nat.ble (2 * N') (256 ^ fu)) fu (fu + 1) := rfl

theorem beq_false_iff {a b : ℕ} : Nat.beq a b = false ↔ a ≠ b := by
  constructor
  · intro h he
    rw [he, Nat.beq_refl] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.beq a b
    · rfl
    · exact absurd (Nat.eq_of_beq_eq_true hb) h

theorem ble_false {a b : ℕ} : Nat.ble a b = false ↔ b < a := by
  constructor
  · intro h
    by_contra hlt
    rw [Nat.ble_eq_true_of_le (not_lt.mp hlt)] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.ble a b
    · rfl
    · exact absurd (Nat.le_of_ble_eq_true hb) (not_le.mpr h)

theorem blt_false {a b : ℕ} : Nat.blt a b = false ↔ b ≤ a := by
  constructor
  · intro h
    by_contra hlt
    have h2 : Nat.blt a b = true := by
      rw [Nat.blt_eq]
      exact not_le.mp hlt
    rw [h2] at h
    exact absurd h (by simp)
  · intro h
    cases hb : Nat.blt a b
    · rfl
    · rw [Nat.blt_eq] at hb
      exact absurd hb (not_lt.mpr h)

-- Section 3. The setting.

/-- The product of the `x + 1`. -/
def succProd (X : List ℕ) : ℕ := (X.map (fun x => x + 1)).prod

/-- The open members of `X`: not closed, and dividing no `x + 1` with `x` in `X`. -/
def opens (X : List ℕ) : List ℕ :=
  X.filter (fun c => !(isClosed c) && X.all (fun x => (x + 1) % c != 0))

/-- What is known about the set `P` of simple odd primes. -/
structure Ctx (excluded : ℕ → Bool) (P : Finset ℕ) (m : ℕ) : Prop where
  hP : ∀ p ∈ P, p.Prime ∧ p ≠ 2
  hz : 3 ∉ P
  E : (2 ^ m + 1) * 2188 * ∏ p ∈ P, (p + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, p
  s1 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, c ∣ p + 1 → c ∈ P
  s3 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ∀ p' ∈ P, c ∣ p + 1 → c ∣ p' + 1 → p = p'
  s6 : ∀ c : ℕ, c.Prime → c ≠ 2 → c ≠ 3 → ∀ p ∈ P, ¬ c * c ∣ p + 1
  hc547 : ∀ p ∈ P, ¬ 547 ∣ p + 1
  hc17 : ∀ p ∈ P, ¬ 17 ∣ p + 1
  led : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1)
  hm : 64 ≤ m
  excludes : ∀ p ∈ P, excluded p = false

/-- What the numbers of a state say about the list `X` of known simple primes. -/
structure Base (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  xP : ∀ x ∈ X, x ∈ P
  nd : X.Nodup
  hS : S = succProd X
  hPi : Pi = X.prod
  oq : ∀ e ∈ OQ, e.1 ∈ X ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2
  op : ∀ c ∈ opens X, ∃ e ∈ OQ, e.1 = c
  fX : ∀ x ∈ F, x ∈ X
  pn : ∃ k, PN = 2 ^ k
  pn1 : PN ≤ N
  pn2 : N < 2 * PN
  hfu : 2 * N ≤ 256 ^ fu

/-- The state at the start of a window: every simple prime below `N` is in `X`, and the members of `X` that are
at least `N` are listed in `F`. -/
structure Inv (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cl : ∀ p ∈ P, p < N → p ∈ X
  fge : ∀ x ∈ X, N ≤ x → x ∈ F

/-- The state inside a window: every simple prime below `2 * N - 1` is in `X` or among the candidates `l` still
to be decided. -/
structure Win (P : Finset ℕ) (X : List ℕ) (N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ)
    (l : List ℕ) : Prop where
  base : Base P X N PN fu F OQ S Pi
  cov : ∀ p ∈ P, p + 1 < 2 * N → p ∈ X ∨ p ∈ l
  xb : ∀ x ∈ X, x ∈ F ∨ x + 1 < 2 * N
  lX : ∀ v ∈ l, v ∈ X → v ∈ F
  lb : ∀ v ∈ l, N ≤ v ∧ v + 1 < 2 * N

-- Section 4. Elementary lemmas.

theorem powMod_eq (v : ℕ) : ∀ (f b e : ℕ), e < 256 ^ f → powMod v f b e = b ^ e % v
  | 0, b, e, h => by
    have he : e = 0 := by
      rw [pow_zero] at h
      omega
    rw [he, pow_zero, powMod_zero]
  | f + 1, b, e, h => by
    have hlt : e / 256 < 256 ^ f := by
      rw [pow_succ] at h
      omega
    rw [powMod_succ, powMod_eq v f b (e / 256) hlt]
    conv_rhs => rw [← Nat.div_add_mod e 256, pow_add, pow_mul']
    rw [Nat.mul_mod, ← Nat.pow_mod, ← Nat.mul_mod]

theorem prim_coprime {p : ℕ} (hp : p.Prime) (h47 : 47 < p) : Nat.gcd p PRIM = 1 := by
  have hP : PRIM = ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ).prod := by decide
  have hsm : ∀ a ∈ ([3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47] : List ℕ), 0 < a ∧ a ≤ 47 := by decide
  refine (Nat.Prime.coprime_iff_not_dvd hp).mpr fun hd => ?_
  rw [hP] at hd
  obtain ⟨a, ha, hpa⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hp)).mp hd
  have h1 := Nat.le_of_dvd (hsm a ha).1 hpa
  have h2 := (hsm a ha).2
  omega

theorem not_comp {p fu : ℕ} (hp : p.Prime) (hfu : p - 1 < 256 ^ fu) : comp fu p = false := by
  rw [comp_eq, Bool.or_eq_false_iff, Bool.and_eq_false_iff, Bool.and_eq_false_iff]
  refine ⟨?_, ?_⟩
  · by_cases h47 : 47 < p
    · right
      rw [prim_coprime hp h47]
      rfl
    · left
      rw [blt_false]
      omega
  · by_cases h3 : 3 < p
    · right
      have hcop : Nat.Coprime 3 p := (Nat.coprime_primes Nat.prime_three hp).mpr (by omega)
      have h := Nat.ModEq.pow_totient hcop
      rw [Nat.totient_prime hp] at h
      have h1 : 3 ^ (p - 1) % p = 1 := by
        have h2 : 3 ^ (p - 1) % p = 1 % p := h
        rw [Nat.mod_eq_of_lt (by omega : 1 < p)] at h2
        exact h2
      rw [powMod_eq p fu 3 (p - 1) hfu, h1]
      rfl
    · left
      rw [blt_false]
      omega

theorem memB_iff (v : ℕ) : ∀ l : List ℕ, memB v l = true ↔ v ∈ l
  | [] => by simp [memB]
  | x :: t => by
    rw [memB_cons, Bool.or_eq_true, memB_iff v t, List.mem_cons]
    constructor
    · rintro (h | h)
      · exact Or.inl (Nat.eq_of_beq_eq_true h)
      · exact Or.inr h
    · rintro (h | h)
      · exact Or.inl (h ▸ Nat.beq_refl v)
      · exact Or.inr h

theorem mem_keepO (y1 : ℕ) : ∀ (t : List (ℕ × ℕ)) (e : ℕ × ℕ), e ∈ keepO y1 t ↔ e ∈ t ∧ ¬ e.1 ∣ y1
  | [], e => by
    have h0 : keepO y1 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, e => by
    rw [keepO_cons]
    cases hd : Nat.beq (y1 % a.1) 0
    · have hna : ¬ a.1 ∣ y1 := fun hdv => beq_false_iff.mp hd (Nat.mod_eq_zero_of_dvd hdv)
      rw [cond_false, List.mem_cons, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, hna⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩
    · have ha : a.1 ∣ y1 := Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hd)
      rw [cond_true, List.mem_cons, mem_keepO y1 t e]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd ha h2
        · exact ⟨h, h2⟩

theorem mem_keepR (y D S2 : ℕ) : ∀ (t : List ℕ) (v : ℕ), v ∈ keepR y D S2 t ↔
    v ∈ t ∧ v ≠ y ∧ Nat.gcd (v + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (v + 1) * S2
  | [], v => by
    have h0 : keepR y D S2 [] = [] := rfl
    rw [h0]
    simp
  | a :: t, v => by
    rw [keepR_cons]
    cases hd : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 && !(Nat.beq ((a + 1) * S2 % 3 ^ 8) 0)))
    · have hna : ¬ (a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (a + 1) * S2) := by
        rintro ⟨h1, h2, h3⟩
        have hb : (!(Nat.beq a y) && (Nat.beq (Nat.gcd (a + 1) D) 1 &&
            !(Nat.beq ((a + 1) * S2 % 3 ^ 8) 0))) = true := by
          rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff]
          exact ⟨h1, by rw [h2]; rfl, fun h0 => h3 (Nat.dvd_of_mod_eq_zero h0)⟩
        rw [hb] at hd
        exact absurd hd (by simp)
      rw [cond_false, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · rw [Bool.and_eq_true, Bool.and_eq_true, Bool.not_eq_true', Bool.not_eq_true', beq_false_iff, beq_false_iff] at hd
      have ha : a ≠ y ∧ Nat.gcd (a + 1) D = 1 ∧ ¬ 3 ^ 8 ∣ (a + 1) * S2 :=
        ⟨hd.1, Nat.eq_of_beq_eq_true hd.2.1, fun h0 => hd.2.2 (Nat.mod_eq_zero_of_dvd h0)⟩
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepR y D S2 t v]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem mem_keepGe (N : ℕ) : ∀ (t : List ℕ) (x : ℕ), x ∈ keepGe N t ↔ x ∈ t ∧ N ≤ x
  | [], x => by
    have h0 : keepGe N [] = [] := rfl
    rw [h0]
    simp
  | a :: t, x => by
    rw [keepGe_cons]
    cases hd : Nat.ble N a
    · have hna : ¬ N ≤ a := not_le.mpr (ble_false.mp hd)
      rw [cond_false, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro ⟨h, h2⟩
        exact ⟨Or.inr h, h2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact absurd h2 hna
        · exact ⟨h, h2⟩
    · have ha : N ≤ a := Nat.le_of_ble_eq_true hd
      rw [cond_true, List.mem_cons, List.mem_cons, mem_keepGe N t x]
      constructor
      · rintro (rfl | h)
        · exact ⟨Or.inl rfl, ha⟩
        · exact ⟨Or.inr h.1, h.2⟩
      · rintro ⟨rfl | h, h2⟩
        · exact Or.inl rfl
        · exact Or.inr ⟨h, h2⟩

theorem eqL_eq : ∀ (s t : List ℕ), eqL s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqL [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqL (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, b :: t, h => by
    have h0 : eqL (a :: s) (b :: t) = (Nat.beq a b && eqL s t) := rfl
    rw [h0, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq s t h.2]

theorem eqP_eq : ∀ (s t : List (ℕ × ℕ)), eqP s t = true → s = t
  | [], [], _ => rfl
  | [], b :: t, h => by
    have h0 : eqP [] (b :: t) = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | a :: s, [], h => by
    have h0 : eqP (a :: s) [] = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2) :: s, (b1, b2) :: t, h => by
    have h0 : eqP ((a1, a2) :: s) ((b1, b2) :: t) = (Nat.beq a1 b1 && (Nat.beq a2 b2 && eqP s t)) := rfl
    rw [h0, Bool.and_eq_true, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, Nat.eq_of_beq_eq_true h.2.1, eqP_eq s t h.2.2]

theorem isHole_mem : ∀ (hs : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) (Pi N S PN fu : ℕ) (F : List ℕ)
    (OQ : List (ℕ × ℕ)), isHole hs Pi N S PN fu F OQ = true → (Pi, N, S, PN, fu, F, OQ) ∈ hs
  | [], Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole [] Pi N S PN fu F OQ = false := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | (a1, a2, a3, a4, a5, a6, a7) :: t, Pi, N, S, PN, fu, F, OQ, h => by
    have h0 : isHole ((a1, a2, a3, a4, a5, a6, a7) :: t) Pi N S PN fu F OQ =
        ((Nat.beq a1 Pi && (Nat.beq a2 N && (Nat.beq a3 S && (Nat.beq a4 PN && (Nat.beq a5 fu &&
          (eqL a6 F && eqP a7 OQ)))))) || isHole t Pi N S PN fu F OQ) := rfl
    rw [h0, Bool.or_eq_true] at h
    rcases h with h | h
    · simp only [Bool.and_eq_true] at h
      obtain ⟨h1, h2, h3, h4, h5, h6, h7⟩ := h
      rw [Nat.eq_of_beq_eq_true h1, Nat.eq_of_beq_eq_true h2, Nat.eq_of_beq_eq_true h3,
        Nat.eq_of_beq_eq_true h4, Nat.eq_of_beq_eq_true h5, eqL_eq _ _ h6, eqP_eq _ _ h7]
      exact List.mem_cons_self
    · exact List.mem_cons_of_mem _ (isHole_mem t _ _ _ _ _ _ _ h)

theorem dvd_of_primes {d D : ℕ} (hsq : ∀ c : ℕ, c.Prime → ¬ c * c ∣ d)
    (h : ∀ c : ℕ, c.Prime → c ∣ d → c ∣ D) : d ∣ D := by
  refine (Nat.dvd_iff_prime_pow_dvd_dvd D d).mpr fun c k hc hck => ?_
  rcases k with _ | _ | k
  · rw [pow_zero]
    exact one_dvd _
  · rw [zero_add, pow_one] at hck ⊢
    exact h c hc hck
  · exact absurd ((Dvd.intro (c ^ k) (by ring) : c * c ∣ c ^ (k + 1 + 1)).trans hck) (hsq c hc)

theorem isClosed_false {c : ℕ} : isClosed c = false ↔ c ≠ 547 ∧ c ≠ 17 := by
  unfold isClosed
  simp only [Bool.or_eq_false_iff, beq_false_iff]

theorem mem_opens_iff {X : List ℕ} {c : ℕ} :
    c ∈ opens X ↔ c ∈ X ∧ isClosed c = false ∧ ∀ x ∈ X, ¬ c ∣ x + 1 := by
  unfold opens
  rw [List.mem_filter, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  constructor
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx hd => ?_⟩
    have h4 := h3 x hx
    rw [bne_iff_ne] at h4
    exact h4 (Nat.mod_eq_zero_of_dvd hd)
  · rintro ⟨h1, h2, h3⟩
    refine ⟨h1, h2, fun x hx => ?_⟩
    rw [bne_iff_ne]
    exact fun h0 => h3 x hx (Nat.dvd_of_mod_eq_zero h0)

theorem succProd_cons (y : ℕ) (X : List ℕ) : succProd (y :: X) = (y + 1) * succProd X := by
  unfold succProd
  rw [List.map_cons, List.prod_cons]

theorem succProd_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, (x + 1) = succProd X :=
  List.prod_toFinset _ hn

theorem prod_eq {X : List ℕ} (hn : X.Nodup) : ∏ x ∈ X.toFinset, x = X.prod := by
  rw [List.prod_toFinset _ hn, List.map_id']

/-- The ledger: a set `T` of simple primes outside `X` contributes its `q + 1` next to those of `X`. -/
theorem prod_mul_dvd {P : Finset ℕ} {X : List ℕ} (hXP : ∀ x ∈ X, x ∈ P) (hn : X.Nodup)
    {T : Finset ℕ} (hT : T ⊆ P) (hTX : ∀ q ∈ T, q ∉ X) :
    (∏ q ∈ T, (q + 1)) * succProd X ∣ ∏ p ∈ P, (p + 1) := by
  have hdisj : Disjoint T X.toFinset :=
    Finset.disjoint_left.mpr fun q hq hqX => hTX q hq (List.mem_toFinset.mp hqX)
  rw [← succProd_eq hn, ← Finset.prod_union hdisj]
  exact Finset.prod_dvd_prod_of_subset _ _ _
    (Finset.union_subset hT fun x hx => hXP x (List.mem_toFinset.mp hx))

theorem pow_mul_dvd {a b s : ℕ} (hab : a ≤ b) (h : 3 ^ 8 ∣ 3 ^ a * s) :
    3 ^ 8 ∣ 3 ^ b * s :=
  h.trans (Nat.mul_dvd_mul_right (pow_dvd_pow 3 hab) s)

theorem ledgerGo_spec (S : ℕ) : ∀ (k r c : ℕ), ¬ 3 ^ 8 ∣ 3 ^ c * S → c ≤ r + k → c ≤ ledgerGo S k r
  | 0, r, c, _, hc => by
    have h0 : ledgerGo S 0 r = r := rfl
    rw [h0]
    omega
  | k + 1, r, c, h, hc => by
    rw [ledgerGo_succ]
    cases hb : Nat.beq (3 ^ (r + 1) * S % 3 ^ 8) 0
    · rw [cond_false]
      exact ledgerGo_spec S k (r + 1) c h (by omega)
    · rw [cond_true]
      by_contra hlt
      exact h (pow_mul_dvd (by omega) (Nat.dvd_of_mod_eq_zero (Nat.eq_of_beq_eq_true hb)))

theorem ledger_spec {S c : ℕ} (h : ¬ 3 ^ 8 ∣ 3 ^ c * S) : c ≤ ledgerLeftA S := by
  refine ledgerGo_spec S 7 0 c h ?_
  by_contra hlt
  exact h (Dvd.dvd.mul_right (pow_dvd_pow 3 (by omega)) S)

-- Section 5. The candidates.

theorem pow_unique {N w a i : ℕ} (h1 : N < 2 ^ a * w) (h2 : 2 ^ a * w ≤ 2 * N)
    (h3 : N < 2 ^ i * w) (h4 : 2 ^ i * w < 2 * N) : 2 ^ a * w = 2 ^ i * w := by
  rcases Nat.lt_trichotomy a i with h | h | h
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (a + 1) * w = 2 * (2 ^ a * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega
  · rw [h]
  · have h5 := Nat.mul_le_mul_right w (Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt h))
    have e : 2 ^ (i + 1) * w = 2 * (2 ^ i * w) := by rw [pow_succ]; ring
    rw [Nat.succ_eq_add_one, e] at h5
    omega

theorem stepP_inv {N c pc w pw k : ℕ} (hpw : ∃ a, pw = 2 ^ a) (h1 : N < pw * w) (h2 : pw * w ≤ 2 * N)
    (hk : pc = 2 ^ k) (hk1 : pc ≤ c) (hk2 : c < 2 * pc) (hcw : c * w ≤ N) :
    (∃ a', stepP N (c * w) pc pw = 2 ^ a') ∧ N < stepP N (c * w) pc pw * (c * w) ∧
      stepP N (c * w) pc pw * (c * w) ≤ 2 * N := by
  obtain ⟨a, rfl⟩ := hpw
  subst hk
  have hka : k < a := by
    by_contra hge
    have h3 : 2 ^ a ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) (not_lt.mp hge)
    have h4 : 2 ^ a * w ≤ c * w := Nat.mul_le_mul_right w (h3.trans hk1)
    omega
  obtain ⟨b, rfl⟩ : ∃ b, a = k + (b + 1) := ⟨a - k - 1, by omega⟩
  have hdiv : 2 ^ (k + (b + 1)) / 2 ^ k = 2 ^ (b + 1) := by
    rw [pow_add]
    exact Nat.mul_div_cancel_left _ (by positivity)
  have hlow : 2 ^ (k + (b + 1)) * w ≤ 2 ^ (b + 1) * (c * w) := by
    have e : 2 ^ (k + (b + 1)) * w = 2 ^ (b + 1) * (2 ^ k * w) := by rw [pow_add]; ring
    rw [e]
    exact Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w hk1)
  rw [stepP_eq, hdiv]
  cases hg : Nat.ble (2 ^ (b + 1) * (c * w)) (2 * N)
  · have hgt : 2 * N < 2 ^ (b + 1) * (c * w) := ble_false.mp hg
    have hhalf : 2 ^ (b + 1) / 2 = 2 ^ b := by
      rw [pow_succ]
      exact Nat.mul_div_cancel _ (by norm_num)
    rw [cond_false, hhalf]
    refine ⟨⟨b, rfl⟩, ?_, ?_⟩
    · have e : 2 ^ (b + 1) * (c * w) = 2 * (2 ^ b * (c * w)) := by rw [pow_succ]; ring
      rw [e] at hgt
      omega
    · have h5 : 2 ^ b * (c * w) ≤ 2 ^ b * (2 * 2 ^ k * w) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_right w (Nat.le_of_lt hk2))
      have e : 2 ^ b * (2 * 2 ^ k * w) = 2 ^ (k + (b + 1)) * w := by rw [pow_add, pow_succ]; ring
      rw [e] at h5
      exact h5.trans h2
  · rw [cond_true]
    exact ⟨⟨b + 1, rfl⟩, lt_of_lt_of_le h1 hlow, Nat.le_of_ble_eq_true hg⟩

theorem acc_sub_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ gen N t w pw acc
  | [], w, pw, acc, v, h => by
    rw [gen_nil]
    cases (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact List.mem_cons_of_mem _ h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons]
    cases Nat.ble (e.1 * w) N
    · rw [cond_false]
      exact acc_sub_gen N t w pw acc v h
    · rw [cond_true]
      exact acc_sub_gen N t _ _ _ v (acc_sub_gen N t w pw acc v h)

theorem gen_bounds (N : ℕ) : ∀ (t : List (ℕ × ℕ)) (w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ gen N t w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | [], w, pw, acc, v, h => by
    rw [gen_nil] at h
    cases hb : (Nat.blt N (pw * w) && Nat.blt (pw * w) (2 * N))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq] at hb
      rcases List.mem_cons.mp h with rfl | h
      · right
        omega
      · exact Or.inl h
  | e :: t, w, pw, acc, v, h => by
    rw [gen_cons] at h
    cases hb : Nat.ble (e.1 * w) N
    · rw [hb, cond_false] at h
      exact gen_bounds N t w pw acc v h
    · rw [hb, cond_true] at h
      rcases gen_bounds N t _ _ _ v h with h | h
      · exact gen_bounds N t w pw acc v h
      · exact Or.inr h

theorem mem_gen (N : ℕ) : ∀ (t : List (ℕ × ℕ)),
    (∀ e ∈ t, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) →
    ∀ (w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ d : ℕ, d ∣ (t.map Prod.fst).prod → d * w ≤ N →
    ∀ (T i : ℕ), T = 2 ^ i * (d * w) → N < T → T < 2 * N → T - 1 ∈ gen N t w pw acc
  | [], _, w, pw, acc, ⟨a, ha⟩, h1, h2, d, hd, _, T, i, hT, hNT, hT2 => by
    rw [List.map_nil, List.prod_nil, Nat.dvd_one] at hd
    subst hd
    rw [one_mul] at hT
    have hEq : pw * w = T := by
      rw [ha, hT]
      rw [ha] at h1 h2
      rw [hT] at hNT hT2
      exact pow_unique h1 h2 hNT hT2
    have hg : (Nat.blt N T && Nat.blt T (2 * N)) = true := by
      rw [Bool.and_eq_true, Nat.blt_eq, Nat.blt_eq]
      exact ⟨hNT, hT2⟩
    rw [gen_nil, hEq, hg, cond_true]
    exact List.mem_cons_self
  | e :: t, hl, w, pw, acc, hpw, h1, h2, d, hd, hle, T, i, hT, hNT, hT2 => by
    have he := hl e List.mem_cons_self
    have ht : ∀ x ∈ t, x.1.Prime ∧ ∃ k, x.2 = 2 ^ k ∧ x.2 ≤ x.1 ∧ x.1 < 2 * x.2 :=
      fun x hx => hl x (List.mem_cons_of_mem _ hx)
    rw [List.map_cons, List.prod_cons] at hd
    rw [gen_cons]
    by_cases hcd : e.1 ∣ d
    · obtain ⟨d', rfl⟩ := hcd
      have hd' : d' ∣ (t.map Prod.fst).prod := Nat.dvd_of_mul_dvd_mul_left he.1.pos hd
      have hd'0 : 0 < d' := by
        rcases Nat.eq_zero_or_pos d' with h0 | h0
        · rw [h0, mul_zero, zero_mul, mul_zero] at hT
          omega
        · exact h0
      have hcw : e.1 * w ≤ N := (Nat.mul_le_mul_right w (Nat.le_mul_of_pos_right e.1 hd'0)).trans hle
      have hg : Nat.ble (e.1 * w) N = true := Nat.ble_eq_true_of_le hcw
      obtain ⟨k, hk, hk1, hk2⟩ := he.2
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv hpw h1 h2 hk hk1 hk2 hcw
      rw [hg, cond_true]
      refine mem_gen N t ht (e.1 * w) (stepP N (e.1 * w) e.2 pw) _ hpw' h1' h2' d' hd' ?_ T i ?_ hNT hT2
      · have e2 : d' * (e.1 * w) = e.1 * d' * w := by ring
        rw [e2]
        exact hle
      · rw [hT]
        ring
    · have hcop : Nat.Coprime d e.1 := ((Nat.Prime.coprime_iff_not_dvd he.1).mpr hcd).symm
      rw [mul_comm] at hd
      have hd' : d ∣ (t.map Prod.fst).prod := Nat.Coprime.dvd_of_dvd_mul_right hcop hd
      have ih := mem_gen N t ht w pw acc hpw h1 h2 d hd' hle T i hT hNT hT2
      cases hg : Nat.ble (e.1 * w) N
      · rw [cond_false]
        exact ih
      · rw [cond_true]
        exact acc_sub_gen N t _ _ _ _ ih

theorem acc_sub_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ acc → v ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, h => h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ]
    cases (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
    · rw [cond_false]
      exact h
    · rw [cond_true]
      exact acc_sub_genZ N OQ S k _ _ _ v (acc_sub_gen N OQ w pw acc v h)

theorem genZ_bounds (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ) : ∀ (k w pw : ℕ) (acc : List ℕ) (v : ℕ),
    v ∈ genZ N OQ S k w pw acc → v ∈ acc ∨ (N ≤ v ∧ v + 1 < 2 * N)
  | 0, _, _, _, _, h => Or.inl h
  | k + 1, w, pw, acc, v, h => by
    rw [genZ_succ] at h
    cases hb : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0))
    · rw [hb, cond_false] at h
      exact Or.inl h
    · rw [hb, cond_true] at h
      rcases genZ_bounds N OQ S k _ _ _ v h with h | h
      · exact gen_bounds N OQ w pw acc v h
      · exact Or.inr h

theorem mem_genZ (N : ℕ) (OQ : List (ℕ × ℕ)) (S : ℕ)
    (hOQ : ∀ e ∈ OQ, e.1.Prime ∧ ∃ k, e.2 = 2 ^ k ∧ e.2 ≤ e.1 ∧ e.1 < 2 * e.2) :
    ∀ (k w pw : ℕ) (acc : List ℕ), (∃ a, pw = 2 ^ a) → N < pw * w → pw * w ≤ 2 * N →
    ∀ (j d : ℕ), j < k → d ∣ (OQ.map Prod.fst).prod → 3 ^ j * w * d ≤ N →
    ¬ 3 ^ 8 ∣ 3 ^ j * w * S →
    ∀ (T i : ℕ), T = 2 ^ i * (3 ^ j * w * d) → N < T → T < 2 * N → T - 1 ∈ genZ N OQ S k w pw acc
  | 0, _, _, _, _, _, _, _, _, hj, _, _, _, _, _, _, _, _ => absurd hj (Nat.not_lt_zero _)
  | k + 1, w, pw, acc, hpw, h1, h2, j, d, hj, hd, hle, hled, T, i, hT, hNT, hT2 => by
    have hd0 : 0 < d := by
      rcases Nat.eq_zero_or_pos d with h0 | h0
      · rw [h0, mul_zero, mul_zero] at hT
        omega
      · exact h0
    have hw0 : 0 < w := by
      rcases Nat.eq_zero_or_pos w with h0 | h0
      · rw [h0, mul_zero, zero_mul, mul_zero] at hT
        omega
      · exact h0
    have hzj : 0 < 3 ^ j := by positivity
    have hwN : w ≤ N := by
      have h3 : w ≤ 3 ^ j * w := Nat.le_mul_of_pos_left w hzj
      exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
    have hguard : (Nat.ble w N && !(Nat.beq (w * S % 3 ^ 8) 0)) = true := by
      rw [Bool.and_eq_true, Bool.not_eq_true', beq_false_iff]
      refine ⟨Nat.ble_eq_true_of_le hwN, fun h0 => hled ?_⟩
      have e : 3 ^ j * w * S = 3 ^ j * (w * S) := by ring
      rw [e]
      exact Dvd.dvd.mul_left (Nat.dvd_of_mod_eq_zero h0) _
    rw [genZ_succ, hguard, cond_true]
    rcases j with _ | j
    · apply acc_sub_genZ
      rw [pow_zero, one_mul] at hT hle
      refine mem_gen N OQ hOQ w pw acc hpw h1 h2 d hd ?_ T i ?_ hNT hT2
      · rw [mul_comm]
        exact hle
      · rw [hT, mul_comm d w]
    · have hZw : 3 * w ≤ N := by
        have h3 : 3 * w ≤ 3 ^ (j + 1) * w :=
          Nat.mul_le_mul_right w (Nat.le_self_pow (by omega) 3)
        exact (h3.trans (Nat.le_mul_of_pos_right _ hd0)).trans hle
      obtain ⟨hpw', h1', h2'⟩ := stepP_inv (c := 3) (pc := 2) (k := 1) hpw h1 h2 (by norm_num)
        (by norm_num) (by norm_num) hZw
      have e : 3 ^ j * (3 * w) = 3 ^ (j + 1) * w := by rw [pow_succ]; ring
      refine mem_genZ N OQ S hOQ k (3 * w) (stepP N (3 * w) 2 pw) _ hpw' h1' h2' j d (by omega) hd ?_ ?_
        T i ?_ hNT hT2
      · rw [e]
        exact hle
      · rw [e]
        exact hled
      · rw [e]
        exact hT

/-- A simple prime of the window `[N, 2 * N - 1)` outside `X` is one of the candidates. -/
theorem cand_mem {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    {p : ℕ} (hp : p ∈ P) (hpN : ¬ p < N) (hpN' : p + 1 < 2 * N) (hpX : p ∉ X) :
    p ∈ genZ N OQ S 8 1 (2 * PN) [] := by
  have hpp := (C.hP p hp).1
  have hp2 := (C.hP p hp).2
  have hpodd : p % 2 = 1 := by
    rcases hpp.eq_two_or_odd with h2 | h2
    · exact absurd h2 hp2
    · exact h2
  obtain ⟨i, u, hu, hiu⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := p + 1) (by omega) 2 (by norm_num)
  have hu0 : u ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hiu
    omega
  obtain ⟨j, d, hd, hjd⟩ := Nat.exists_eq_pow_mul_and_not_dvd (n := u) hu0 3 (by norm_num)
  have hdvd : d ∣ p + 1 := ⟨2 ^ i * 3 ^ j, by rw [hiu, hjd]; ring⟩
  have hprime : ∀ c : ℕ, c.Prime → c ∣ d → c ≠ 2 ∧ c ≠ 3 := fun c _ hcd =>
    ⟨fun h2 => hu (by rw [hjd]; exact (h2 ▸ hcd).mul_left _), fun hz => hd (hz ▸ hcd)⟩
  have hopen : ∀ c : ℕ, c.Prime → c ∣ d → c ∈ opens X := fun c hc hcd => by
    obtain ⟨hc2, hcz⟩ := hprime c hc hcd
    have hcp : c ∣ p + 1 := hcd.trans hdvd
    have hcP : c ∈ P := C.s1 c hc hc2 hcz p hp hcp
    have h2c := two_mul_le hc hc2 hpp hp2 hcp
    have hcX : c ∈ X := hcl c hcP (by omega)
    refine mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 p hp (e ▸ hcp), fun e => C.hc17 p hp (e ▸ hcp)⟩, fun x hx hcx => ?_⟩
    exact hpX ((C.s3 c hc hc2 hcz p hp x (b.xP x hx) hcp hcx) ▸ hx)
  have hdD : d ∣ (OQ.map Prod.fst).prod := dvd_of_primes
    (fun c hc hcc => by
      obtain ⟨hc2, hcz⟩ := hprime c hc ((Dvd.intro c rfl : c ∣ c * c).trans hcc)
      exact C.s6 c hc hc2 hcz p hp (hcc.trans hdvd))
    (fun c hc hcd => by
      obtain ⟨e, he, hec⟩ := b.op c (hopen c hc hcd)
      exact hec ▸ List.dvd_prod (List.mem_map.mpr ⟨e, he, rfl⟩))
  have hjdvd : 3 ^ j ∣ p + 1 := ⟨2 ^ i * d, by rw [hiu, hjd]; ring⟩
  have hjL : j < 8 := by
    by_contra hj
    exact C.led (((pow_dvd_pow 3 (by omega : 8 ≤ j)).trans hjdvd).trans
      (Finset.dvd_prod_of_mem (fun q => q + 1) hp))
  have hi1 : 1 ≤ i := by
    by_contra hi
    have hi0 : i = 0 := by omega
    rw [hi0, pow_zero, one_mul] at hiu
    exact hu ⟨(p + 1) / 2, by omega⟩
  have hpw : p + 1 = 2 ^ i * (3 ^ j * 1 * d) := by rw [hiu, hjd]; ring
  have hwN : 3 ^ j * 1 * d ≤ N := by
    by_contra hNw
    have h2 : 2 ^ 1 * (3 ^ j * 1 * d) ≤ 2 ^ i * (3 ^ j * 1 * d) :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by norm_num) hi1)
    omega
  have hled : ¬ 3 ^ 8 ∣ 3 ^ j * 1 * S := fun h2 => by
    rw [mul_one, b.hS] at h2
    have h3 : 3 ^ j * succProd X ∣ (p + 1) * succProd X := Nat.mul_dvd_mul_right hjdvd _
    have h4 := prod_mul_dvd b.xP b.nd (T := {p}) (Finset.singleton_subset_iff.mpr hp)
      (fun q hq => (Finset.mem_singleton.mp hq) ▸ hpX)
    rw [Finset.prod_singleton] at h4
    exact C.led (h2.trans (h3.trans h4))
  obtain ⟨kp, hkp⟩ := b.pn
  have hmem := mem_genZ N OQ S
    (fun e he => ⟨(C.hP _ (b.xP _ (b.oq e he).1)).1, (b.oq e he).2⟩) 8 1 (2 * PN) []
    ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩ (by have := b.pn2; omega) (by have := b.pn1; omega)
    j d hjL hdD hwN hled (p + 1) i hpw (by omega) hpN'
  rwa [Nat.add_sub_cancel] at hmem

-- Section 6. The two contradictions.

theorem up_kill {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hchk : upOkA Pi S = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [upOkA_eq, b.hS, b.hPi, Nat.ble_eq] at hchk
  have hF : X.toFinset ⊆ P := fun x hx => hXP x (List.mem_toFinset.mp hx)
  have h1 := Finset.prod_sdiff hF (f := fun p => p + 1)
  have h2 := Finset.prod_sdiff hF (f := fun p => p)
  rw [succProd_eq hXn] at h1
  rw [prod_eq hXn] at h2
  have hQ : ∏ p ∈ P \ X.toFinset, p ≤ ∏ p ∈ P \ X.toFinset, (p + 1) :=
    Finset.prod_le_prod (fun i _ => Nat.zero_le _) (fun i _ => Nat.le_succ i)
  have hpos : 0 < ∏ p ∈ P \ X.toFinset, (p + 1) := Finset.prod_pos fun p _ => Nat.succ_pos p
  have hSpos : 0 < succProd X := by
    unfold succProd
    exact List.prod_pos (fun a ha => by
      obtain ⟨x, -, rfl⟩ := List.mem_map.mp ha
      exact Nat.succ_pos x)
  have E := C.E
  rw [← h1, ← h2] at E
  have key : 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod) <
      (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) :=
    calc 2 ^ (m + 1) * 2187 * ((∏ p ∈ P \ X.toFinset, p) * X.prod)
        = 2 ^ m * ((∏ p ∈ P \ X.toFinset, p) * (2 * 2187 * X.prod)) := by ring
      _ ≤ 2 ^ m * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_le_mul_left _ (Nat.mul_le_mul hQ hchk)
      _ < (2 ^ m + 1) * ((∏ p ∈ P \ X.toFinset, (p + 1)) * (2188 * succProd X)) :=
          Nat.mul_lt_mul_of_pos_right (Nat.lt_succ_self _) (Nat.mul_pos hpos (Nat.mul_pos (by norm_num) hSpos))
      _ = (2 ^ m + 1) * 2188 * ((∏ p ∈ P \ X.toFinset, (p + 1)) * succProd X) := by ring
  exact absurd E.symm (Nat.ne_of_lt key)

theorem balance_q {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) :
    (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) * ∏ p ∈ P, (1 + 1 / (p : ℚ)) = 2 := by
  have hpos : ∀ p ∈ P, 0 < p := fun p hp => (C.hP p hp).1.pos
  have hY : (0 : ℚ) < ∏ p ∈ P, (p : ℚ) := Finset.prod_pos fun p hp => by exact_mod_cast hpos p hp
  have hcast : ((2 : ℚ) ^ m + 1) * 2188 * ∏ p ∈ P, ((p : ℚ) + 1) = 2 ^ (m + 1) * 2187 * ∏ p ∈ P, (p : ℚ) := by
    have h := congrArg (Nat.cast : ℕ → ℚ) C.E
    push_cast at h
    exact h
  have e : ∏ p ∈ P, (1 + 1 / (p : ℚ)) = (∏ p ∈ P, ((p : ℚ) + 1)) / ∏ p ∈ P, (p : ℚ) := by
    rw [← Finset.prod_div_distrib]
    refine Finset.prod_congr rfl fun p hp => ?_
    have : (0 : ℚ) < p := by exact_mod_cast hpos p hp
    field_simp
  have h2 : (0 : ℚ) < (2 : ℚ) ^ m := by positivity
  rw [e]
  field_simp
  rw [pow_succ] at hcast
  linarith

theorem weight_list : ∀ X : List ℕ, (∀ x ∈ X, 0 < x) →
    (X.map (fun x : ℕ => 1 + 1 / (x : ℚ))).prod = (succProd X : ℚ) / (X.prod : ℚ)
  | [], _ => by simp [succProd]
  | x :: t, h => by
    have hx : (0 : ℚ) < x := by exact_mod_cast h x List.mem_cons_self
    have ht : (0 : ℚ) < (t.prod : ℚ) := by
      exact_mod_cast List.prod_pos (fun a ha => h a (List.mem_cons_of_mem _ ha))
    have ih := weight_list t (fun a ha => h a (List.mem_cons_of_mem _ ha))
    unfold succProd at ih ⊢
    rw [List.map_cons, List.prod_cons, ih, List.map_cons, List.prod_cons, List.prod_cons]
    push_cast
    field_simp

theorem final_ineq {S Pi N E : ℕ} (hN : 5 ≤ N) (hPi : 0 < Pi)
    (h : (2 ^ 64 + 1) * 2188 * S * (N + 1) ^ (E + 1) < 2 * 2 ^ 64 * 2187 * Pi * (N - 1) ^ E * (N - 3)) :
    (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) * (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ E *
      (((N : ℚ) + 1) / ((N : ℚ) - 3)) < 2 := by
  obtain ⟨k, rfl⟩ : ∃ k, N = k + 3 := ⟨N - 3, by omega⟩
  have e1 : k + 3 - 1 = k + 2 := by omega
  have e3 : k + 3 - 3 = k := by omega
  rw [e1, e3] at h
  have hq := (Nat.cast_lt (α := ℚ)).mpr h
  push_cast at hq
  have hk : (0 : ℚ) < k := by exact_mod_cast (by omega : 0 < k)
  have hPiq : (0 : ℚ) < Pi := by exact_mod_cast hPi
  have hk2 : (0 : ℚ) < (k : ℚ) + 2 := by linarith
  have e : (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((S : ℚ) / Pi) *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 1)) ^ E *
      ((((k + 3 : ℕ) : ℚ) + 1) / (((k + 3 : ℕ) : ℚ) - 3)) =
      (((2 : ℚ) ^ 64 + 1) * 2188 * S * ((k : ℚ) + 3 + 1) ^ (E + 1)) /
        (2 ^ 64 * 2187 * Pi * ((k : ℚ) + 2) ^ E * k) := by
    push_cast
    have e4 : (k : ℚ) + 3 - 1 = k + 2 := by ring
    have e5 : (k : ℚ) + 3 - 3 = k := by ring
    rw [e4, e5, div_pow]
    field_simp
    ring
  rw [e, div_lt_iff₀ (by positivity)]
  linarith

theorem low_kill {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (b : Base P X N PN fu F OQ S Pi) (hcl : ∀ p ∈ P, p < N → p ∈ X)
    (hchk : lowOkA OQ S Pi N = true) : False := by
  have hXP := b.xP
  have hXn := b.nd
  rw [lowOkA_eq, b.hS, b.hPi, Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at hchk
  obtain ⟨hN5, hnum⟩ := hchk
  classical
  obtain ⟨g, hg⟩ := exists_child ({3} : Finset ℕ)
  have hnz : ∀ {c : ℕ}, c ∉ ({3} : Finset ℕ) → c ≠ 3 := fun h h' => h (Finset.mem_singleton.mpr h')
  have hQP : ∀ q ∈ P.filter (fun p => p ∉ X), q ∈ P := fun q hq => (Finset.mem_filter.mp hq).1
  have hQX : ∀ q ∈ P.filter (fun p => p ∉ X), q ∉ X := fun q hq => (Finset.mem_filter.mp hq).2
  have hQN : ∀ q ∈ P.filter (fun p => p ∉ X), N ≤ q := fun q hq => by
    by_contra hlt
    exact hQX q hq (hcl q (hQP q hq) (by omega))
  have hgp : ∀ p ∈ P, g p ≠ 1 → (g p).Prime ∧ g p ≠ 2 ∧ g p ≠ 3 ∧ g p ∈ P ∧ 2 * g p ≤ p + 1 :=
    fun p hp h1 => by
      obtain ⟨hc, hc2, hcN⟩ := (hg p).2.2.1 h1
      exact ⟨hc, hc2, hnz hcN, C.s1 _ hc hc2 (hnz hcN) p hp (hg p).1,
        two_mul_le hc hc2 (C.hP p hp).1 (C.hP p hp).2 (hg p).1⟩
  have hg1 : ∀ q ∈ P.filter (fun p => p ∉ X), g q ∈ P.filter (fun p => p ∉ X) → g q ≠ 1 :=
    fun q _ hgq h1 => by
      have := (C.hP _ (hQP _ hgq)).1
      rw [h1] at this
      exact Nat.not_prime_one this
  have hpath := path_bound g (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1)) (P.filter (fun p => p ∉ X)).card
    (P.filter (fun p => p ∉ X)) rfl
    (fun q hq => (C.hP q (hQP q hq)).1.pos)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      have := hc.two_le
      omega)
    (fun q hq q' hq' hgq he => by
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact C.s3 _ hc hc2 hcz q (hQP q hq) q' (hQP q' hq') (hg q).1 (he ▸ (hg q').1))
    (fun q hq => one_add_le_B (C.hP q (hQP q hq)).1.two_le)
    (fun q hq hgq => by
      obtain ⟨hc, -, -, -, h2⟩ := hgp q (hQP q hq) (hg1 q hq hgq)
      exact B_step hc.two_le h2)
  generalize hRdef : (P.filter (fun p => p ∉ X)).filter (fun q => g q ∉ P.filter (fun p => p ∉ X)) = R at hpath
  have hRQ : ∀ q ∈ R, q ∈ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).1
  have hRg : ∀ q ∈ R, g q ∉ P.filter (fun p => p ∉ X) := fun q hq => by
    rw [← hRdef] at hq
    exact (Finset.mem_filter.mp hq).2
  have hRP : ∀ q ∈ R, q ∈ P := fun q hq => hQP q (hRQ q hq)
  have hA : ∀ q ∈ R, g q ≠ 1 → g q ∈ OQ.map Prod.fst := fun q hq h1 => by
    have hqP := hRP q hq
    obtain ⟨hc, hc2, hcz, hcP, -⟩ := hgp q hqP h1
    have hcX : g q ∈ X := by
      by_contra hcX
      exact hRg q hq (Finset.mem_filter.mpr ⟨hcP, hcX⟩)
    have hop : g q ∈ opens X := mem_opens_iff.mpr ⟨hcX, isClosed_false.mpr ⟨fun e => C.hc547 q hqP (e ▸ (hg q).1), fun e => C.hc17 q hqP (e ▸ (hg q).1)⟩,
      fun x hx hcx => hQX q (hRQ q hq) ((C.s3 _ hc hc2 hcz q hqP x (hXP x hx) (hg q).1 hcx) ▸ hx)⟩
    obtain ⟨e, he, hec⟩ := b.op _ hop
    exact List.mem_map.mpr ⟨e, he, hec⟩
  have hN2 : (2 : ℚ) ≤ N := by exact_mod_cast (by omega : 2 ≤ N)
  have hβN : ∀ q ∈ R, ((q : ℚ) + 1) / ((q : ℚ) - 1) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := fun q hq =>
    B_anti (by omega) (hQN q (hRQ q hq))
  have hβ0 : ∀ q ∈ R, (0 : ℚ) ≤ ((q : ℚ) + 1) / ((q : ℚ) - 1) := fun q hq =>
    B_nonneg (C.hP q (hRP q hq)).1.pos
  have hBN1 : (1 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := by
    rw [le_div_iff₀ (by linarith)]
    linarith
  have hcardA : (R.filter (fun q => g q ≠ 1)).card ≤ OQ.length := by
    have hlen : (OQ.map Prod.fst).toFinset.card ≤ OQ.length :=
      (List.toFinset_card_le _).trans (le_of_eq (List.length_map _))
    refine (Finset.card_le_card_of_injOn g (t := (OQ.map Prod.fst).toFinset) ?_ ?_).trans hlen
    · intro q hq
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      exact Finset.mem_coe.mpr (List.mem_toFinset.mpr (hA q hqR h1))
    · intro q hq q' hq' he
      obtain ⟨hqR, h1⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq)
      obtain ⟨hqR', -⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hq')
      obtain ⟨hc, hc2, hcz, -, -⟩ := hgp q (hRP q hqR) h1
      exact C.s3 _ hc hc2 hcz q (hRP q hqR) q' (hRP q' hqR') (hg q).1 (he ▸ (hg q').1)
  have hledB : ¬ 3 ^ 8 ∣
      3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card * succProd X :=
    fun hd => by
      have hsub : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), q ∈ R := fun q hq =>
        (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
      have h1 := prod_mul_dvd hXP hXn (T := (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1))
        (fun q hq => hRP q (hsub q hq)) (fun q hq => hQX q (hRQ q (hsub q hq)))
      have h2 : 3 ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ∣
          ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1), (q + 1) := by
        rw [← Finset.prod_const]
        exact Finset.prod_dvd_prod_of_dvd _ _ fun q hq => (Finset.mem_filter.mp hq).2
      exact C.led (hd.trans ((Nat.mul_dvd_mul_right h2 _).trans h1))
  have hcardB : ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      ledgerLeftA (succProd X) := ledger_spec hledB
  have hpow : ∀ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1), ∃ k, q + 1 = 2 ^ k :=
    fun q hq => by
      obtain ⟨hq1, hzq⟩ := Finset.mem_filter.mp hq
      obtain ⟨-, hg1'⟩ := Finset.mem_filter.mp hq1
      refine two_pow_of_no_odd_prime fun c hc hc2 hcd => ?_
      have := (hg q).2.1 (not_not.mp hg1') c hc hc2 hcd
      rw [Finset.mem_singleton] at this
      exact hzq (this ▸ hcd)
  have hprodC : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => ¬ 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    refine tail_bound _ _ N rfl (by omega)
      (fun q hq => hQN q (hRQ q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1))
      (fun q hq q' hq' hlt => ?_)
    obtain ⟨k, hk⟩ := hpow q hq
    obtain ⟨k', hk'⟩ := hpow q' hq'
    have hkk : k < k' := by
      by_contra hge
      have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (not_lt.mp hge)
      omega
    have := Nat.pow_le_pow_right (by norm_num : 0 < 2) (Nat.succ_le_of_lt hkk)
    rw [pow_succ] at this
    omega
  have hprodA : ∏ q ∈ R.filter (fun q => g q ≠ 1), (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp hq).1)
      (fun q hq => hβN q (Finset.mem_filter.mp hq).1)
  have hprodB : ∏ q ∈ (R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1),
      (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card := by
    rw [← Finset.prod_const]
    exact Finset.prod_le_prod (fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
      (fun q hq => hβN q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1)
  have hsplit1 := Finset.prod_filter_mul_prod_filter_not R (fun q => g q ≠ 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hsplit2 := Finset.prod_filter_mul_prod_filter_not (R.filter (fun q => ¬ g q ≠ 1)) (fun q => 3 ∣ q + 1)
    (fun q => ((q : ℚ) + 1) / ((q : ℚ) - 1))
  have hpowle : (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (R.filter (fun q => g q ≠ 1)).card *
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ ((R.filter (fun q => ¬ g q ≠ 1)).filter (fun q => 3 ∣ q + 1)).card ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) := by
    rw [← pow_add]
    exact pow_le_pow_right₀ hBN1 (Nat.add_le_add hcardA hcardB)
  have hT0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 3) := by
    have : (5 : ℚ) ≤ N := by exact_mod_cast hN5
    exact div_nonneg (by linarith) (by linarith)
  have hB0 : (0 : ℚ) ≤ ((N : ℚ) + 1) / ((N : ℚ) - 1) := le_trans zero_le_one hBN1
  have hRbound : ∏ q ∈ R, (((q : ℚ) + 1) / ((q : ℚ) - 1)) ≤
      (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    rw [← hsplit1, ← hsplit2, ← mul_assoc]
    refine mul_le_mul (le_trans (mul_le_mul hprodA hprodB ?_ (pow_nonneg hB0 _)) hpowle) hprodC ?_
      (pow_nonneg hB0 _)
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
    · exact Finset.prod_nonneg fun q hq => hβ0 q (Finset.mem_filter.mp (Finset.mem_filter.mp hq).1).1
  have hXpos : ∀ x ∈ X, 0 < x := fun x hx => (C.hP x (hXP x hx)).1.pos
  have hfil : P.filter (fun p => p ∈ X) = X.toFinset := by
    ext x
    rw [Finset.mem_filter, List.mem_toFinset]
    exact ⟨fun h => h.2, fun h => ⟨hXP x h, h⟩⟩
  have hsplitP := Finset.prod_filter_mul_prod_filter_not P (fun p => p ∈ X) (fun p => 1 + 1 / (p : ℚ))
  rw [hfil, List.prod_toFinset _ hXn, weight_list X hXpos] at hsplitP
  have hbal := balance_q C
  rw [← hsplitP] at hbal
  have hPipos : 0 < X.prod := List.prod_pos hXpos
  have hfin := final_ineq hN5 hPipos hnum
  have hm64 : (1 : ℚ) / 2 ^ m ≤ 1 / 2 ^ 64 :=
    one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) C.hm)
  have hSq : (0 : ℚ) ≤ (succProd X : ℚ) / (X.prod : ℚ) := div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hQle := hpath.trans hRbound
  have hQ0 : (0 : ℚ) ≤ ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) :=
    Finset.prod_nonneg fun p _ => by positivity
  have hchain : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
      ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ))) ≤
      (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ)) *
        (((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
          (((N : ℚ) + 1) / ((N : ℚ) - 3)) := by
    have h1 : (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) :=
      mul_le_mul_of_nonneg_right (by linarith) (by norm_num)
    have h2 : (succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)) ≤
        (succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3))) := mul_le_mul_of_nonneg_left hQle hSq
    calc (1 + 1 / (2 : ℚ) ^ m) * (2188 / 2187) *
        ((succProd X : ℚ) / (X.prod : ℚ) * ∏ p ∈ P.filter (fun p => p ∉ X), (1 + 1 / (p : ℚ)))
        ≤ (1 + 1 / (2 : ℚ) ^ 64) * (2188 / 2187) * ((succProd X : ℚ) / (X.prod : ℚ) *
          ((((N : ℚ) + 1) / ((N : ℚ) - 1)) ^ (OQ.length + ledgerLeftA (succProd X)) *
            (((N : ℚ) + 1) / ((N : ℚ) - 3)))) :=
          mul_le_mul h1 h2 (mul_nonneg hSq hQ0) (by positivity)
      _ = _ := by ring
  linarith

-- Section 7. The search is sound.

theorem win_cl {P : Finset ℕ} {X : List ℕ} {N PN fu : ℕ} {F : List ℕ} {OQ : List (ℕ × ℕ)} {S Pi : ℕ}
    {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l) : ∀ p ∈ P, p < N → p ∈ X := fun p hp hpN => by
  rcases w.cov p hp (by omega) with h | h
  · exact h
  · have := (w.lb p h).1
    omega

/-- The start of a window: the candidates are those of `genZ`. -/
theorem win_of_inv {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} (hN : 1 ≤ N) (i : Inv P X N PN fu F OQ S Pi) :
    Win P X N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) := by
  have hbnd : ∀ v ∈ genZ N OQ S 8 1 (2 * PN) [], N ≤ v ∧ v + 1 < 2 * N := fun v hv => by
    rcases genZ_bounds N OQ S _ _ _ _ v hv with h | h
    · exact absurd h List.not_mem_nil
    · exact h
  refine ⟨i.base, fun p hp hp2 => ?_, fun x hx => ?_, fun v hv hvX => i.fge v hvX (hbnd v hv).1, hbnd⟩
  · by_cases hpN : p < N
    · exact Or.inl (i.cl p hp hpN)
    · by_cases hpX : p ∈ X
      · exact Or.inl hpX
      · exact Or.inr (cand_mem C i.base i.cl hp hpN hp2 hpX)
  · by_cases hxN : N ≤ x
    · exact Or.inl (i.fge x hx hxN)
    · right
      omega

/-- The open members of a list with their powers of two, for the root of the search. -/
def mkOQ (X : List ℕ) : List (ℕ × ℕ) := (opens X).map (fun c => (c, 2 ^ Nat.log2 c))

/-- The root: the state made from a list of simple primes that contains all those below `N`. -/
theorem inv_root {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N fu : ℕ} (hXP : ∀ x ∈ X, x ∈ P)
    (hn : X.Nodup) (hcl : ∀ p ∈ P, p < N → p ∈ X) (hN : 1 ≤ N) (hfu : 2 * N ≤ 256 ^ fu) :
    Inv P X N (2 ^ Nat.log2 N) fu (keepGe N X) (mkOQ X) (succProd X) X.prod := by
  have hN0 : N ≠ 0 := by omega
  refine ⟨⟨hXP, hn, rfl, rfl, fun e he => ?_, fun c hc => ⟨(c, 2 ^ Nat.log2 c), ?_, rfl⟩,
    fun x hx => ((mem_keepGe N X x).mp hx).1, ⟨_, rfl⟩, Nat.log2_self_le hN0, ?_, hfu⟩, hcl,
    fun x hx hxN => (mem_keepGe N X x).mpr ⟨hx, hxN⟩⟩
  · obtain ⟨c, hc, rfl⟩ := List.mem_map.mp he
    have hcX := (mem_opens_iff.mp hc).1
    have hc0 : c ≠ 0 := (C.hP c (hXP c hcX)).1.ne_zero
    refine ⟨hcX, Nat.log2 c, rfl, Nat.log2_self_le hc0, ?_⟩
    have h1 : c < 2 ^ (Nat.log2 c + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega
  · exact List.mem_map.mpr ⟨c, hc, rfl⟩
  · have h1 : N < 2 ^ (Nat.log2 N + 1) := Nat.lt_log2_self
    rw [pow_succ] at h1
    omega


/-- The numbers known not to be simple primes of `n`. -/
def isBad19 (v : ℕ) : Bool := Nat.beq v 3
def isBad47 (v : ℕ) : Bool := or (Nat.beq v 3) (Nat.beq v 19)
def isBadNo (v : ℕ) : Bool := or (Nat.beq v 3) (or (Nat.beq v 19) (Nat.beq v 47))

/-- A candidate that needs no attention: certainly not prime, known not to be a simple prime, or one of the listed
members. -/
def dead (isBad : ℕ → Bool) (fu : ℕ) (F : List ℕ) (v : ℕ) : Bool := or (comp fu v) (or (isBad v) (memB v F))

/-- The first member of the list that is not dead, with the members after it. -/
noncomputable def firstLive (isBad : ℕ → Bool) (fu : ℕ) (F : List ℕ) : List ℕ → Option (ℕ × List ℕ) :=
  List.rec (motive := fun _ => Option (ℕ × List ℕ)) none
    (fun v r prev => cond (dead isBad fu F v) prev (some (v, r)))

/-- The search with fuel. A step is a contradiction of one of the two kinds; or a split on the first live candidate
`y` of the window (with `y` as a member, or without it); or, when no candidate is left, the next window, which is
either a listed state or searched in turn. -/
noncomputable def search (isBad : ℕ → Bool) (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ))) :
    ℕ → ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool :=
  Nat.rec (motive := fun _ => ℕ → ℕ → ℕ → List ℕ → List (ℕ × ℕ) → ℕ → ℕ → List ℕ → Bool)
    (fun _ _ _ _ _ _ _ _ => false) (fun _ prev N PN fu F OQ S Pi l =>
    or (upOkA Pi S) (or (lowOkA OQ S Pi N)
      (match firstLive isBad fu F l with
      | none =>
        let N' := advN N
        let PN' := advP PN N'
        let fu' := advFu fu N'
        let F' := keepGe N' F
        or (isHole holes Pi N' S PN' fu' F' OQ)
          (prev N' PN' fu' F' OQ S Pi (genZ N' OQ S 8 1 (Nat.mul 2 PN') []))
      | some (y, r) =>
        let S' := Nat.mul (Nat.succ y) S
        and (prev N PN fu F (consO y PN (keepO (Nat.succ y) OQ)) S' (Nat.mul y Pi)
            (keepR y (Nat.gcd (Nat.succ y) Pi) S' r))
          (prev N PN fu F OQ S Pi r))))

theorem dead_eq (isBad : ℕ → Bool) (fu : ℕ) (F : List ℕ) (v : ℕ) :
    dead isBad fu F v = (comp fu v || (isBad v || memB v F)) := rfl

theorem firstLive_cons (isBad : ℕ → Bool) (fu : ℕ) (F : List ℕ) (v : ℕ) (r : List ℕ) :
    firstLive isBad fu F (v :: r) = cond (dead isBad fu F v) (firstLive isBad fu F r) (some (v, r)) := rfl

theorem firstLive_none (isBad : ℕ → Bool) (fu : ℕ) (F : List ℕ) :
    ∀ l : List ℕ, firstLive isBad fu F l = none → ∀ v ∈ l, dead isBad fu F v = true
  | [], _, v, hv => absurd hv List.not_mem_nil
  | u :: r, h, v, hv => by
    rw [firstLive_cons] at h
    cases hd : dead isBad fu F u
    · rw [hd, cond_false] at h
      exact absurd h (by simp)
    · rw [hd, cond_true] at h
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact firstLive_none isBad fu F r h v hv

theorem firstLive_some (isBad : ℕ → Bool) (fu : ℕ) (F : List ℕ) : ∀ (l : List ℕ) (y : ℕ) (r : List ℕ),
    firstLive isBad fu F l = some (y, r) →
    ∃ pre : List ℕ, l = pre ++ y :: r ∧ (∀ v ∈ pre, dead isBad fu F v = true) ∧ dead isBad fu F y = false
  | [], y, r, h => by
    have h0 : firstLive isBad fu F [] = none := rfl
    rw [h0] at h
    exact absurd h (by simp)
  | u :: t, y, r, h => by
    rw [firstLive_cons] at h
    cases hd : dead isBad fu F u
    · rw [hd, cond_false, Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      exact ⟨[], rfl, fun v hv => absurd hv List.not_mem_nil, hd⟩
    · rw [hd, cond_true] at h
      obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some isBad fu F t y r h
      refine ⟨u :: pre, by rw [hl]; rfl, fun v hv => ?_, hy⟩
      rcases List.mem_cons.mp hv with rfl | hv
      · exact hd
      · exact hpre v hv

/-- A simple prime of the window that the scan skips is one of the listed members. -/
theorem live_of_mem {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {N fu : ℕ} {F : List ℕ} (hfu : 2 * N ≤ 256 ^ fu)
    {p : ℕ} (hp : p ∈ P) (hpb : p + 1 < 2 * N) (hd : dead excluded fu F p = true) : p ∈ F := by
  rw [dead_eq, Bool.or_eq_true, Bool.or_eq_true] at hd
  rcases hd with hd | hd | hd
  · rw [not_comp (C.hP p hp).1 (by omega)] at hd
    exact absurd hd (by simp)
  · rw [C.excludes p hp] at hd
    exact absurd hd (by simp)
  · exact (memB_iff p F).mp hd

/-- When no candidate of the window is left, the next window starts. -/
theorem adv_inv {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {l : List ℕ} (hN : 1 ≤ N) (w : Win P X N PN fu F OQ S Pi l)
    (hall : ∀ v ∈ l, dead excluded fu F v = true) :
    Inv P X (advN N) (advP PN (advN N)) (advFu fu (advN N)) (keepGe (advN N) F) OQ S Pi := by
  have b := w.base
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hf := b.hfu
  rw [advN_eq]
  refine ⟨⟨b.xP, b.nd, b.hS, b.hPi, b.oq, b.op, fun x hx => b.fX x ((mem_keepGe _ F x).mp hx).1, ?_, ?_, ?_, ?_⟩,
    fun p hp hpN => ?_, fun x hx hxN => ?_⟩
  · rw [advP_eq]
    cases Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ⟨kp, hkp⟩
    · rw [cond_true]
      exact ⟨kp + 1, by rw [hkp, pow_succ]; ring⟩
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rw [advP_eq]
    cases hb : Nat.ble (2 * PN) (2 * N - 1)
    · rw [cond_false]
      exact ble_false.mp hb
    · rw [cond_true]
      omega
  · rw [advFu_eq]
    cases hb : Nat.ble (2 * (2 * N - 1)) (256 ^ fu)
    · rw [cond_false, pow_succ]
      omega
    · rw [cond_true]
      exact Nat.le_of_ble_eq_true hb
  · rcases w.cov p hp (by omega) with h | h
    · exact h
    · exact b.fX p (live_of_mem C hf hp (by omega) (hall p h))
  · rcases w.xb x hx with h | h
    · exact (mem_keepGe _ F x).mpr ⟨h, hxN⟩
    · omega

/-- The candidate `y` is a simple prime: it joins the members. -/
theorem incl_win {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead excluded fu F v = true) (hy : dead excluded fu F y = false) (hyP : y ∈ P) :
    Win P (y :: X) N PN fu F (consO y PN (keepO (y + 1) OQ)) ((y + 1) * S) (y * Pi)
      (keepR y (Nat.gcd (y + 1) Pi) ((y + 1) * S) r) := by
  have b := w.base
  have hyl : y ∈ pre ++ y :: r := List.mem_append.mpr (Or.inr List.mem_cons_self)
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  obtain ⟨hyN, hy2⟩ := w.lb y hyl
  have hyX : y ∉ X := fun hm => by
    have hF := w.lX y hyl hm
    rw [dead_eq, (memB_iff y F).mpr hF, Bool.or_true, Bool.or_true] at hy
    exact absurd hy (by simp)
  have hyp := (C.hP y hyP).1
  obtain ⟨kp, hkp⟩ := b.pn
  have hp1 := b.pn1
  have hp2 := b.pn2
  have hXP' : ∀ x ∈ y :: X, x ∈ P := fun x hx => by
    rcases List.mem_cons.mp hx with rfl | hx
    · exact hyP
    · exact b.xP x hx
  have hnd' : (y :: X).Nodup := List.nodup_cons.mpr ⟨hyX, b.nd⟩
  have hS' : (y + 1) * S = succProd (y :: X) := by rw [succProd_cons, b.hS]
  refine ⟨⟨hXP', hnd', hS', by rw [List.prod_cons, b.hPi], fun e he => ?_, fun c hc => ?_,
    fun x hx => List.mem_cons_of_mem _ (b.fX x hx), b.pn, b.pn1, b.pn2, b.hfu⟩, fun p hp hpb => ?_,
    fun x hx => ?_, fun v hv hvX => ?_, fun v hv => w.lb v (hrl v ((mem_keepR _ _ _ r v).mp hv).1)⟩
  · rw [consO_eq] at he
    cases hcl : isClosed y
    · rw [hcl, cond_false] at he
      rcases List.mem_cons.mp he with rfl | he
      · refine ⟨List.mem_cons_self, ?_⟩
        cases hb : Nat.ble (2 * PN) y
        · rw [cond_false]
          exact ⟨kp, hkp, by omega, by have := ble_false.mp hb; omega⟩
        · rw [cond_true]
          have := Nat.le_of_ble_eq_true hb
          exact ⟨kp + 1, by rw [hkp, pow_succ]; ring, this, by omega⟩
      · have h1 := ((mem_keepO _ OQ e).mp he).1
        exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
    · rw [hcl, cond_true] at he
      have h1 := ((mem_keepO _ OQ e).mp he).1
      exact ⟨List.mem_cons_of_mem _ (b.oq e h1).1, (b.oq e h1).2⟩
  · obtain ⟨hcm, hcc, hcd⟩ := mem_opens_iff.mp hc
    rw [consO_eq]
    rcases List.mem_cons.mp hcm with rfl | hcX
    · rw [hcc, cond_false]
      exact ⟨_, List.mem_cons_self, rfl⟩
    · have hop : c ∈ opens X :=
        mem_opens_iff.mpr ⟨hcX, hcc, fun x hx => hcd x (List.mem_cons_of_mem _ hx)⟩
      obtain ⟨e, he, hec⟩ := b.op c hop
      have hk : e ∈ keepO (y + 1) OQ :=
        (mem_keepO _ OQ e).mpr ⟨he, by rw [hec]; exact hcd y List.mem_cons_self⟩
      cases isClosed y
      · rw [cond_false]
        exact ⟨e, List.mem_cons_of_mem _ hk, hec⟩
      · rw [cond_true]
        exact ⟨e, hk, hec⟩
  · rcases w.cov p hp hpb with h | h
    · exact Or.inl (List.mem_cons_of_mem _ h)
    · rcases List.mem_append.mp h with h | h
      · exact Or.inl (List.mem_cons_of_mem _ (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h))))
      · rcases List.mem_cons.mp h with rfl | h
        · exact Or.inl List.mem_cons_self
        · by_cases hpy : p = y
          · exact Or.inl (hpy ▸ List.mem_cons_self)
          · by_cases hpX : p ∈ X
            · exact Or.inl (List.mem_cons_of_mem _ hpX)
            · right
              refine (mem_keepR _ _ _ r p).mpr ⟨h, hpy, ?_, fun hd => ?_⟩
              · by_contra hg
                obtain ⟨c, hc, hcg⟩ := Nat.exists_prime_and_dvd hg
                have hcp : c ∣ p + 1 := hcg.trans (Nat.gcd_dvd_left _ _)
                have hcy : c ∣ y + 1 := (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_left _ _)
                have hcPi : c ∣ X.prod := by
                  rw [← b.hPi]
                  exact (hcg.trans (Nat.gcd_dvd_right _ _)).trans (Nat.gcd_dvd_right _ _)
                obtain ⟨x, hx, hcx⟩ := (Prime.dvd_prod_iff (Nat.Prime.prime hc)).mp hcPi
                have hxP := b.xP x hx
                have hcx' : c = x := (Nat.prime_dvd_prime_iff_eq hc (C.hP x hxP).1).mp hcx
                have hcP : c ∈ P := hcx' ▸ hxP
                exact hpy (C.s3 c hc (C.hP c hcP).2 (fun hz => C.hz (hz ▸ hcP)) p hp y hyP hcp hcy)
              · have h4 := prod_mul_dvd hXP' hnd' (T := {p}) (Finset.singleton_subset_iff.mpr hp)
                  (fun q hq => by
                    rw [Finset.mem_singleton.mp hq]
                    exact fun hm => (List.mem_cons.mp hm).elim hpy hpX)
                rw [Finset.prod_singleton, ← hS'] at h4
                exact C.led (hd.trans h4)
  · rcases List.mem_cons.mp hx with rfl | hx
    · exact Or.inr hy2
    · exact w.xb x hx
  · obtain ⟨hvr, hvy, -, -⟩ := (mem_keepR _ _ _ r v).mp hv
    rcases List.mem_cons.mp hvX with h | h
    · exact absurd h hvy
    · exact w.lX v (hrl v hvr) h

/-- The candidate `y` is not a simple prime: it is dropped. -/
theorem excl_win {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) {X : List ℕ} {N PN fu : ℕ} {F : List ℕ}
    {OQ : List (ℕ × ℕ)} {S Pi : ℕ} {pre r : List ℕ} {y : ℕ} (w : Win P X N PN fu F OQ S Pi (pre ++ y :: r))
    (hpre : ∀ v ∈ pre, dead excluded fu F v = true) (hyP : y ∉ P) : Win P X N PN fu F OQ S Pi r := by
  have b := w.base
  have hrl : ∀ v ∈ r, v ∈ pre ++ y :: r := fun v hv => List.mem_append.mpr (Or.inr (List.mem_cons_of_mem _ hv))
  refine ⟨b, fun p hp hpb => ?_, w.xb, fun v hv hvX => w.lX v (hrl v hv) hvX, fun v hv => w.lb v (hrl v hv)⟩
  rcases w.cov p hp hpb with h | h
  · exact Or.inl h
  · rcases List.mem_append.mp h with h | h
    · exact Or.inl (b.fX p (live_of_mem C b.hfu hp hpb (hpre p h)))
    · rcases List.mem_cons.mp h with rfl | h
      · exact absurd hp hyP
      · exact Or.inr h

theorem sound {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m) (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False) :
    ∀ (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (l X : List ℕ), 1 ≤ N →
      Win P X N PN fu F OQ S Pi l → search excluded holes f N PN fu F OQ S Pi l = true → False
  | 0, _, _, _, _, _, _, _, _, _, _, _, h => by simp [search] at h
  | f + 1, N, PN, fu, F, OQ, S, Pi, l, X, hN, w, h => by
    unfold search at h
    rw [Bool.or_eq_true, Bool.or_eq_true] at h
    rcases h with h | h | h
    · exact up_kill C w.base h
    · exact low_kill C w.base (win_cl hN w) h
    · split at h
      · rename_i hnone
        have hi := adv_inv C hN w (firstLive_none excluded fu F l hnone)
        have hN' : 1 ≤ advN N := by
          rw [advN_eq]
          omega
        rw [Bool.or_eq_true] at h
        rcases h with h | h
        · exact hh _ _ _ _ _ _ _ (isHole_mem _ _ _ _ _ _ _ _ h) X hi
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN' (win_of_inv C hN' hi) h
      · rename_i y r hsome
        obtain ⟨pre, hl, hpre, hy⟩ := firstLive_some excluded fu F l y r hsome
        subst hl
        rw [Bool.and_eq_true] at h
        by_cases hyP : y ∈ P
        · exact sound C holes hh f _ _ _ _ _ _ _ _ (y :: X) hN (incl_win C w hpre hy hyP) h.1
        · exact sound C holes hh f _ _ _ _ _ _ _ _ X hN (excl_win C w hpre hyP) h.2

/-- One evaluation of the search, started at the beginning of a window. -/
theorem chunk_sound {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m)
    (holes : List (ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)))
    (hh : ∀ Pi N S PN fu F OQ, (Pi, N, S, PN, fu, F, OQ) ∈ holes → ∀ X, Inv P X N PN fu F OQ S Pi → False)
    (f N PN fu : ℕ) (F : List ℕ) (OQ : List (ℕ × ℕ)) (S Pi : ℕ) (hN : 1 ≤ N)
    (h : search excluded holes f N PN fu F OQ S Pi (genZ N OQ S 8 1 (2 * PN) []) = true) :
    ∀ X, Inv P X N PN fu F OQ S Pi → False :=
  fun X i => sound C holes hh f N PN fu F OQ S Pi _ X hN (win_of_inv C hN i) h

abbrev St := ℕ × ℕ × ℕ × ℕ × ℕ × List ℕ × List (ℕ × ℕ)

def pow2Le (y : ℕ) : ℕ → ℕ → ℕ
  | 0, p => p
  | Nat.succ k, p => cond (Nat.ble (Nat.mul 2 p) y) (pow2Le y k (Nat.mul 2 p)) p

def applyPs (S Pi : ℕ) (OQ : List (ℕ × ℕ)) : List ℕ → ℕ × ℕ × List (ℕ × ℕ)
  | [] => (S, Pi, OQ)
  | y :: r =>
    let oq' := keepO (Nat.succ y) OQ
    applyPs (Nat.mul (Nat.succ y) S) (Nat.mul y Pi)
      (cond (isClosed y) oq' ((y, pow2Le y 26 1) :: oq')) r

def mkSt (x0 : List ℕ) (S Pi : ℕ) (OQ : List (ℕ × ℕ)) (k : ℕ) (ps : List ℕ) : St :=
  let t := applyPs S Pi OQ ps
  let PN := Nat.pow 2 k
  let N := Nat.succ PN
  (t.2.1, N, t.1, PN, Nat.div (Nat.add k 9) 8, keepGe N x0, t.2.2)

inductive CTree where
  | l (k : ℕ) (ps : List ℕ)
  | n (k : ℕ) (ps : List ℕ) (kids : List CTree)

def cstate (x0 : List ℕ) (S Pi : ℕ) (OQ : List (ℕ × ℕ)) : CTree → St
  | .l k ps => mkSt x0 S Pi OQ k ps
  | .n k ps _ => mkSt x0 S Pi OQ k ps

def flattenAux : ℕ → List ℕ → ℕ → ℕ → List (ℕ × ℕ) → CTree → List (Option (St × List St))
  | 0, _, _, _, _, _ => [none]
  | _ + 1, x0, S, Pi, OQ, .l k ps => [some (mkSt x0 S Pi OQ k ps, [])]
  | f + 1, x0, S, Pi, OQ, .n k ps kids =>
    let st := mkSt x0 S Pi OQ k ps
    some (st, kids.map (cstate x0 st.2.2.1 st.1 st.2.2.2.2.2.2)) ::
      kids.flatMap (flattenAux f x0 st.2.2.1 st.1 st.2.2.2.2.2.2)

noncomputable def checkEntry (isBad : ℕ → Bool) : Option (St × List St) → Bool
  | none => false
  | some e =>
    let (Pi, N, S, PN, fu, F, OQ) := e.1
    and (Nat.ble 1 N) (search isBad e.2 1000 N PN fu F OQ S Pi (genZ N OQ S 8 1 (Nat.mul 2 PN) []))

theorem tree_sound {m : ℕ} {P : Finset ℕ} (C : Ctx excluded P m)
    (x0 : List ℕ) : ∀ (f : ℕ) (t : CTree) (S Pi : ℕ) (OQ : List (ℕ × ℕ)),
    (∀ e ∈ flattenAux f x0 S Pi OQ t, checkEntry excluded e = true) →
    let (Pi', N', S', PN', fu', F', OQ') := cstate x0 S Pi OQ t
    ∀ X, Inv P X N' PN' fu' F' OQ' S' Pi' → False
  | 0, _, _, _, _, hall => absurd (hall none List.mem_cons_self) (by simp [checkEntry])
  | _ + 1, .l k ps, S, Pi, OQ, hall => by
    dsimp only [cstate, flattenAux] at hall ⊢
    have hroot := hall _ List.mem_cons_self
    dsimp only [checkEntry] at hroot
    rw [Bool.and_eq_true] at hroot
    exact chunk_sound C [] (fun _ _ _ _ _ _ _ h => absurd h List.not_mem_nil) 1000 _ _ _ _ _ _ _
      (Nat.le_of_ble_eq_true hroot.1) hroot.2
  | f + 1, .n k ps kids, S, Pi, OQ, hall => by
    dsimp only [cstate, flattenAux] at hall ⊢
    have hroot := hall _ List.mem_cons_self
    dsimp only [checkEntry] at hroot
    rw [Bool.and_eq_true] at hroot
    refine chunk_sound C _ (fun Pi1 N1 S1 PN1 fu1 F1 OQ1 hm => ?_) 1000 _ _ _ _ _ _ _
      (Nat.le_of_ble_eq_true hroot.1) hroot.2
    obtain ⟨c, hc, hce⟩ := List.mem_map.mp hm
    have ih := tree_sound C x0 f c _ _ _ fun e he =>
      hall e (List.mem_cons_of_mem _ (List.mem_flatMap.mpr ⟨c, hc, he⟩))
    rw [hce] at ih
    exact ih

def x19 : List ℕ := [5,17,19,23,137,547]
def x47 : List ℕ := [17,23,47,137,547]
def xNo : List ℕ := [17,23,137,547]

/- Saevarl’s certificate for the case where 19 divides n. -/
def tree19 : CTree :=
  .n 1 [] [.n 3 [7] [.n 9 [11,13,31,47] [.l 12 [751,991],.n 15 [991,607,8191] [.l 19 [63127,131071,524287]],.l 13 [571,3571,3967,4567,8191],.n 10 [607] [.l 11 [1213],.n 13 [1033,8191] [.l 17 [19423,131071]],.l 18 [3967,1663,7933,8191,19423]]],.n 7 [31,11,13,61] [.l 9 [227,487],.l 13 [191,487,8191],.n 10 [191,607] [.n 12 [1951] [.n 15 [8191,15607] [.n 16 [] [.l 18 [67231,131071,262111],.l 18 [67231,131071]]],.n 15 [8191,19423] [.l 16 []]],.l 19 [8191,1663,262111,524287],.l 18 [1663,8191]],.l 12 [151,1811],.n 11 [151,1951] [.n 16 [3623,8191,15607] [.l 18 [131071,262111,231871]],.n 12 [] [.n 13 [6143,4831] [.l 18 [9661,131071]],.n 13 [6143,8191] [.n 16 [24571,16381,15607,49141] [.n 18 [131071] [.l 19 [499423,524287]]]],.n 13 [4831,8191] [.l 15 [9661]]]],.n 14 [8191,151,1663,6143,16381] [.l 21 [24571,131071,786271]],.l 14 [151,1663,6143,8191],.l 16 [151,8191,1663,4831,16381],.l 14 [151,1663,4831,8191],.n 11 [151] [.l 13 [2111,4831,8191],.l 16 [6143,8191,24571,2683,4831,16381,49141],.l 15 [6143,2287,4831,8191,24571]],.n 8 [] [.l 13 [263,487,1051,1663,8191],.n 11 [383,487,571,1531] [.l 16 [4567,8191,9133,15583]],.n 12 [383,1531,487,607,3061] [.l 16 [6121,8191],.n 14 [6121,12241] [.l 18 [19423,131071,155383]],.l 16 [8191,16381,15583,19423]],.l 13 [383,487,607,1531,2287,8191],.n 10 [383,571,607] [.n 12 [1531,1951] [.l 15 [4567,8191,19423]],.l 13 [1531,3061,6121,4567,8191]],.l 13 [383,607,1531,3061,1213,1951,1663,6121,8191]]],.n 10 [11,13,31,43] [.n 17 [1823,5503,8191,131071] [.l 19 [262111,524221,524287],.n 19 [253951,524287] [.l 25 [1048447,1048573,2096893,1866751,4194271,8126431]]],.l 16 [1663,3967],.l 13 [1663,8191],.n 11 [] [.l 18 [2063,3967,8191,131071],.n 12 [3967] [.l 16 [7933,6143,5503,8191,63463],.l 15 [6143,8191,5503,16381,24571]]]],.n 7 [13,11,31,103,127] [.l 12 [227,823,3631,3967],.l 12 [191,991],.n 9 [263] [.n 16 [823,1051,3967,8191] [.l 19 [126943,131071,524287],.l 18 [131071,262111]],.l 13 [607,1213]],.n 9 [383] [.n 16 [991,1531,3061,6121,12241,823,7927,8191,24481] [.l 20 [131071,1048447],.l 18 [262111]],.l 15 [991,1531,3061,6121,823,7927,8191,12241],.n 10 [823,607] [.l 15 [8191,1531,16381],.n 15 [1531,8191,19423] [.n 17 [48991,63487,131071] [.l 24 [262111,524287,155383,524221,1048573]]]],.n 12 [607,991,1213] [.l 24 [8191,7927,98047,131071,1048447],.l 17 [7927,8191,98047],.n 17 [7927,8191,131071] [.l 20 [262111,210943,524287],.n 18 [262111] [.l 23 [524221,308101,524287,4194271]],.l 19 [210943,308101,524287]],.n 13 [8191] [.l 21 [16381,13183,131071]]],.l 13 [991,607,1531,7927,8191],.n 10 [607] [.n 12 [1531,1213,3061] [.n 18 [6121,8191,131071] [.l 25 [524287,1048573,8126401],.l 29 [524287,1048573,6749383],.n 23 [524287,1048573] [.l 25 [12535807,18563071],.l 25 [12535807]],.n 22 [524287,1048447] [.n 23 [] [.l 26 [16777183,12535807],.l 28 [16777183,13663231,67108351],.l 25 [16777183,18563071],.l 24 [12535807]]],.n 20 [524287] [.l 22 [1554733,4194271],.l 21 [1518007],.l 21 []],.n 19 [] [.n 24 [1048447,783487,2096893,4194271] [.l 25 [33554167]]]],.n 17 [6121,8191] [.l 18 [262111,253951],.l 18 [262111],.l 18 [210943],.n 18 [253951] [.l 19 [308101,524287]],.l 18 []],.n 14 [6121,12241] [.n 18 [24481,131071] [.l 22 [524287,4194271]],.l 17 [24481],.l 18 [26161,131071]]],.n 13 [3967,1213,1531,7933,8191] [.l 15 [16381,26161],.n 15 [13183] [.l 18 [63463,48991,131071]]]]]],.n 7 [13,11,31,103] [.n 16 [191,151,823,991,8191] [.l 19 [67231,131071,524287]]],.l 9 [11,13,31,127,131,151],.n 5 [11,13] [.l 9 [47,43,103],.n 10 [47,43,127,751,607] [.l 17 [1663,8191,131071]],.l 13 [37,571,73,127,191,4567,8191]],.n 5 [11,31] [.l 6 [41,61,43,37],.n 6 [47,61,43,37] [.n 9 [127] [.n 14 [601,751,8191] [.n 16 [37591] [.l 22 [131071,524287],.l 19 [131071]]],.l 16 [601,1201,1951,8191],.l 12 [853,751,3181],.n 12 [853,751] [.l 17 [6823,6007,5503,8191,54583,131071]],.l 10 [751]]],.n 7 [37,47,43,73,127] [.n 12 [223,991] [.l 27 [8191,7927,16381,131071,149503],.l 18 [8191,7927,16381,131071],.n 14 [7927,8191] [.l 25 [25111,524287,50221,131071,262111,1048573,770047]],.n 16 [5503,8191] [.n 17 [131071] [.l 18 [262111],.n 19 [149503,524287] [.l 29 [745231,4194271,23847391,1048573,1048447,33554167,47694781],.l 20 [1048447,770047]]]]],.n 12 [223,1783,3967] [.l 17 [6277,7933,8191,12553,63463,131071],.n 16 [7933,8191,5503,16381,63463] [.l 19 [131071,524287]],.l 16 [8191,7933,5503,16381],.n 16 [7933,5503,8191,13723] [.l 18 [131071,228223]],.l 14 [7933,5503,8191]]],.n 6 [61,43,37] [.n 10 [73,127,191,223] [.l 17 [1783,5503,8191,31231],.n 16 [1783,5503,8191] [.l 17 [131071]],.l 13 [1783,8191],.l 13 [1951,6277,8191],.n 13 [1951,5503,8191] [.l 17 [16381,131071],.n 17 [15607,131071] [.l 18 [262111,170371],.l 18 [262111,223087],.l 18 [262111,149503],.l 18 [262111],.n 18 [149503] [.l 19 [499423,388111,524287]]],.l 17 [15607]]],.n 8 [73,127,223] [.n 13 [257,487,8191] [.l 17 [18541,131071]],.n 12 [383,487,1531,1783] [.l 17 [8191,16381,15583],.n 14 [8191,16381] [.l 19 [18541,131071,228223,524287],.l 23 [25111,50221,131071,524287]],.n 14 [8191,15583] [.l 19 [18541,131071,524287],.l 17 [18541],.l 17 [25111,131071],.l 15 []],.l 19 [8191,9343,48991,524287],.l 17 [8191,9343,131071]],.n 12 [383,1531,487,3061] [.n 16 [6121,5503,8191] [.n 17 [131071] [.l 19 [262111,217201,524287],.l 18 [262111],.l 19 [149503,524287]]],.n 13 [6121,8191] [.n 14 [16381,12241] [.n 16 [24481] [.l 23 [131071,524287,149503,1048573,4194271]]],.n 14 [12241,15583] [.n 17 [24481,131071] [.l 23 [524287,262111,1048573],.l 20 [262111,524287],.l 18 []],.l 17 [24481],.n 17 [25111,131071] [.l 25 [391711,783421,1048447,524287,2096893,1994623,6267367]]],.n 17 [12241,9343,131071] [.l 21 [391711,524287],.l 19 [524287]],.l 17 [12241,9343]],.n 19 [5503,8191,15583,9343,131071,524287] [.l 20 [1048447]]]]]]]]

/- Saevarl’s certificate for the case where 19 does not divide n and 47 divides n. -/
def tree47 : CTree :=
  .n 1 [] [.n 5 [7,5,11,13,31] [.n 6 [61,43] [.n 8 [103] [.l 12 [487,823,751],.n 10 [487,751] [.l 13 [1279,2557,5113,6007,8191]]],.n 13 [79,487,8191] [.l 16 [15583]],.n 9 [79] [.n 12 [751,1951] [.n 18 [8191,6007,16381,15607,131071] [.n 24 [524287,499423,1048573,4194271] [.l 25 [33554167]]]],.l 12 [751,1663]]],.n 9 [79,61,103,127,157] [.n 13 [823,8191] [.l 19 [16381,258421,524287],.l 18 [16381],.l 18 [27631,55261,131071,262111],.l 18 [27631,55261,131071],.l 16 [27631],.n 15 [31231] [.l 18 [39877,131071]],.l 15 []],.n 14 [751] [.l 16 [26161,52321]],.n 12 [1033] [.l 13 [8191]]],.n 9 [43,103,79,127] [.n 17 [991,131071] [.n 19 [210943,524287] [.l 20 [1048573],.l 20 [770047]],.l 18 []]],.n 9 [79,43,103,157] [.l 18 [751,991,6007,131071]],.n 8 [79,43,127,157] [.n 18 [991,313,7927,131071] [.l 19 [524287]],.n 16 [313,991,8191] [.n 18 [131071,262111] [.n 19 [524221,524287] [.l 25 [1048573,2029567,2069503],.l 20 [941503],.l 20 [699007],.l 23 [770047,2029567]],.l 19 [524287]],.n 18 [131071] [.l 19 [340903,318007,524287],.l 19 [524287]],.l 18 []],.n 10 [313] [.n 15 [1663,2503,8191] [.l 20 [63487,131071,1048447],.l 17 [63487],.n 17 [131071] [.l 18 [262111,253951],.l 18 [253951]]],.n 15 [3967,1663,7933,8191] [.l 19 [63463,40063,524287],.l 16 [63463],.n 16 [40063] [.l 18 [131071,262111]]],.n 12 [1663] [.l 21 [8191,5503,5827,16381,131071,524287]],.n 11 [] [.n 14 [3967,2503,3301,7933] [.l 18 [26407,52813,131071]],.l 20 [8191,2503,3301,3967,16381,131071,524287],.n 14 [2503,3301,3967,8191] [.n 16 [26407,52813] [.n 19 [131071,262111,524287] [.n 26 [4194271,1048573,33554167] [.l 27 [82018303]]]],.l 17 [20023,126943,131071],.l 17 [20023,131071]],.n 13 [2503,3301,5503,8191] [.l 15 [26407,20023]],.l 19 [3967,8191,2503,7933,5503,16381,524287],.n 20 [2503,3967,20023,7933,5503,8191,131071,160183,524287] [.l 26 [1281463,67108351]],.n 19 [2503,3967,20023,7933,5503,8191,131071,160183] [.l 26 [1048447,1015423,1281463],.l 20 [1048447]],.n 18 [2503,3967,8191,7933,5503,20023,131071,262111] [.l 21 [524221,524287,1015423],.l 28 [524221,524287,770047,67108351,41007103],.n 20 [524221,524287] [.l 21 [1397761]],.l 19 [524221],.n 19 [524287] [.l 20 [1048573,1015423],.l 20 [1015423,770047]]],.l 19 [2503,3967,7933,5503,8191,20023,131071,524287],.l 19 [2503,3967,7933,5503,8191,20023,131071],.n 17 [2503,3967,7933,5503,8191,20023] [.n 18 [160183,262111] [.l 19 [524221,524287]],.l 19 [160183,524287]]]]]]]

/- Saevarl’s certificate for the case where neither 19 nor 47 divides n. -/
def treeNo : CTree :=
  .n 1 [] [.n 2 [] [.n 12 [5,7,11,13,31,29,43,103,127,3967] [.n 13 [7933,5503,8191] [.l 19 [16381,131071,524287],.l 17 [26161,52321,131071]],.l 13 [4987,8191]],.n 5 [7,5,11,13,31] [.n 13 [43,103,59,61,127,823,5503,8191] [.n 20 [16381,131071,524287] [.l 23 [1685503,7995391]]],.n 6 [61,43] [.n 7 [103,79,127] [.n 13 [191,1951] [.l 18 [15607,131071,210943]],.n 9 [257] [.n 13 [823,1951,8191] [.l 17 [15607,131071]]],.n 11 [383,487,1531] [.n 16 [3061,6121] [.l 18 [131071]],.n 13 [5503,8191] [.l 16 [16381,15583,16273],.l 17 [15583,10111,48991,131071]]],.n 9 [383] [.n 10 [631] [.n 13 [1531,1951,3061,8191] [.n 17 [131071] [.n 21 [210943] [.l 25 [4194271,33554167]],.n 19 [524287] [.l 20 [1048447,699007]]]],.n 13 [1531,1951,5503,8191] [.n 18 [16381,15607,48991,131071] [.n 22 [499423,524287,4194271] [.l 24 [4534471]]],.l 17 [16381,13183,131071],.n 16 [15607,13183] [.n 18 [131071,262111] [.n 21 [524221,499423,524287] [.l 30 [3135487,16777183,63926143,100335583,82706431]],.l 21 [524287,499423,1048573,1397761]],.n 18 [131071,195967] [.l 25 [524287,499423,1048447,16777183]]],.l 18 [26161,15607,52321,48991,131071,262111]],.n 13 [1531,3061,6121,5503,8191] [.l 19 [16381,13183,31231,131071,524287],.n 16 [12241,13183] [.n 18 [97927,131071] [.l 21 [524287,1048447,1048573,2096893],.n 20 [524287,1048447] [.l 22 [1397761,2096893,2795521]]],.n 18 [131071,262111] [.l 24 [391711,524287,783421,524221,499711,1048573,4194271,6267367]]],.l 14 [12241]]],.n 12 [1531,823,1951,3061] [.l 20 [8191,6121,6793,16381,131071,524287],.n 18 [6121,5503,12241,15607,131071] [.l 25 [524287,499423,1048573,1685503],.l 20 [499423,524287]],.n 18 [6121,8191,16381,12241,15607,131071] [.l 23 [499423,524287],.l 19 [499423],.l 19 [391711],.l 20 [524287,1048573],.l 20 [524287]],.l 18 [6121,8191,16381,12241,15607],.l 16 [6121,12241,8191,15607,24481],.l 16 [6121,8191,12241,10111]]],.l 9 [487]],.n 8 [79,103,157] [.n 13 [257,313,8191] [.l 17 [13183,40063,131071]],.n 9 [383,313] [.n 12 [1531,1951] [.l 17 [5503,8191,40063,131071]],.n 12 [1531,3061,2503] [.n 17 [8191,131071] [.l 19 [499711,524287],.l 19 [524287]]],.n 12 [1531,3061] [.n 13 [6121,5503,8191] [.l 19 [31231,40063,131071,524287]],.n 13 [6121,8191] [.l 15 [16381,12241,13183],.n 14 [12241,13183] [.l 16 [20983,40063]]]],.n 13 [1531,2503,5503,8191] [.l 17 [16381,20023,31231,131071],.n 16 [13183,20023,48991] [.l 19 [131071,524287]]]],.n 10 [383,487,823] [.l 18 [1531,3061,6121,5023,12241,131071],.n 13 [1531,3061,6121,8191] [.l 18 [12241,15583,97927,131071,262111],.l 17 [12241,15583,131071]]],.n 9 [313,487] [.n 12 [823,2503] [.l 17 [4937,8191,15583,20023,131071],.n 13 [6143,8191] [.l 18 [20023,15583,24571,131071,160183],.l 18 [15583,24571,20023,131071,262111],.l 18 [15583,24571,20023,131071],.l 17 [15583,24571,20023]],.n 13 [5503,8191] [.l 15 [15583,20023]]]]],.n 7 [79,127] [.n 13 [157,191,313,1951,8191] [.l 21 [16381,107671,131071,249727,524287],.n 19 [16381,107671,131071,388111,524287] [.l 21 [776221]],.l 18 [15607,107671,131071],.l 17 [15607,107671],.n 18 [15607,131071,262111] [.l 21 [524221,499423,388111,524287],.l 19 [524221,388111,524287],.n 24 [388111,524287,499423,1048573,776221] [.l 26 [63926143,67108351]]],.l 18 [15607,131071],.l 17 [15607]],.n 11 [157,191,313] [.n 12 [2503] [.n 18 [8191,5503,131071,262111] [.n 21 [524221,524287] [.l 26 [4194271,16777183],.n 24 [4194271] [.l 26 [33554167,31981567],.l 25 [33554167]],.l 23 [7995391]],.l 19 [524221],.l 24 [388111,776221,4194271],.n 20 [524287,1048573] [.l 25 [1397761,2795521,5591041],.l 23 [1397761,2795521,7995391]],.l 23 [524287,572311,4194271,7995391],.l 20 [524287]],.n 18 [5503,8191,131071] [.n 19 [388111,499711,524287] [.l 26 [3104887,1048573,6209773,63963007],.l 25 [4194271,851863,33554167],.n 25 [1048447,2096893] [.l 26 [63963007]],.l 25 [3104887,1048447,6209773]],.n 19 [388111,524287] [.l 24 [1048573,776221,851863],.n 28 [4194271,1048573,776221,1048447,33554167] [.l 30 [397425151,1073733343]],.l 28 [1048573,776221,1048447,4194271,31981567],.l 26 [1048573,776221,1048447,4194271],.l 20 [1048573,1048447],.l 20 [776221,1048447],.l 23 [776221,572311,4194271,7995391],.l 21 [1048447,572311,2096893]],.l 19 [388111],.l 19 [499711,524287],.l 19 [524287]],.l 17 [5503,8191],.n 13 [8191] [.n 16 [9931,20023,31231] [.l 18 [131071,262111]]]]],.n 8 [157] [.n 10 [257,313] [.n 17 [2503,4111,1951,1663,8191,8221,20023] [.l 18 [262111],.l 19 [249727,524287],.l 19 [263071,524287]]],.n 10 [383,313,487] [.n 12 [1531,3061] [.n 16 [6121,8191] [.n 18 [131071,262111] [.n 19 [524221,524287] [.n 20 [1048573] [.l 30 [1554733,67108351],.l 26 [1554733],.l 28 [1722751,13782007]],.n 21 [783487] [.l 27 [4194271,16777183,33554167]],.l 21 [810367]],.l 19 [524287]],.l 19 [131071,202591,524287],.n 18 [131071] [.l 19 [524287]],.l 17 []],.l 15 [6121,12241]],.n 13 [1531,2503,8191] [.l 16 [15583,48991],.n 15 [20023] [.n 16 [48991,50647] [.l 18 [131071,160183]],.l 17 [50647,101293,131071]]],.n 12 [1531,3301] [.l 15 [8191,16381,15583,26407]]],.n 10 [383,313] [.n 13 [1531,3061,1117,1951,2503,6121,8191] [.l 19 [12241,15607,16381,24481,131071,499423,524287],.l 17 [12241,15607,24481,20023,131071]]]]]]]]]

def flat19 : List (Option (St × List St)) := flattenAux 16 x19 (succProd x19) x19.prod [(19,16)] tree19
def flat47 : List (Option (St × List St)) := flattenAux 16 x47 (succProd x47) x47.prod [(47,32)] tree47
def flatNo : List (Option (St × List St)) := flattenAux 16 xNo (succProd xNo) xNo.prod [] treeNo

noncomputable def checkAt (i : ℕ) : Bool :=
  if i < 238 then
    match flat19[i]? with | some e => checkEntry isBad19 e | none => true
  else if i < 338 then
    match flat47[i - 238]? with | some e => checkEntry isBad47 e | none => true
  else
    match flatNo[i - 338]? with | some e => checkEntry isBadNo e | none => true
set_option maxHeartbeats 0 in
private theorem ok0 : ∀ i : Fin 67, checkAt (8 * i.1 + 0) = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok1 : ∀ i : Fin 67, checkAt (8 * i.1 + 1) = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok2 : ∀ i : Fin 67, checkAt (8 * i.1 + 2) = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok3 : ∀ i : Fin 67, checkAt (8 * i.1 + 3) = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok4 : ∀ i : Fin 67, checkAt (8 * i.1 + 4) = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok5 : ∀ i : Fin 67, checkAt (8 * i.1 + 5) = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok6 : ∀ i : Fin 67, checkAt (8 * i.1 + 6) = true := by intro i; fin_cases i <;> decide +kernel
set_option maxHeartbeats 0 in
private theorem ok7 : ∀ i : Fin 67, checkAt (8 * i.1 + 7) = true := by intro i; fin_cases i <;> decide +kernel

private theorem okAll (i : ℕ) (hi : i < 534) : checkAt i = true := by
  have hq : i / 8 < 67 := by omega
  have hr : i % 8 < 8 := by omega
  have heq : 8 * (i / 8) + i % 8 = i := by omega
  rw [← heq]
  generalize i % 8 = r at hr
  interval_cases r
  · exact ok0 ⟨i / 8, hq⟩
  · exact ok1 ⟨i / 8, hq⟩
  · exact ok2 ⟨i / 8, hq⟩
  · exact ok3 ⟨i / 8, hq⟩
  · exact ok4 ⟨i / 8, hq⟩
  · exact ok5 ⟨i / 8, hq⟩
  · exact ok6 ⟨i / 8, hq⟩
  · exact ok7 ⟨i / 8, hq⟩

private theorem ok19 : ∀ e ∈ flat19, checkEntry isBad19 e = true := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hlen : flat19.length = 238 := by decide +kernel
  have h1 := okAll i (by omega)
  simp only [checkAt, show i < 238 by omega, ↓reduceIte, List.getElem?_eq_getElem hi] at h1
  exact h1

private theorem ok47 : ∀ e ∈ flat47, checkEntry isBad47 e = true := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hlen : flat47.length = 100 := by decide +kernel
  have h1 := okAll (i + 238) (by omega)
  simp only [checkAt, show ¬ i + 238 < 238 by omega,
    show i + 238 < 338 by omega, ↓reduceIte,
    show i + 238 - 238 = i by omega, List.getElem?_eq_getElem hi] at h1
  exact h1

private theorem okNo : ∀ e ∈ flatNo, checkEntry isBadNo e = true := by
  intro e he
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem he
  have hlen : flatNo.length = 196 := by decide +kernel
  have h1 := okAll (i + 338) (by omega)
  simp only [checkAt, show ¬ i + 338 < 238 by omega,
    show ¬ i + 338 < 338 by omega, ↓reduceIte,
    show i + 338 - 338 = i by omega,
    List.getElem?_eq_getElem hi] at h1
  exact h1

theorem bound_all {n : ℕ} (h : Erdos1052.IsUnitaryPerfect n)
    (hS : ∀ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ^ 2 ∣ n ↔ p = 3)
    (he : n.factorization 3 = 7) (hcls : padicValNat 2 n % 8 = 4) : padicValNat 2 n ≤ 63 := by
  by_contra hlt
  have hm : 64 ≤ padicValNat 2 n := by omega
  have hn0 : n ≠ 0 := h.2.ne'
  have hs : ∀ r ∈ n.primeFactors, r ≠ 2 → r ≠ 3 → n.factorization r = 1 := by
    intro r hr hr2 hr3
    have hrp := Nat.prime_of_mem_primeFactors hr
    have hpos := hrp.factorization_pos_of_dvd hn0 (Nat.dvd_of_mem_primeFactors hr)
    have : ¬ 2 ≤ n.factorization r := fun he' =>
      hr3 ((hS r).mp ⟨hrp, hr2, (hrp.pow_dvd_iff_le_factorization hn0).mpr he'⟩)
    omega
  have hzn : 3 ∣ n := Nat.dvd_of_factorization_pos (by rw [he]; norm_num)
  have hzpf : 3 ∈ n.primeFactors := Nat.mem_primeFactors.mpr ⟨by norm_num, hzn, hn0⟩
  obtain ⟨hP, E⟩ := kernel_balance_one h hzpf (by norm_num) hs
  rw [Nat.factorization_def n Nat.prime_two, he] at E
  have h3P : 3 ∉ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) :=
    fun h => (Finset.mem_filter.mp h).2 (Finset.mem_singleton_self 3)
  have hmemP : ∀ p, p.Prime → p ≠ 2 → p ≠ 3 →
      (p ∈ (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) ↔ p ∣ n) := fun p hp hp2 hp3 => by
    simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_singleton, Nat.mem_primeFactors]
    exact ⟨fun ⟨⟨_, _, hd, _⟩, _⟩ => hd, fun hd => ⟨⟨hp2, hp, hd, hn0⟩, hp3⟩⟩
  generalize (n.primeFactors.erase 2).filter (fun r => ¬ r ∈ ({3} : Finset ℕ)) = P at hP E h3P hmemP
  generalize padicValNat 2 n = m at E hm hcls
  have hn3 : ∀ {c : ℕ}, c ≠ 3 → c ∉ ({3} : Finset ℕ) := fun h h' => h (Finset.mem_singleton.mp h')
  obtain ⟨S1, S2, S3, S4, -, S6, S7, S8⟩ :=
    facts hP (prime_dvd_prime_pow (z := 3) (e := 7) (by norm_num)) E
  have hqm : 17 ∣ 2 ^ m + 1 := dvd17 hcls
  have hKd : 547 ∣ 1 + 3 ^ 7 := by norm_num
  have h547P := S7 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd
  have h17P := S2 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm
  have h137P := S1 137 (by norm_num) (by norm_num) (hn3 (by norm_num)) 547 h547P (by norm_num)
  have h23P := S1 23 (by norm_num) (by norm_num) (hn3 (by norm_num)) 137 h137P (by norm_num)
  have hled : ¬ 3 ^ 8 ∣ ∏ p ∈ P, (p + 1) := fun hd => by
    have h1 : 3 ^ 7 * 3 ∣ (2 ^ m + 1) * (1 + 3 ^ 7) * ∏ p ∈ P, (p + 1) := by
      have e8 : (3 : ℕ) ^ 7 * 3 = 3 ^ 8 := by norm_num
      rw [e8]
      exact Dvd.dvd.mul_left hd _
    rw [E] at h1
    have h2 : 3 ^ 7 * 3 ∣ 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) := by
      have e : 3 ^ 7 * (2 ^ (m + 1) * ∏ p ∈ P, p) = 2 ^ (m + 1) * 3 ^ 7 * ∏ p ∈ P, p := by ring
      rw [e]
      exact h1
    have h3 : 3 ∣ 2 ^ (m + 1) * ∏ p ∈ P, p := Nat.dvd_of_mul_dvd_mul_left (by norm_num) h2
    rcases (Nat.Prime.dvd_mul (by norm_num)).mp h3 with h4 | h4
    · have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) Nat.prime_two).mp
        (Nat.Prime.dvd_of_dvd_pow (by norm_num) h4)
      exact absurd h5 (by norm_num)
    · obtain ⟨p, hp, hpd⟩ := (Prime.dvd_finsetProd_iff (Nat.Prime.prime (by norm_num)) _).mp h4
      have h5 := (Nat.prime_dvd_prime_iff_eq (by norm_num) (hP p hp).1).mp hpd
      exact h3P (h5 ▸ hp)
  have e1 : (1 + 3 ^ 7 : ℕ) = 2188 := by norm_num
  have e2 : (3 ^ 7 : ℕ) = 2187 := by norm_num
  have mkC : ∀ (ex : ℕ → Bool), (∀ p ∈ P, ex p = false) → Ctx ex P m := fun ex hex =>
    { hP := hP, hz := h3P, excludes := hex, E := by rw [e1, e2] at E; exact E,
      s1 := fun c hc hc2 hcz p hp hd => S1 c hc hc2 (hn3 hcz) p hp hd,
      s3 := fun c hc hc2 hcz p hp p' hp' hd hd' => S3 c hc hc2 (hn3 hcz) p hp p' hp' hd hd',
      s6 := fun c hc hc2 hcz p hp => S6 c hc hc2 (hn3 hcz) p hp,
      hc547 := S8 547 (by norm_num) (by norm_num) (hn3 (by norm_num)) hKd,
      hc17 := S4 17 (by norm_num) (by norm_num) (hn3 (by norm_num)) hqm,
      led := hled, hm := hm }
  have hcl3 : ∀ p ∈ P, p < 3 → p ∈ ([] : List ℕ) := fun p hp hp3 => by
    have hpp := (hP p hp).1
    have hp2 := (hP p hp).2
    interval_cases p <;> first | exact absurd rfl hp2 | exact absurd hpp (by norm_num)
  have hlog3 : 2 ^ Nat.log2 3 = 2 := by decide
  by_cases h19 : 19 ∣ n
  · have h19P : 19 ∈ P := (hmemP 19 (by norm_num) (by norm_num) (by norm_num)).mpr h19
    have h5P := S1 5 (by norm_num) (by norm_num) (hn3 (by norm_num)) 19 h19P (by norm_num)
    have C := mkC isBad19 fun p hp => by simp only [isBad19, beq_false_iff]; exact fun e => h3P (e ▸ hp)
    have hinv := inv_root C (N := 3) (fu := 1) (X := x19) (fun x hx => by
      simp only [x19, List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl <;> assumption)
      (by decide +kernel) (fun p hp hp3 => absurd (hcl3 p hp hp3) List.not_mem_nil) (by norm_num) (by norm_num)
    rw [hlog3, show mkOQ x19 = [(19,16)] by decide] at hinv
    exact tree_sound C x19 16 tree19 (succProd x19) x19.prod [(19,16)] ok19 x19 hinv
  · have hn19 : 19 ∉ P := fun hm => h19 ((hmemP 19 (by norm_num) (by norm_num) (by norm_num)).mp hm)
    by_cases h47 : 47 ∣ n
    · have h47P : 47 ∈ P := (hmemP 47 (by norm_num) (by norm_num) (by norm_num)).mpr h47
      have C := mkC isBad47 fun p hp => by
        simp only [isBad47, Bool.or_eq_false_iff, beq_false_iff]
        exact ⟨fun e => h3P (e ▸ hp), fun e => hn19 (e ▸ hp)⟩
      have hinv := inv_root C (N := 3) (fu := 1) (X := x47) (fun x hx => by
        simp only [x47, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl <;> assumption)
        (by decide +kernel) (fun p hp hp3 => absurd (hcl3 p hp hp3) List.not_mem_nil) (by norm_num) (by norm_num)
      rw [hlog3, show mkOQ x47 = [(47,32)] by decide] at hinv
      exact tree_sound C x47 16 tree47 (succProd x47) x47.prod [(47,32)] ok47 x47 hinv
    · have hn47 : 47 ∉ P := fun hm => h47 ((hmemP 47 (by norm_num) (by norm_num) (by norm_num)).mp hm)
      have C := mkC isBadNo fun p hp => by
        simp only [isBadNo, Bool.or_eq_false_iff, beq_false_iff]
        exact ⟨fun e => h3P (e ▸ hp), fun e => hn19 (e ▸ hp), fun e => hn47 (e ▸ hp)⟩
      have hinv := inv_root C (N := 3) (fu := 1) (X := xNo) (fun x hx => by
        simp only [xNo, List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl <;> assumption)
        (by decide +kernel) (fun p hp hp3 => absurd (hcl3 p hp hp3) List.not_mem_nil) (by norm_num) (by norm_num)
      rw [hlog3, show mkOQ xNo = [] by decide] at hinv
      exact tree_sound C xNo 16 treeNo (succProd xNo) xNo.prod [] okNo xNo hinv

end OMA.Corollary1052.Core

theorem solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
  refine ⟨63, ?_⟩
  intro n perfect repeated vThree _ residue _ _ _
  exact OMA.Corollary1052.Core.bound_all perfect repeated vThree residue
end CH2

theorem OMA.solution : OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1.H2 := by
  exact OMA.R_Erdos1052_erdos_1052_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.main CH1.solution CH2.solution