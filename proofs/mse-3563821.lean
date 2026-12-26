import OMAStatements.S_mse_3563821
import Mathlib

/-!
Shorter version of the merged proof. Since p = 1 mod 4, p is neither 3 nor 7, so 3 and 7 divide m and
441 divides m^2. Also 5 divides n = p^k m^2, and 5 is coprime to 441, so 2205 = 5 * 3^2 * 7^2 divides n,
whichever of p or m the factor 5 comes from. 2205 is abundant (sigma = 4446 > 4410), and every nonzero
multiple of an abundant number is abundant (Nat.Abundant.of_dvd), so n cannot be perfect.
-/

open scoped ArithmeticFunction.sigma in
theorem OMA.solution : type_of% @OMA.S_mse_3563821.main := by
  intro p k m hp hp4 hm hperf h105
  have q (r) (hr : r.Prime) (h : r ∣ 105) (hrp : r ≠ p) : r ∣ m := by
    rcases hr.dvd_mul.1 (h.trans h105) with h | h
    · exact absurd ((Nat.prime_dvd_prime_iff_eq hr hp).1 (hr.dvd_of_dvd_pow h)) hrp
    · exact hr.dvd_of_dvd_pow h
  have h21 : 21 ∣ m := Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num)
    (q 3 (by norm_num) (by norm_num) (by omega)) (q 7 (by norm_num) (by norm_num) (by omega))
  have := (Nat.abundant_iff_sum_divisors.2 (by decide +kernel : 2 * 2205 < ∑ i ∈ Nat.divisors 2205, i)).of_dvd
    (Nat.Coprime.mul_dvd_of_dvd_of_dvd (by norm_num) ((by norm_num : 5 ∣ 105).trans h105)
      ((pow_dvd_pow_of_dvd h21 2).trans (dvd_mul_left _ _)) : 5 * 21 ^ 2 ∣ _) (by have := hp.pos; positivity)
  rw [Nat.abundant_iff_sum_divisors, ← ArithmeticFunction.sigma_one_apply, hperf] at this
  omega
