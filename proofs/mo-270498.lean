import OMAStatements.S_mo_270498
import Mathlib

namespace OMA.P_mo_270498

open OMA.S_mo_270498

lemma fac_pow5_dvd (n : ℕ) : (n.factorial ^ 5) ∣ (5 * n).factorial := by
  have h1 : n.factorial * (4 * n).factorial ∣ (5 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 5 * n by omega)
    rw [show 5 * n - n = 4 * n by omega] at this
    exact ⟨(5 * n).choose n, by linarith⟩
  have h2 : n.factorial * (3 * n).factorial ∣ (4 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 4 * n by omega)
    rw [show 4 * n - n = 3 * n by omega] at this
    exact ⟨(4 * n).choose n, by linarith⟩
  have h3 : n.factorial * (2 * n).factorial ∣ (3 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 3 * n by omega)
    rw [show 3 * n - n = 2 * n by omega] at this
    exact ⟨(3 * n).choose n, by linarith⟩
  have h4 : n.factorial * n.factorial ∣ (2 * n).factorial := by
    have := Nat.choose_mul_factorial_mul_factorial (show n ≤ 2 * n by omega)
    rw [show 2 * n - n = n by omega] at this
    exact ⟨(2 * n).choose n, by linarith⟩
  have htot := dvd_trans
    (mul_dvd_mul_left n.factorial
      (dvd_trans (mul_dvd_mul_left n.factorial
        (dvd_trans (mul_dvd_mul_left n.factorial h4) h3)) h2)) h1
  rwa [show n.factorial * (n.factorial * (n.factorial * (n.factorial * n.factorial))) =
    n.factorial ^ 5 by ring] at htot

end OMA.P_mo_270498

open OMA.P_mo_270498 OMA.S_mo_270498 in
theorem OMA.solution : type_of% @OMA.S_mo_270498.main := by
  intro n
  have hf0 : quinticF0 0 = 1 := by unfold quinticF0; norm_num [Nat.factorial]
  have hf1 : quinticF0 1 = 120 := by unfold quinticF0; norm_num [Nat.factorial]
  have hf2 : quinticF0 2 = 113400 := by unfold quinticF0; norm_num [Nat.factorial]
  have hf3 : quinticF0 3 = 168168000 := by
    unfold quinticF0
    have h15 : (15 : ℕ).factorial = 1307674368000 := by decide
    have h3 : (3 : ℕ).factorial = 6 := by decide
    norm_num [show 5 * 3 = 15 by omega, h15, h3]
  have hg1 : quinticF1 0 = 0 := by unfold quinticF1 harm; simp [hf0]
  have hg2 : quinticF1 1 = 770 := by
    unfold quinticF1 harm; rw [hf1]
    rw [show Finset.Icc 1 (5 * 1) = {1, 2, 3, 4, 5} by decide, Finset.Icc_self]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hg3 : quinticF1 2 = 810225 := by
    unfold quinticF1 harm; rw [hf2]
    rw [show Finset.Icc 1 (5 * 2) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10} by decide,
      show Finset.Icc 1 2 = {1, 2} by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  have hg4 : quinticF1 3 = (3745679000 : ℚ) / 3 := by
    unfold quinticF1 harm; rw [hf3]
    rw [show Finset.Icc 1 (5 * 3) = {1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15} by decide,
      show Finset.Icc 1 3 = {1, 2, 3} by decide]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
  refine ⟨fac_pow5_dvd n, ⟨hf0, hf1, hf2, hf3⟩, ⟨hg1, hg2, hg3, hg4⟩, ?_, ?_, ?_⟩
  · dsimp only
    refine ⟨by rw [hf0, hg2]; norm_num, by rw [hf0, hf1, hg3]; norm_num,
      by rw [hf0, hf1, hf2, hg4]; norm_num, ?_⟩
    rintro ⟨m, hm⟩
    have h1 : (3 : ℤ) * m = 3225308000 := by
      have : ((3 * m : ℤ) : ℚ) = (3225308000 : ℚ) := by push_cast; linarith
      exact_mod_cast this
    omega
  · dsimp only; norm_num
  · dsimp only
    intro d hd1 hd4
    let z : Polynomial ℚ :=
      Polynomial.X - Polynomial.C 770 * Polynomial.X ^ 2 +
        Polynomial.C 171525 * Polynomial.X ^ 3 - Polynomial.C 81623000 * Polynomial.X ^ 4
    have hz_c : ∀ k : ℕ, z.coeff k =
        match k with
        | 1 => 1
        | 2 => -770
        | 3 => 171525
        | 4 => -81623000
        | _ => 0 := fun k => by
      dsimp only [z]
      cases k with
      | zero => simp [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
      | succ k1 => cases k1 with
        | zero => simp [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
        | succ k2 => cases k2 with
          | zero => simp [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
          | succ k3 => cases k3 with
            | zero => simp [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
            | succ k4 => cases k4 with
              | zero => simp [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X]
              | succ k5 => simp [Polynomial.coeff_sub, Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, Polynomial.coeff_X, show k5 + 5 ≠ 1 by omega, show k5 + 5 ≠ 2 by omega, show k5 + 5 ≠ 3 by omega, show k5 + 5 ≠ 4 by omega]
    have hmul_c : ∀ (p r : Polynomial ℚ) (k : ℕ),
        (p * r).coeff k = ∑ i ∈ Finset.range (k + 1), p.coeff i * r.coeff (k - i) := fun p r k => by
      rw [Polynomial.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ (fun i j => p.coeff i * r.coeff j)]
    have hz2_c : ∀ k ≤ 4, (z ^ 2).coeff k =
        match k with
        | 2 => 1
        | 3 => -1540
        | 4 => 935950
        | _ => 0 := fun k hk => by
      rw [sq, hmul_c]
      interval_cases k <;> simp [Finset.sum_range_succ, hz_c] <;> norm_num
    have hz3_c : ∀ k ≤ 4, (z ^ 3).coeff k =
        match k with
        | 3 => 1
        | 4 => -2310
        | _ => 0 := fun k hk => by
      rw [pow_succ, hmul_c]
      interval_cases k <;> simp [Finset.sum_range_succ, hz_c, hz2_c] <;> norm_num
    have hz4_c : ∀ k ≤ 4, (z ^ 4).coeff k = if k = 4 then 1 else 0 := fun k hk => by
      rw [pow_succ, hmul_c]
      interval_cases k <;> simp [Finset.sum_range_succ, hz_c, hz3_c]
    have hcomp_eq :
        (Polynomial.X + Polynomial.C (770 : ℚ) * Polynomial.X ^ 2 +
          Polynomial.C 1014275 * Polynomial.X ^ 3 + Polynomial.C 1703916750 * Polynomial.X ^ 4).comp z =
        z + Polynomial.C (770 : ℚ) * z ^ 2 +
          Polynomial.C 1014275 * z ^ 3 + Polynomial.C 1703916750 * z ^ 4 := by
      simp only [Polynomial.add_comp, Polynomial.mul_comp, Polynomial.C_comp,
        Polynomial.pow_comp, Polynomial.X_comp]
    rw [hcomp_eq]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul]
    rw [hz_c d, hz2_c d hd4, hz3_c d hd4, hz4_c d hd4]
    interval_cases d <;> norm_num
