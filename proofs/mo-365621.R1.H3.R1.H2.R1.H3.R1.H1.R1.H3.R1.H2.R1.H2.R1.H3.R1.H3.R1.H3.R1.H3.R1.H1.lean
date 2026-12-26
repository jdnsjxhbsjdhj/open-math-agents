import OMAReductions.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

namespace OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open scoped BigOperators

private noncomputable def liouvilleR : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (-1 : ℝ) ^ ArithmeticFunction.cardFactors n, by simp⟩

private noncomputable def zetaR : ArithmeticFunction ℝ :=
  ⟨fun n => if n = 0 then 0 else (1 : ℝ), by simp⟩

private lemma isMultiplicative_liouvilleR : liouvilleR.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · simp [liouvilleR]
  · intro m n hm hn _
    simp only [liouvilleR, ArithmeticFunction.coe_mk, mul_eq_zero, hm, hn, or_self, ↓reduceIte]
    rw [ArithmeticFunction.cardFactors_mul hm hn, pow_add]

private lemma isMultiplicative_zetaR : zetaR.IsMultiplicative := by
  rw [ArithmeticFunction.IsMultiplicative.iff_ne_zero]
  refine ⟨?_, ?_⟩
  · simp [zetaR]
  · intro m n hm hn _
    simp [zetaR, hm, hn]

private lemma liouvilleR_mul_zetaR_apply {n : ℕ} (hn : 1 ≤ n) :
    (liouvilleR * zetaR) n = ∑ d ∈ n.divisors, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors d) := by
  rw [ArithmeticFunction.mul_apply, Nat.sum_divisorsAntidiagonal (fun x y => liouvilleR x * zetaR y)]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hd_dvd : d ∣ n := Nat.dvd_of_mem_divisors hd
  have hd_pos : 0 < d := Nat.pos_of_dvd_of_pos hd_dvd (by omega)
  have hq_pos : 0 < n / d := Nat.div_pos (Nat.le_of_dvd (by omega) hd_dvd) hd_pos
  simp [liouvilleR, zetaR, hd_pos.ne', hq_pos.ne']

private lemma sum_neg_one_pow_range (k : ℕ) :
    (∑ j ∈ Finset.range (k + 1), (-1 : ℝ) ^ j) = if Even k then (1 : ℝ) else 0 := by
  induction k with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    by_cases hm : Even m
    · have hodd : ¬ Even (m + 1) := by
        obtain ⟨r, rfl⟩ := hm
        intro ⟨s, hs⟩
        omega
      have hpow : (-1 : ℝ) ^ (m + 1) = -1 := by
        obtain ⟨r, rfl⟩ := hm
        rw [show r + r + 1 = 2 * r + 1 by omega, pow_add, pow_mul]
        norm_num
      rw [if_pos hm, if_neg hodd, hpow]
      ring
    · have heven : Even (m + 1) := by
        rcases Nat.even_or_odd m with h | ⟨r, rfl⟩
        · exact absurd h hm
        · exact ⟨r + 1, by omega⟩
      have hpow : (-1 : ℝ) ^ (m + 1) = 1 := by
        obtain ⟨r, hr⟩ := heven
        rw [hr, show r + r = 2 * r by omega, pow_mul]
        norm_num
      rw [if_neg hm, if_pos heven, hpow]
      ring

private lemma liouvilleR_mul_zetaR_prime_pow {p k : ℕ} (hp : p.Prime) :
    (liouvilleR * zetaR) (p ^ k) = if Even k then (1 : ℝ) else 0 := by
  rw [liouvilleR_mul_zetaR_apply (Nat.one_le_pow k p hp.pos), Nat.divisors_prime_pow hp k,
    Finset.sum_map]
  simp only [Function.Embedding.coeFn_mk, ArithmeticFunction.cardFactors_apply_prime_pow hp]
  exact sum_neg_one_pow_range k

private lemma liouville_divisor_sum_eq_sq_ind (n : ℕ) (hn : 1 ≤ n) :
    (∑ d ∈ n.divisors, ((-1 : ℝ) ^ ArithmeticFunction.cardFactors d)) =
      if (Nat.sqrt n) ^ 2 = n then (1 : ℝ) else 0 := by
  have hn0 : n ≠ 0 := by omega
  rw [← liouvilleR_mul_zetaR_apply hn]
  have hmult : (liouvilleR * zetaR).IsMultiplicative :=
    isMultiplicative_liouvilleR.mul isMultiplicative_zetaR
  rw [hmult.multiplicative_factorization _ hn0, Finsupp.prod]
  have hprod_eq :
      (∏ p ∈ n.factorization.support, (liouvilleR * zetaR) (p ^ n.factorization p)) =
        ∏ p ∈ n.factorization.support, if Even (n.factorization p) then (1 : ℝ) else 0 := by
    refine Finset.prod_congr rfl fun p hp => ?_
    have hprime : p.Prime :=
      Nat.prime_of_mem_primeFactors (by simpa [Nat.support_factorization] using hp)
    exact liouvilleR_mul_zetaR_prime_pow hprime
  rw [hprod_eq]
  by_cases hev : ∀ p ∈ n.factorization.support, Even (n.factorization p)
  · have hprod1 :
        (∏ p ∈ n.factorization.support, if Even (n.factorization p) then (1 : ℝ) else 0) = 1 :=
      Finset.prod_eq_one fun p hp => if_pos (hev p hp)
    have hsq : (Nat.sqrt n) ^ 2 = n := by
      set m : ℕ := ∏ p ∈ n.factorization.support, p ^ (n.factorization p / 2)
      have hm2 : m ^ 2 = n := by
        calc m ^ 2
            = ∏ p ∈ n.factorization.support, (p ^ (n.factorization p / 2)) ^ 2 :=
              (Finset.prod_pow n.factorization.support 2 _).symm
          _ = ∏ p ∈ n.factorization.support, p ^ n.factorization p := by
              refine Finset.prod_congr rfl fun p hp => ?_
              rw [← pow_mul]
              congr 1
              obtain ⟨r, hr⟩ := hev p hp
              omega
          _ = n := Nat.prod_factorization_pow_eq_self hn0
      have hsq_m : Nat.sqrt (m ^ 2) = m := by
        rw [sq]
        exact Nat.sqrt_eq m
      rw [← hm2, hsq_m]
    rw [hprod1, if_pos hsq]
  · push Not at hev
    obtain ⟨p, hp, hodd⟩ := hev
    have hprod0 :
        (∏ q ∈ n.factorization.support, if Even (n.factorization q) then (1 : ℝ) else 0) = 0 :=
      Finset.prod_eq_zero hp (if_neg hodd)
    have hnsq : (Nat.sqrt n) ^ 2 ≠ n := by
      intro hsq
      have hfac : n.factorization p = 2 * (Nat.sqrt n).factorization p := by
        rw [← hsq, Nat.factorization_pow]
        simp
      exact hodd ⟨(Nat.sqrt n).factorization p, by omega⟩
    rw [hprod0, if_neg hnsq]

end OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

theorem OMA.solution :
    OMA.R_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro n hn
  exact OMA.P_mo_365621_R1_H3_R1_H2_R1_H3_R1_H1_R1_H3_R1_H2_R1_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.liouville_divisor_sum_eq_sq_ind n hn
