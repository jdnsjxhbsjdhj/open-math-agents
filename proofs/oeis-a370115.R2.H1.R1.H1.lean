-- Source: https://oeis.org/A370115
-- Credit: @max-otc

import OMAReductions.R_oeis_a370115_R2_H1_R1

open OMA.S_oeis_a370115 Finset

namespace OeisA370115H1

private def isPrimeB (n : ℕ) : Bool :=
  2 ≤ n && (List.range n).all (fun d => d < 2 || n % d != 0)

private lemma isPrimeB_of_prime {n : ℕ} (hp : n.Prime) : isPrimeB n = true := by
  unfold isPrimeB
  rw [Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true]
  refine ⟨hp.two_le, fun d hd => ?_⟩
  have hdn : d < n := List.mem_range.mp hd
  simp only [Bool.or_eq_true, decide_eq_true_eq, bne_iff_ne]
  by_cases hd2 : d < 2
  · left; exact hd2
  · right
    intro hmod
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hmod) with rfl | rfl <;> omega

private lemma nth_prime_three : Nat.nth Nat.Prime 3 = 7 := by
  have hc : Nat.count Nat.Prime 7 = 3 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : Nat.Prime 7)

private lemma nth_prime_four : Nat.nth Nat.Prime 4 = 11 := by
  have hc : Nat.count Nat.Prime 11 = 4 := by decide
  rw [← hc]
  exact Nat.nth_count (by norm_num : Nat.Prime 11)

private lemma expAux_zero : ∀ fuel i, expAux fuel i 0 = 1 := by
  intro fuel
  induction fuel with
  | zero => intro i; rfl
  | succ fuel ih =>
    intro i
    simp [expAux, ih]

private def primExpFast (m : ℕ) : ℕ :=
  2 ^ (m % 2) * 3 ^ ((m / 2) % 3) * 5 ^ ((m / 6) % 5) *
    7 ^ ((m / 30) % 7) * 11 ^ ((m / 210) % 11)

private lemma primExpFast_pos (m : ℕ) : 0 < primExpFast m := by
  unfold primExpFast
  positivity

private lemma primExp_eq_fast {m : ℕ} (hm0 : 0 < m) (hm300 : m ≤ 300) :
    primExp m = primExpFast m := by
  unfold primExp primExpFast
  by_cases hm5 : 5 ≤ m
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 5 := ⟨m - 5, by omega⟩
    simp only [expAux, Nat.reduceAdd, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
      Nat.nth_prime_two_eq_five, nth_prime_three, nth_prime_four]
    have hdiv6 : (k + 5) / 2 / 3 = (k + 5) / 6 := by omega
    have hdiv30 : (k + 5) / 2 / 3 / 5 = (k + 5) / 30 := by omega
    have hdiv210 : (k + 5) / 2 / 3 / 5 / 7 = (k + 5) / 210 := by omega
    have hdiv0 : (k + 5) / 2 / 3 / 5 / 7 / 11 = 0 := by omega
    rw [hdiv0, expAux_zero, mul_one, hdiv210, hdiv30, hdiv6]
    ring
  · interval_cases m <;>
      simp [expAux, Nat.nth_prime_zero_eq_two, Nat.nth_prime_one_eq_three,
        Nat.nth_prime_two_eq_five]

private lemma arithDeriv_ge_two_mul_div {n p : ℕ} (hn : n ≠ 0) (hp : p.Prime)
    (hsq : p * p ∣ n) : 2 * (n / p) ≤ arithDeriv n := by
  have hmem : p ∈ n.primeFactors :=
    Nat.mem_primeFactors.mpr ⟨hp, dvd_trans (dvd_mul_left p p) hsq, hn⟩
  have hfac : 2 ≤ n.factorization p := by
    rw [← sq] at hsq
    exact (hp.pow_dvd_iff_le_factorization hn).mp hsq
  have hterm : n / p * n.factorization p ≤ arithDeriv n :=
    Finset.single_le_sum (f := fun q => n / q * n.factorization q)
      (fun _ _ => Nat.zero_le _) hmem
  have hmul : 2 * (n / p) ≤ n / p * n.factorization p := by
    rw [mul_comm 2]
    exact Nat.mul_le_mul_left _ hfac
  exact le_trans hmul hterm

private lemma arithDeriv_prime {p : ℕ} (hp : p.Prime) : arithDeriv p = 1 := by
  unfold arithDeriv
  rw [hp.primeFactors, Finset.sum_singleton, Nat.div_self hp.pos, hp.factorization_self, mul_one]

private lemma arithDeriv_prime_sq {p : ℕ} (hp : p.Prime) : arithDeriv (p * p) = 2 * p := by
  unfold arithDeriv
  rw [← sq, Nat.primeFactors_pow p (by decide : 2 ≠ 0), hp.primeFactors, Finset.sum_singleton]
  rw [Nat.Prime.factorization_pow hp, Finsupp.single_eq_same, sq, Nat.mul_div_cancel_left p hp.pos]
  ring

private lemma arithDeriv_mul_coprime {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0)
    (hcop : Nat.Coprime a b) :
    arithDeriv (a * b) = arithDeriv a * b + a * arithDeriv b := by
  unfold arithDeriv
  rw [hcop.primeFactors_mul]
  have hdisj : Disjoint a.primeFactors b.primeFactors := hcop.disjoint_primeFactors
  rw [Finset.sum_union hdisj, Finset.sum_mul, Finset.mul_sum]
  congr 1
  · apply Finset.sum_congr rfl
    intro q hq
    have hq_dvd : q ∣ a := Nat.dvd_of_mem_primeFactors hq
    have hq_not : q ∉ b.primeFactors := Finset.disjoint_left.mp hdisj hq
    have hfb : b.factorization q = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [← Nat.support_factorization] at hq_not)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hfb, add_zero,
      Nat.mul_div_right_comm hq_dvd]
    ring
  · apply Finset.sum_congr rfl
    intro q hq
    have hq_dvd : q ∣ b := Nat.dvd_of_mem_primeFactors hq
    have hq_not : q ∉ a.primeFactors := Finset.disjoint_right.mp hdisj hq
    have hfa : a.factorization q = 0 :=
      Finsupp.notMem_support_iff.mp (by rwa [← Nat.support_factorization] at hq_not)
    rw [Nat.factorization_mul ha hb, Finsupp.add_apply, hfa, zero_add,
      Nat.mul_div_assoc a hq_dvd]
    ring

private def exceptPairs : List (ℕ × ℕ) :=
  [(30, 2), (210, 2), (210, 3), (210, 5), (210, 7), (212, 2), (213, 3)]

private lemma all_large_or_except :
    (List.range 301).all (fun d =>
      d == 0 || (List.range (d + 1)).all (fun p =>
        !isPrimeB p || d % p != 0 ||
        d < 2 * (Nat.lcm (p * p) (primExpFast d) / p) ||
        exceptPairs.any (fun e => e.1 == d && e.2 == p))) = true := by
  decide +kernel

end OeisA370115H1

open OeisA370115H1

theorem OMA.solution : OMA.R_oeis_a370115_R2_H1_R1.H1 := by
  intro d p hd300 hd0 hp hdvd
  rw [primExp_eq_fast hd0 hd300]
  have hrow := List.all_eq_true.mp all_large_or_except d (List.mem_range.mpr (by omega))
  simp only [show d ≠ 0 by omega, beq_iff_eq, false_or, Bool.or_eq_true] at hrow
  have hp_le : p ≤ d := Nat.le_of_dvd hd0 hdvd
  have hcol := List.all_eq_true.mp hrow p (List.mem_range.mpr (by omega))
  simp only [isPrimeB_of_prime hp, Nat.mod_eq_zero_of_dvd hdvd, Bool.not_true, bne_iff_ne,
    ne_eq, not_true_eq_false, Bool.false_or, Bool.or_eq_true, false_or,
    decide_eq_true_eq, List.any_eq_true, Bool.and_eq_true, beq_iff_eq] at hcol
  rcases hcol with hgt | hex
  · have hNne : Nat.lcm (p * p) (primExpFast d) ≠ 0 :=
      Nat.lcm_ne_zero (mul_ne_zero hp.ne_zero hp.ne_zero) (primExpFast_pos d).ne'
    have hge := arithDeriv_ge_two_mul_div hNne hp (Nat.dvd_lcm_left (p * p) (primExpFast d))
    omega
  · rcases hex with ⟨⟨d', p'⟩, hmem, hd', hp'⟩
    dsimp only at hd' hp'
    subst hd'; subst hp'
    simp only [exceptPairs, List.mem_cons, List.mem_nil_iff, or_false, Prod.mk.injEq] at hmem
    rcases hmem with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hN : Nat.lcm (2 * 2) (primExpFast 30) = (2 * 2) * 7 := by decide
      rw [hN, arithDeriv_mul_coprime (by decide) (by decide) (by decide),
        arithDeriv_prime_sq (by norm_num), arithDeriv_prime (by norm_num)]
      norm_num
    · have hN : Nat.lcm (2 * 2) (primExpFast 210) = (2 * 2) * 11 := by decide
      rw [hN, arithDeriv_mul_coprime (by decide) (by decide) (by decide),
        arithDeriv_prime_sq (by norm_num), arithDeriv_prime (by norm_num)]
      norm_num
    · have hN : Nat.lcm (3 * 3) (primExpFast 210) = (3 * 3) * 11 := by decide
      rw [hN, arithDeriv_mul_coprime (by decide) (by decide) (by decide),
        arithDeriv_prime_sq (by norm_num), arithDeriv_prime (by norm_num)]
      norm_num
    · have hN : Nat.lcm (5 * 5) (primExpFast 210) = (5 * 5) * 11 := by decide
      rw [hN, arithDeriv_mul_coprime (by decide) (by decide) (by decide),
        arithDeriv_prime_sq (by norm_num), arithDeriv_prime (by norm_num)]
      norm_num
    · have hN : Nat.lcm (7 * 7) (primExpFast 210) = (7 * 7) * 11 := by decide
      rw [hN, arithDeriv_mul_coprime (by decide) (by decide) (by decide),
        arithDeriv_prime_sq (by norm_num), arithDeriv_prime (by norm_num)]
      norm_num
    · have hN : Nat.lcm (2 * 2) (primExpFast 212) = ((2 * 2) * 3) * 11 := by decide
      rw [hN, arithDeriv_mul_coprime (by decide) (by decide) (by decide),
        arithDeriv_mul_coprime (by decide) (by decide) (by decide),
        arithDeriv_prime_sq (by norm_num), arithDeriv_prime (by norm_num),
        arithDeriv_prime (by norm_num)]
      norm_num
    · have hN : Nat.lcm (3 * 3) (primExpFast 213) = (2 * (3 * 3)) * 11 := by decide
      rw [hN, arithDeriv_mul_coprime (by decide) (by decide) (by decide),
        arithDeriv_mul_coprime (by decide) (by decide) (by decide),
        arithDeriv_prime (by norm_num), arithDeriv_prime_sq (by norm_num),
        arithDeriv_prime (by norm_num)]
      norm_num
