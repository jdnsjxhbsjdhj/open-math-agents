import OMAReductions.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1
import Mathlib

-- Credit: @drdedge

/-!
# Recurrence of the imprimitive coefficients

Separate the p-power part of the index. The symmetric sums in two
variables satisfy the required quadratic recurrence, while the other
prime factors and the coprimality condition are unchanged.
-/

namespace Octahedral

open NumberField
open scoped Classical
noncomputable section

private def oct_symm (x y : ℂ) (k : ℕ) : ℂ :=
  ∑ j ∈ Finset.range (k + 1), x ^ j * y ^ (k - j)

private lemma oct_symm_zero (x y : ℂ) : oct_symm x y 0 = 1 := by
  simp [oct_symm]

private lemma oct_symm_succ (x y : ℂ) (k : ℕ) :
    oct_symm x y (k + 1) = y * oct_symm x y k + x ^ (k + 1) := by
  unfold oct_symm
  rw [Finset.sum_range_succ, Nat.sub_self, pow_zero, mul_one, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j hj => ?_
  have hj' : j < k + 1 := Finset.mem_range.mp hj
  rw [show k + 1 - j = k - j + 1 by omega, pow_succ]
  ring

private lemma oct_symm_rec (x y : ℂ) (k : ℕ) :
    oct_symm x y (k + 1 + 1) + x * y * oct_symm x y k =
      (x + y) * oct_symm x y (k + 1) := by
  rw [oct_symm_succ x y (k + 1), oct_symm_succ x y k, pow_succ x (k + 1)]
  ring

private def oct_value (S : ℕ) (a b : ℕ → ℂ) (n : ℕ) : ℂ :=
  if n.Coprime S then
    ∏ q ∈ n.primeFactors, oct_symm (a q) (b q) (n.factorization q)
  else 0

private lemma oct_split (S : ℕ) (a b : ℕ → ℂ) {p m : ℕ} (hp : p.Prime)
    (hpS : ¬ p ∣ S) (hm : ¬ p ∣ m) (k : ℕ) :
    oct_value S a b (p ^ k * m) = oct_symm (a p) (b p) k * oct_value S a b m := by
  cases k with
  | zero => rw [pow_zero, one_mul, oct_symm_zero, one_mul]
  | succ k =>
    have hm0 : m ≠ 0 := fun h => hm (by rw [h]; exact dvd_zero p)
    have hnmem : p ∉ m.primeFactors := fun h => hm (Nat.dvd_of_mem_primeFactors h)
    have hpc : (p ^ (k + 1)).Coprime S := (hp.coprime_iff_not_dvd.mpr hpS).pow_left _
    unfold oct_value
    by_cases hms : m.Coprime S
    · rw [if_pos (Nat.coprime_mul_iff_left.mpr ⟨hpc,hms⟩), if_pos hms, Nat.primeFactors_mul (pow_ne_zero _ hp.ne_zero) hm0,
        Nat.primeFactors_pow_succ, hp.primeFactors, Finset.singleton_union,
        Finset.prod_insert hnmem, Nat.factorization_mul (pow_ne_zero _ hp.ne_zero) hm0,
        hp.factorization_pow, Finsupp.add_apply, Finsupp.single_eq_same,
        Nat.factorization_eq_zero_of_not_dvd hm, add_zero]
      congr 1
      refine Finset.prod_congr rfl fun q hq => ?_
      have hqp : q ≠ p := fun h => hnmem (h ▸ hq)
      simp only [Finsupp.add_apply, Finsupp.single_apply, hqp, Ne.symm hqp, if_false, zero_add]
    · rw [if_neg (fun h => hms (Nat.coprime_mul_iff_left.mp h).2), if_neg hms, mul_zero]

private lemma oct_step (S : ℕ) (a b : ℕ → ℂ) {p m : ℕ} (hp : p.Prime)
    (hpS : ¬ p ∣ S) (hm : ¬ p ∣ m) (k : ℕ) :
    oct_value S a b (p * (p ^ k * m)) + a p * b p *
      (if p ∣ p ^ k * m then oct_value S a b (p ^ k * m / p) else 0) =
      (a p + b p) * oct_value S a b (p ^ k * m) := by
  have hs := oct_split S a b hp hpS hm
  have hmul (j : ℕ) : p * (p ^ j * m) = p ^ (j + 1) * m := by
    rw [pow_succ', mul_assoc]
  rw [hmul k, hs (k + 1), hs k]
  cases k with
  | zero =>
    rw [pow_zero, one_mul, if_neg hm, oct_symm_succ, oct_symm_zero, pow_one]
    ring
  | succ k =>
    have hdiv : p ^ (k + 1) * m / p = p ^ k * m := by
      rw [← hmul k, Nat.mul_div_cancel_left _ hp.pos]
    have hdvd : p ∣ p ^ (k + 1) * m := by rw [← hmul k]; exact dvd_mul_right _ _
    rw [if_pos hdvd, hdiv, hs k]
    linear_combination oct_value S a b m * oct_symm_rec (a p) (b p) k

lemma oct_rec (S : ℕ) (hS : 3 ∣ S) (a b : ℕ → ℂ) :
    let f := fun n : ℕ => if n.Coprime S then
      ∏ p ∈ n.primeFactors, ∑ j ∈ Finset.range (n.factorization p + 1),
        a p ^ j * b p ^ (n.factorization p - j)
      else (0 : ℂ)
    f 1 = 1 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ S → ∀ n : ℕ,
      f (p*n) + a p * b p * (if p ∣ n then f (n / p) else 0) = (a p + b p) * f n := by
  change oct_value S a b 1 = 1 ∧ ∀ p : ℕ, p.Prime → ¬ p ∣ S → ∀ n : ℕ,
    oct_value S a b (p*n) + a p * b p * (if p ∣ n then oct_value S a b (n / p) else 0) =
      (a p + b p) * oct_value S a b n
  constructor
  · simp [oct_value]
  intro p hp hpS n
  by_cases hn : n = 0
  · have hne : S ≠ 1 := by
      intro h
      rw [h] at hS
      exact (by decide : ¬ (3 : ℕ) ∣ 1) hS
    have hf0 : oct_value S a b 0 = 0 := by simp [oct_value, Nat.coprime_zero_left, hne]
    simp [hn, hf0]
  let k := n.factorization p
  let m := n / p ^ k
  have hm : ¬ p ∣ m := Nat.not_dvd_ordCompl hp hn
  have hkm : p ^ k * m = n := Nat.ordProj_mul_ordCompl_eq_self n p
  have h := oct_step S a b hp hpS hm k
  rw [hkm] at h
  exact h

end

end Octahedral

theorem OMA.solution : OMA.R_HasseWeil_exists_hasAnalyticContinuation_rat_R1_H2_R1_H1_R2_H2_R1_H3_R1_H2_R1_H2_R1_H2_R1_H3_R1_H2_R1.H3 := Octahedral.oct_rec
