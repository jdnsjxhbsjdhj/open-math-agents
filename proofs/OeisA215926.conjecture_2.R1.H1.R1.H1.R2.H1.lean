import OMAReductions.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2
import Mathlib

open Finset ArithmeticFunction
open scoped ArithmeticFunction.sigma

/-! `σ` is multiplicative and `σ(p^e) = 1 + p (1 + ⋯ + p^(e-1)) ≡ 1 (mod p)`. -/

theorem OMA.solution : OMA.R_OeisA215926_conjecture_2_R1_H1_R1_H1_R2.H1 := by
  intro b p hodd _ _ hp hpb hnd heq
  exfalso
  apply hnd
  have hb0 : 0 < b := hodd.pos
  have hN0 : 0 < b ^ 2 := by positivity
  set M := b ^ 2 / p ^ (b ^ 2).factorization p with hM
  have hcop : Nat.Coprime (p ^ (b ^ 2).factorization p) M :=
    (Nat.coprime_ordCompl hp hN0.ne').pow_left _
  have hsplit : p ^ (b ^ 2).factorization p * M = b ^ 2 := Nat.ordProj_mul_ordCompl_eq_self _ p
  obtain ⟨X, hX⟩ : ∃ X, sigma 1 (p ^ (b ^ 2).factorization p) = 1 + p * X := by
    rw [sigma_one_apply_prime_pow hp, Finset.sum_range_succ']
    refine ⟨∑ i ∈ Finset.range ((b ^ 2).factorization p), p ^ i, ?_⟩
    rw [Finset.mul_sum, pow_zero, add_comm]
    congr 1
    exact Finset.sum_congr rfl (fun i _ => by ring)
  have hG : sigma 1 (b ^ 2) = sigma 1 M + p * (X * sigma 1 M) := by
    rw [← hsplit, isMultiplicative_sigma.map_mul_of_coprime hcop, hX]
    ring
  have h2 : p ∣ sigma 1 (b ^ 2) + 1 := by
    rw [heq]; exact Dvd.dvd.mul_left (Dvd.dvd.pow hpb two_ne_zero) 2
  have e : sigma 1 (b ^ 2) + 1 = (sigma 1 M + 1) + p * (X * sigma 1 M) := by rw [hG]; ring
  rw [e] at h2
  exact (Nat.dvd_add_left (dvd_mul_right p _)).mp h2
