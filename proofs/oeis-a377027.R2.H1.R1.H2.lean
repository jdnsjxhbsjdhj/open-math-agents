import OMAReductions.R_oeis_a377027_R2_H1_R1
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.MeanInequalities
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Log

/-!
Proof of `oeis-a377027.R2.H1.R1.H2`:
For any `d, C, k : ℕ`, there exists `N ≥ 2` such that the count of
`max (1 + k * (Nat.log 2 N + 1)) (C * (Nat.log 2 N + 1) ^ d)`-smooth integers in `[1, N]`
plus `(1 + k * (Nat.log 2 N + 1)) + 1`, multiplied by `Nat.log 2 N + 1`, is strictly less than `N`.

Uses Rankin's trick with `s = 1 - 1 / (2 * (d + 2))`:
1. Bounds the smooth-number count by `N ^ (1 - α) * ∏_{p ≤ B} ∑_{e < N} p ^ (-(1 - α) * e)` via a
   finite Euler product expansion over prime factorizations.
2. Bounds each Euler factor by `exp (3 * p ^ (-(1 - α)))` and the sum over `n ≤ B` by `B ^ α / α`
   (proved by induction on `B` using weighted AM-GM).
3. Evaluates at the explicit power of two `N = 2 ^ (4 * t * R)` where `R = 2 * (d + 2)` and
   `t = 36 * M * R ^ 3 + 4 * R + k + 10`, `M = C + k + 2`.
-/

namespace A377027R2H1R1H2

open Finset

/-- For `p ≥ 2` and `s ≥ 3/4`, a truncated Euler factor is at most `exp (3 * p ^ (-s))`. -/
private lemma euler_factor {p : ℕ} (hp : 2 ≤ p) {s : ℝ} (hs : 3 / 4 ≤ s) (n : ℕ) :
    ∑ e ∈ range n, ((p : ℝ) ^ (-s)) ^ e ≤ Real.exp (3 * (p : ℝ) ^ (-s)) := by
  have hp2 : (2 : ℝ) ≤ p := by exact_mod_cast hp
  have h : (p : ℝ) ^ (-s) ≤ 2 / 3 := by
    refine le_of_pow_le_pow_left₀ (n := 4) (by norm_num) (by norm_num) ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by linarith)]
    calc (p : ℝ) ^ (-s * (4 : ℕ)) ≤ (p : ℝ) ^ (-3 : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by linarith) (by push_cast; linarith)
      _ ≤ 2 ^ (-3 : ℝ) := Real.rpow_le_rpow_of_nonpos (by norm_num) hp2 (by norm_num)
      _ ≤ (2 / 3) ^ 4 := by norm_num
  have h0 : 0 ≤ (p : ℝ) ^ (-s) := by positivity
  refine le_of_mul_le_mul_right ?_ (by linarith : 0 < 1 - (p : ℝ) ^ (-s))
  rw [geom_sum_mul_neg]
  nlinarith [Real.add_one_le_exp (3 * (p : ℝ) ^ (-s)), pow_nonneg h0 n]

/-- `α * ∑_{n=1}^B n^{-(1-α)} ≤ B^α` for `0 < α < 1`, by induction using weighted AM-GM. -/
private lemma sum_rpow_le {α : ℝ} (hα0 : 0 < α) (hα1 : α < 1) :
    ∀ B : ℕ, α * ∑ n ∈ Icc 1 B, (n : ℝ) ^ (-(1 - α)) ≤ (B : ℝ) ^ α
  | 0 => by simp [Real.zero_rpow hα0.ne']
  | B + 1 => by
    have hx : (0 : ℝ) < B + 1 := by positivity
    have h := mul_le_mul_of_nonneg_right (Real.geom_mean_le_arith_mean2_weighted hα0.le
      (by linarith : 0 ≤ 1 - α) (Nat.cast_nonneg B) hx.le (by ring)) (Real.rpow_nonneg hx.le (α - 1))
    have h2 := Real.rpow_add_one hx.ne' (α - 1)
    have ih := sum_rpow_le hα0 hα1 B
    rw [mul_assoc, ← Real.rpow_add hx, sub_add_sub_cancel, sub_self, Real.rpow_zero, mul_one] at h
    rw [sub_add_cancel] at h2
    rw [neg_sub] at ih
    rw [sum_Icc_succ_top (by omega), mul_add, neg_sub]
    push_cast
    linarith

/-- Rankin's trick bound for `B`-smooth integers in `[1, N]`. -/
private lemma smooth_card_le (N B : ℕ) {α : ℝ} (hα0 : 0 < α) (hα1 : α ≤ 1 / 4) :
    (((Icc 1 N).filter fun m => ∀ p ∈ m.primeFactors, p ≤ B).card : ℝ) ≤
      (N : ℝ) ^ (1 - α) * Real.exp (3 * (B : ℝ) ^ α / α) := by
  set S := (Icc 1 N).filter fun m => ∀ p ∈ m.primeFactors, p ≤ B
  set s : ℝ := 1 - α
  set P := Ioc 1 B
  have hS : ∀ m ∈ S, 0 < m ∧ m ≤ N ∧ ∏ p ∈ P, p ^ m.factorization p = m := fun m hm => by
    simp only [S, mem_filter, mem_Icc] at hm
    refine ⟨hm.1.1, hm.1.2, (m.factorization.prod_of_support_subset (fun p hp => ?_) (· ^ ·)
      fun _ _ => pow_zero _).symm.trans (Nat.prod_factorization_pow_eq_self (by omega))⟩
    rw [Nat.support_factorization] at hp
    exact mem_Ioc.2 ⟨(Nat.prime_of_mem_primeFactors hp).one_lt, hm.2 p hp⟩
  calc (S.card : ℝ) = ∑ m ∈ S, 1 := by simp
    _ ≤ ∑ m ∈ S, (N : ℝ) ^ s * (m : ℝ) ^ (-s) := sum_le_sum fun m hm => by
        have hm0 : (0 : ℝ) < m := by exact_mod_cast (hS m hm).1
        rw [Real.rpow_neg hm0.le, ← div_eq_mul_inv, one_le_div (Real.rpow_pos_of_pos hm0 s)]
        exact Real.rpow_le_rpow hm0.le (by exact_mod_cast (hS m hm).2.1) (by linarith)
    _ = (N : ℝ) ^ s * ∑ m ∈ S, (m : ℝ) ^ (-s) := (mul_sum ..).symm
    _ ≤ (N : ℝ) ^ s * ∏ p ∈ P, ∑ e ∈ range N, ((p : ℝ) ^ (-s)) ^ e := by
        gcongr
        rw [prod_sum]
        let V : (∀ p ∈ P, ℕ) → ℕ := fun f => ∏ p ∈ P.attach, p.1 ^ f p.1 p.2
        refine le_trans (sum_le_sum_of_subset_of_nonneg (t := (P.pi fun _ => range N).image V)
          (fun m hm => mem_image.2 ⟨fun p _ => m.factorization p, mem_pi.2 fun p _ => mem_range.2
            ((Nat.factorization_lt p (hS m hm).1.ne').trans_le (hS m hm).2.1),
            by simp [V, (hS m hm).2.2]⟩) fun _ _ _ => by positivity)
          ((sum_image_le_of_nonneg fun _ _ => by positivity).trans_eq (sum_congr rfl fun f _ => ?_))
        simp only [V]
        push_cast
        rw [← Real.finsetProd_rpow _ _ fun _ _ => by positivity]
        exact prod_congr rfl fun p _ => (Real.rpow_pow_comm (by positivity) _ _).symm
    _ ≤ (N : ℝ) ^ s * Real.exp (3 * (B : ℝ) ^ α / α) := by
        gcongr
        refine le_trans (prod_le_prod (fun p _ => sum_nonneg fun e _ => by positivity)
          fun p hp => euler_factor (mem_Ioc.1 hp).1 (by linarith) N) ?_
        rw [← Real.exp_sum, Real.exp_le_exp, ← mul_sum, mul_div_assoc]
        gcongr
        rw [le_div_iff₀' hα0]
        exact le_trans (mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg Ioc_subset_Icc_self
          fun _ _ _ => by positivity) hα0.le) (sum_rpow_le hα0 (by linarith) B)

private lemma sq_lt_two_pow (n : ℕ) (h : 5 ≤ n) : n ^ 2 < 2 ^ n := by
  induction n, h using Nat.le_induction with
  | base => norm_num
  | succ n hn ih => rw [pow_succ 2 n]; nlinarith

/-- The final natural-number estimate. -/
private lemma final_arith {c k L t : ℕ} (hc : c * (2 ^ t * 2 ^ t) ≤ 2 ^ L) (hX : L + 1 < 2 ^ t)
    (hk : k + 2 < 2 ^ t) (hL : 3 * t + 1 ≤ L) : (c + (1 + k * (L + 1)) + 1) * (L + 1) < 2 ^ L := by
  have hP : 2 ^ t * 2 ^ t * 2 ^ t * 2 ≤ 2 ^ L := by
    rw [← pow_add, ← pow_add, ← pow_succ]
    exact Nat.pow_le_pow_right two_pos (by omega)
  nlinarith [Nat.mul_le_mul_left c hX.le, Nat.mul_le_mul_left (c * 2 ^ t) (by omega : 2 ≤ 2 ^ t),
    Nat.mul_lt_mul_of_lt_of_lt (Nat.mul_lt_mul_of_lt_of_lt hk hX) hX]

end A377027R2H1R1H2

theorem OMA.solution : OMA.R_oeis_a377027_R2_H1_R1.H2 := by
  intro d C k
  obtain ⟨R, hR⟩ : ∃ R, R = 2 * (d + 2) := ⟨_, rfl⟩
  obtain ⟨M, hM⟩ : ∃ M, M = C + k + 2 := ⟨_, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, t = 36 * M * R ^ 3 + 4 * R + k + 10 := ⟨_, rfl⟩
  obtain ⟨L, hL⟩ : ∃ L, L = 4 * t * R := ⟨_, rfl⟩
  have hL16 : 16 * t ≤ L := by nlinarith [Nat.mul_le_mul_left t (show 4 ≤ R by omega)]
  refine ⟨2 ^ L, Nat.le_self_pow (by omega) 2, ?_⟩
  rw [Nat.log_pow one_lt_two]
  set B := max (1 + k * (L + 1)) (C * (L + 1) ^ d)
  have hR0 : (0 : ℝ) < R := by norm_cast; omega
  set α : ℝ := (R : ℝ)⁻¹ with hα
  have hα0 : 0 < α := inv_pos.2 hR0
  have hα1 : α ≤ 1 / 4 := by rw [hα, one_div]; exact inv_anti₀ (by norm_num) (by norm_cast; omega)
  have hLM : L + 1 ≤ M * (L + 1) := Nat.le_mul_of_pos_left _ (by omega)
  have hZ : B ≤ (M * (L + 1)) ^ (d + 1) := by
    refine max_le ((by nlinarith [Nat.mul_le_mul_right (L + 1) (show k + 2 ≤ M by omega)] :
      1 + k * (L + 1) ≤ M * (L + 1)).trans (Nat.le_self_pow (by omega) _)) ?_
    rw [pow_succ']
    exact Nat.mul_le_mul (by nlinarith) (Nat.pow_le_pow_left hLM d)
  have hBα : (B : ℝ) ^ α ≤ √((M : ℝ) * (L + 1)) := by
    rw [Real.sqrt_eq_rpow]
    refine (Real.rpow_le_rpow (by positivity)
      (by exact_mod_cast hZ : (B : ℝ) ≤ ((M : ℝ) * (L + 1)) ^ (d + 1)) hα0.le).trans ?_
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    refine Real.rpow_le_rpow_of_exponent_le (by norm_cast; omega) ?_
    rw [hα, ← div_eq_mul_inv, div_le_iff₀ hR0]
    push_cast [hR]
    linarith
  have h3 : 3 * R * √((M : ℝ) * (L + 1)) ≤ t := by
    have hy := Real.sq_sqrt (by positivity : (0 : ℝ) ≤ M * (L + 1))
    have hLr : (L : ℝ) = 4 * t * R := by exact_mod_cast hL
    have htr : (36 * M * R ^ 3 + 1 : ℝ) ≤ t := by
      exact_mod_cast (show 36 * M * R ^ 3 + 1 ≤ t by omega)
    have hM0 : (0 : ℝ) < M := by norm_cast; omega
    refine le_of_mul_le_mul_left ?_ (mul_pos (mul_pos (by norm_num : (0 : ℝ) < 8) hR0) hM0)
    nlinarith [sq_nonneg (√((M : ℝ) * (L + 1)) - 12 * R ^ 2 * M),
      mul_le_mul_of_nonneg_left htr (by positivity : (0 : ℝ) ≤ 4 * R * M),
      mul_le_mul_of_nonneg_right (show (1 : ℝ) ≤ R by norm_cast; omega) hM0.le,
      congrArg ((M : ℝ) * ·) hLr]
  have hexp : Real.exp (3 * (B : ℝ) ^ α / α) ≤ 2 ^ t * 2 ^ t := by
    have : 3 * (B : ℝ) ^ α / α ≤ t := by
      rw [div_eq_mul_inv, show α⁻¹ = R by rw [hα, inv_inv]]
      nlinarith [mul_le_mul_of_nonneg_left hBα hR0.le]
    refine (Real.exp_le_exp.2 this).trans ?_
    rw [← Real.exp_one_pow, ← mul_pow]
    exact pow_le_pow_left₀ (Real.exp_pos 1).le (by linarith [Real.exp_one_lt_d9]) t
  have h16 : ((2 ^ L : ℕ) : ℝ) ^ α = 2 ^ t * 2 ^ t * (2 ^ t * 2 ^ t) := by
    rw [hα, hL, pow_mul, Nat.cast_pow, Real.pow_rpow_inv_natCast (by positivity) (by omega)]
    push_cast
    ring
  have hc : _ ≤ (2 : ℝ) ^ L := (mul_le_mul_of_nonneg_right
    ((A377027R2H1R1H2.smooth_card_le (2 ^ L) B hα0 hα1).trans
      (mul_le_mul_of_nonneg_left hexp (by positivity))) (by positivity : (0 : ℝ) ≤ 2 ^ t * 2 ^ t)).trans_eq
    (by rw [mul_assoc, ← h16, ← Real.rpow_add (by positivity)]; simp)
  exact A377027R2H1R1H2.final_arith (by exact_mod_cast hc)
    (by nlinarith [A377027R2H1R1H2.sq_lt_two_pow t (by omega), Nat.mul_le_mul_right t (show 4 * R + 1 ≤ t by omega),
      show 4 * R + 1 ≤ t by omega])
    ((show k + 2 ≤ t by omega).trans_lt Nat.lt_two_pow_self) (by omega)
