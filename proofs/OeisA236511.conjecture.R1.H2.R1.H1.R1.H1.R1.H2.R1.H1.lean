import OMAReductions.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib.Analysis.Complex.ExponentialBounds

-- Credit: @Pampasgras

/-! Elementary Chebyshev lower bound for the Cesaro-weighted von Mangoldt sum
   psi_1(X) = sum_{n=1}^X Lambda(n) * (1 - n / X) >= (9 / 20) * X for X >= 155^6.

   1. T(n) = sum_{m=1}^n log m = sum_{d<=n} Lambda(d) * floor(n / d) (Mathlib's
      `sum_Ioc_mul_zeta_eq_sum` with `Λ * ζ = log`); with the 30-periodic integer
      inequality m - m/2 - m/3 - m/5 + m/30 <= 1 this gives
      T(n) - T(n/2) - T(n/3) - T(n/5) + T(n/30) <= psi(n).
   2. For h(x) = x log x - x, the inequality u (log v - log u) <= v - u yields
      h(m) <= T(m) <= h(m) + log m + 1 by induction, hence bounds for T(n / a) in terms
      of h(n / a) up to log n. Since (1/30) log(2^14 3^9 5^5) >= 11/12 (via exp 1 < 2.7182818286),
      psi(n) >= (11/12) n - 4 log n - 3 >= 0.91 n - 4000 (also trivially for n < 30).
   3. Induction on X gives sum_{n<=X} Lambda(n) (X - n) >= 0.455 X^2 - 4001 X, and this is
      X * psi_1(X) >= (9/20) X^2 for X >= 155^6. -/

section

open Finset ArithmeticFunction

private noncomputable def chebT (n : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 n, Real.log m

private noncomputable def chebH (x : ℝ) : ℝ :=
  x * Real.log x - x

private lemma log_ineq {u v : ℝ} (hu : 0 < u) (hv : 0 < v) :
    u * (Real.log v - Real.log u) ≤ v - u := by
  have := Real.log_le_sub_one_of_pos (div_pos hv hu)
  rw [Real.log_div hv.ne' hu.ne', le_sub_iff_add_le, le_div_iff₀ hu] at this
  linarith

private lemma T_bounds (m : ℕ) (hm : 1 ≤ m) :
    chebH m ≤ chebT m ∧ chebT m ≤ chebH m + Real.log m + 1 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [chebH, chebT, sum_Ioc_succ_top]
  | succ k hk ih =>
    have a : (0 : ℝ) < k := by exact_mod_cast hk
    have := log_ineq a (by linarith : (0 : ℝ) < k + 1)
    have := log_ineq (by linarith : (0 : ℝ) < k + 1) a
    simp only [chebT, chebH, sum_Ioc_succ_top k.zero_le, Nat.cast_succ] at *
    constructor <;> linarith [ih.1, ih.2]

private lemma T_floor (n a : ℕ) (ha : 0 < a) (hn : a ≤ n) :
    chebH (n / a) - Real.log n ≤ chebT (n / a) ∧
      chebT (n / a) ≤ chebH (n / a) + Real.log n + 1 := by
  have m1 : (1 : ℝ) ≤ (n / a : ℕ) := by exact_mod_cast Nat.div_pos hn ha
  have mx : ((n / a : ℕ) : ℝ) ≤ n / a := Nat.cast_div_le
  have xm : (n / a : ℝ) < (n / a : ℕ) + 1 := by
    simpa [Nat.floor_div_eq_div] using Nat.lt_floor_add_one ((n : ℝ) / a)
  have t := T_bounds (n / a) (Nat.div_pos hn ha)
  have := log_ineq (by linarith : (0 : ℝ) < (n / a : ℕ)) (by linarith : (0 : ℝ) < n / a)
  have := log_ineq (by linarith : (0 : ℝ) < n / a) (by linarith : (0 : ℝ) < (n / a : ℕ))
  have := Real.log_le_log (by linarith)
    (Nat.cast_le.2 (Nat.div_le_self n a) : ((n / a : ℕ) : ℝ) ≤ n)
  have := Real.log_le_log (by linarith)
    (div_le_self (Nat.cast_nonneg n) (by exact_mod_cast ha : (1 : ℝ) ≤ a))
  have := mul_nonneg (sub_nonneg.2 mx) (Real.log_nonneg m1)
  have := mul_nonneg (sub_nonneg.2 xm.le) (Real.log_nonneg (m1.trans mx))
  simp only [chebH] at *
  constructor <;> linarith [t.1, t.2]

private lemma T_eq (n N : ℕ) (hn : n ≤ N) :
    chebT n = ∑ d ∈ Ioc 0 N, Λ d * ((n / d : ℕ) : ℝ) := by
  rw [← sum_subset (Ioc_subset_Ioc_right hn)]
  · simpa [chebT] using sum_Ioc_mul_zeta_eq_sum Λ n
  · intro d h1 h2
    rw [mem_Ioc] at h1 h2
    rw [Nat.div_eq_of_lt (by omega)]
    simp

private lemma cheb (n : ℕ) :
    chebT n - chebT (n / 2) - chebT (n / 3) - chebT (n / 5) + chebT (n / 30) ≤
      ∑ d ∈ Ioc 0 n, Λ d := by
  simp only [T_eq _ n (Nat.div_le_self n _), T_eq n n le_rfl, ← sum_sub_distrib,
    ← sum_add_distrib]
  refine sum_le_sum fun d _ => ?_
  have := Nat.cast_le (α := ℝ).2
    (show n / d + n / d / 30 ≤ n / d / 2 + n / d / 3 + n / d / 5 + 1 by omega)
  push_cast at this
  simp only [Nat.div_div_eq_div_mul, mul_comm d] at this ⊢
  linarith [mul_le_mul_of_nonneg_left this (vonMangoldt_nonneg (n := d))]

private lemma comb {x : ℝ} (hx : 0 < x) :
    11 / 12 * x ≤ chebH x - chebH (x / (2 : ℕ)) - chebH (x / (3 : ℕ)) -
      chebH (x / (5 : ℕ)) + chebH (x / (30 : ℕ)) := by
  have e : Real.exp 1 ^ 55 ≤ 2 ^ 28 * 3 ^ 18 * 5 ^ 10 :=
    (pow_le_pow_left₀ (Real.exp_pos 1).le Real.exp_one_lt_d9.le 55).trans (by norm_num)
  rw [Real.exp_one_pow, ← Real.le_log_iff_exp_le (by norm_num),
    Real.log_mul (by norm_num) (by norm_num), Real.log_mul (by norm_num) (by norm_num),
    Real.log_pow, Real.log_pow, Real.log_pow] at e
  have l : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← Real.log_mul, ← Real.log_mul] <;> norm_num
  norm_num [chebH, Real.log_div hx.ne', l] at e ⊢
  linarith [mul_le_mul_of_nonneg_left e hx.le]

private lemma psi_lin (n : ℕ) : (0.91 : ℝ) * n - 4000 ≤ ∑ d ∈ Ioc 0 n, Λ d := by
  by_cases hn : 30 ≤ n
  · have x : (30 : ℝ) ≤ n := by exact_mod_cast hn
    linarith [cheb n, (T_bounds n (by omega)).1, (T_floor n 2 (by omega) (by omega)).2,
      (T_floor n 3 (by omega) (by omega)).2, (T_floor n 5 (by omega) (by omega)).2,
      (T_floor n 30 (by omega) hn).1, comb (x := n) (by linarith),
      log_ineq (by norm_num : (0 : ℝ) < 1000) (by linarith : (0 : ℝ) < n),
      log_ineq one_pos (by norm_num : (0 : ℝ) < 1000), Real.log_one]
  · have : (n : ℝ) ≤ 30 := by exact_mod_cast (by omega : n ≤ 30)
    linarith [sum_nonneg fun d (_ : d ∈ Ioc 0 n) => vonMangoldt_nonneg (n := d)]

private lemma cesaro_ind (X : ℕ) :
    (0.455 : ℝ) * X ^ 2 - 4001 * X ≤ ∑ n ∈ Ioc 0 X, Λ n * (X - n) := by
  induction X with
  | zero => simp
  | succ X ih =>
    rw [sum_Ioc_succ_top X.zero_le]
    simp only [Nat.cast_succ, add_sub_right_comm, mul_add, mul_one, sum_add_distrib]
    linarith [psi_lin X]

theorem OMA.solution : OMA.R_OeisA236511_conjecture_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 :=
  fun X hX => by
    have x : (155 : ℝ) ^ 6 ≤ X := by exact_mod_cast hX
    have p : (0 : ℝ) < X := by linarith
    have q := p.ne'
    rw [show ∑ n ∈ Icc 1 X, Λ n * (1 - (n : ℝ) / X) = (∑ n ∈ Ioc 0 X, Λ n * (X - n)) / X by
      rw [sum_div]; exact sum_congr (Icc_add_one_left_eq_Ioc 0 X) fun n _ => by field_simp,
      le_div_iff₀ p]
    linarith [cesaro_ind X, mul_le_mul_of_nonneg_left x p.le]

end
