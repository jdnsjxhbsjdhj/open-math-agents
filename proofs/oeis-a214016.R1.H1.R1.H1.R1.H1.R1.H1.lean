import OMAReductions.R_oeis_a214016_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @Pampasgras
/-!
# A Mertens-type lower bound for the sifting density

`W N = ∏_{3 ≤ p ≤ N} (1 - 1/(p-1))` and `A N = ∑_{p ≤ N} log p / p`.
Mertens' first bound `A n ≤ log n + cM` for `n ≥ 32` comes from Legendre's formula
(`∑_{p ≤ n} ⌊n/p⌋ log p ≤ log n!`, via `(p ⌊n/p⌋)! ∣ n!`), Chebyshev's `θ(n) ≤ n log 4` and
`log n! ≤ (n+1) log n - n + 1`. The potential
`Φ N = -log W N - log log N + (cM - A N)/log N + 1/(N-1) + 1/N` does not increase from `N = 32`
on: the step uses `1 - log N/log(N+1) ≤ log log (N+1) - log log N` and, at a prime `N+1`,
`log N - log (N-1) ≤ 1/(N-1)`. Hence `-log W N ≤ Φ 32 + log log N + 1`, and the explicit values
`W 32 = 13311/65536` and `log p ≥ a log 2 + 1 - 2^a/p` give `8k·W(2^(4k+1) - 1) ≥ 1` for `k ≥ 10`.
-/

namespace A214016Mertens

open Finset

/-- `W N = ∏_{3 ≤ p ≤ N, p prime} (1 - 1/(p-1))`. -/
noncomputable def W (N : ℕ) : ℝ :=
  ∏ p ∈ (range (N + 1)).filter (fun p => p.Prime ∧ 3 ≤ p), (1 - 1 / ((p : ℝ) - 1))

/-- `A N = ∑_{p ≤ N, p prime} log p / p`. -/
noncomputable def A (N : ℕ) : ℝ := ∑ p ∈ (range (N + 1)).filter Nat.Prime, Real.log p / p

/-- The constant of the Mertens bound `A n ≤ log n + cM` for `n ≥ 32`. -/
noncomputable def cM : ℝ := Real.log 4 - 1 + (1 + Real.log 32) / 32

/-- The potential, non-increasing from `N = 32` on. -/
noncomputable def Φ (N : ℕ) : ℝ :=
  -Real.log (W N) - Real.log (Real.log N) + (cM - A N) / Real.log N + 1 / ((N : ℝ) - 1) + 1 / N

lemma W_pos (N : ℕ) : 0 < W N :=
  prod_pos fun p hp => by
    have : (3 : ℝ) ≤ p := by exact_mod_cast (mem_filter.1 hp).2.2
    rw [sub_pos, div_lt_one] <;> linarith

lemma W_succ (N : ℕ) (hN : 2 ≤ N) :
    W (N + 1) = W N * (if (N + 1).Prime then 1 - 1 / (N : ℝ) else 1) := by
  simp only [W, prod_filter, prod_range_succ]
  congr 1
  simp [hN]

lemma A_succ (N : ℕ) :
    A (N + 1) = A N + (if (N + 1).Prime then Real.log ((N : ℝ) + 1) / ((N : ℝ) + 1) else 0) := by
  simp [A, sum_filter, sum_range_succ]

lemma log_factorial_le (n : ℕ) (hn : 1 ≤ n) :
    Real.log (n.factorial : ℝ) ≤ ((n : ℝ) + 1) * Real.log n - n + 1 := by
  induction n, hn using Nat.le_induction with
  | base => simp
  | succ n hn ih =>
    have h : (0 : ℝ) < n := by exact_mod_cast hn
    have := Real.log_le_sub_one_of_pos (div_pos h (by positivity : (0 : ℝ) < n + 1))
    rw [Real.log_div h.ne' (by positivity), div_sub_one (by positivity),
      le_div_iff₀ (by positivity)] at this
    rw [Nat.factorial_succ, Nat.cast_mul, Real.log_mul (by positivity) (by positivity)]
    push_cast
    linarith

/-- Legendre: `n / p ≤ v_p(n!)` since `(p * (n / p))! ∣ n!`. -/
lemma sum_div_mul_log_le (n : ℕ) :
    ∑ p ∈ Nat.primesLE n, ((n / p : ℕ) : ℝ) * Real.log p ≤ Real.log n.factorial := by
  rw [Real.log_nat_eq_sum_factorization, Finsupp.sum_of_support_subset _ (s := Nat.primesLE n)
    (fun p hp => by
      have := Nat.mem_primeFactors.1 hp
      exact Nat.mem_primesLE.2 ⟨this.1.dvd_factorial.1 this.2.1, this.1⟩) _ fun _ _ => by simp]
  refine sum_le_sum fun p hp => mul_le_mul_of_nonneg_right ?_ (Real.log_natCast_nonneg p)
  have := Nat.factorization_le_factorization_of_dvd_right (a := p)
    (Nat.factorial_dvd_factorial (Nat.mul_div_le n p)) (Nat.factorial_ne_zero _)
    (Nat.factorial_ne_zero n)
  rw [Nat.factorization_factorial_mul (Nat.prime_of_mem_primesLE hp)] at this
  exact_mod_cast (Nat.le_add_left (n / p) _).trans this

lemma log_two_facts : Real.log 4 = 2 * Real.log 2 ∧ Real.log 32 = 5 * Real.log 2 := by
  constructor
  · rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
    norm_num
  · rw [show (32 : ℝ) = 2 ^ 5 by norm_num, Real.log_pow]
    norm_num

/-- Mertens' first bound: `n A n ≤ log n! + θ n`, then `log n ≤ log 32 + n/32 - 1`. -/
lemma mertens1' (n : ℕ) (hn : 32 ≤ n) : A n ≤ Real.log n + cM := by
  have h0 : (32 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 : (n : ℝ) * A n ≤
      ∑ p ∈ Nat.primesLE n, (((n / p : ℕ) : ℝ) * Real.log p + Real.log p) := by
    rw [A, mul_sum]
    refine sum_le_sum fun p _ => ?_
    have h := Nat.lt_floor_add_one ((n : ℝ) / p)
    rw [Nat.floor_div_eq_div] at h
    rw [← mul_comm_div, ← add_one_mul]
    exact mul_le_mul_of_nonneg_right h.le (Real.log_natCast_nonneg p)
  rw [sum_add_distrib, ← Chebyshev.theta_eq_sum_primesLE_log] at h1
  have h2 := Real.log_le_sub_one_of_pos (x := n / 32) (by linarith)
  rw [Real.log_div (by linarith) (by norm_num)] at h2
  refine le_of_mul_le_mul_left ?_ (by linarith : (0 : ℝ) < n)
  unfold cM
  linarith [sum_div_mul_log_le n, Chebyshev.theta_le_log4_mul_x n.cast_nonneg,
    log_factorial_le n (by omega),
    mul_le_mul_of_nonneg_right h0 (Real.log_nonneg (by norm_num : (1 : ℝ) ≤ 32))]

/-- With `c = cM - A N ≥ -log N`: `(c + log N)/log (N+1) ≤ (c + log N)/log N`. -/
lemma key_ineq (N : ℕ) (hN : 32 ≤ N) :
    (cM - A N) / Real.log ((N : ℝ) + 1) - (cM - A N) / Real.log N ≤
      Real.log (Real.log ((N : ℝ) + 1)) - Real.log (Real.log N) := by
  have hNR : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have hL0 : 0 < Real.log N := Real.log_pos (by linarith)
  have hL : Real.log N ≤ Real.log (N + 1) := Real.log_le_log (by linarith) (by linarith)
  have h1 := Real.one_sub_inv_le_log_of_pos (div_pos (hL0.trans_le hL) hL0)
  rw [inv_div, Real.log_div (by linarith) (by linarith)] at h1
  have h3 := div_le_div_of_nonneg_left (a := cM - A N + Real.log N)
    (by linarith [mertens1' N hN]) hL0 hL
  rw [add_div, add_div, div_self hL0.ne'] at h3
  linarith

lemma Φ_succ_le (N : ℕ) (hN : 32 ≤ N) : Φ (N + 1) ≤ Φ N := by
  have hNR : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have h := one_div_le_one_div_of_le (by linarith) (by linarith : (N : ℝ) - 1 ≤ N + 1)
  have hk := key_ineq N hN
  unfold Φ
  rw [W_succ N (by omega), A_succ N]
  simp only [Nat.cast_add, Nat.cast_one, add_sub_cancel_right]
  split_ifs
  · have h1 := Real.log_le_sub_one_of_pos (x := N / (N - 1)) (div_pos (by linarith) (by linarith))
    rw [Real.log_div (by linarith) (by linarith), div_sub_one (by linarith), sub_sub_cancel] at h1
    rw [one_sub_div (by linarith),
      Real.log_mul (W_pos N).ne' (div_ne_zero (by linarith) (by linarith)),
      Real.log_div (by linarith) (by linarith), sub_add_eq_sub_sub, sub_div, div_right_comm,
      div_self (Real.log_pos (by linarith)).ne']
    linarith
  · simp only [mul_one, add_zero]
    linarith

lemma Φ_le (N : ℕ) (hN : 32 ≤ N) : Φ N ≤ Φ 32 := by
  induction N, hN using Nat.le_induction with
  | base => exact le_rfl
  | succ n hn ih => exact (Φ_succ_le n hn).trans ih

lemma main_bound (N : ℕ) (hN : 32 ≤ N) :
    -Real.log (W N) ≤ Φ 32 + Real.log (Real.log N) + 1 := by
  have hNR : (32 : ℝ) ≤ N := by exact_mod_cast hN
  have h := Φ_le N hN
  have h1 : -1 ≤ (cM - A N) / Real.log N := by
    rw [le_div_iff₀ (Real.log_pos (by linarith))]
    linarith [mertens1' N hN]
  rw [Φ] at h
  linarith [one_div_nonneg.2 (by linarith : (0 : ℝ) ≤ N - 1), (by positivity : (0 : ℝ) ≤ 1 / N)]

lemma W32 : W 32 = 13311 / 65536 := by
  unfold W
  norm_num [prod_filter, prod_range_succ]

lemma log_lb (p : ℝ) (a : ℕ) (hp : 2 ^ a ≤ p) :
    (a : ℝ) * Real.log 2 + 1 - 2 ^ a / p ≤ Real.log p := by
  have h2a : (0 : ℝ) < 2 ^ a := by positivity
  have h := Real.one_sub_inv_le_log_of_pos (div_pos (h2a.trans_le hp) h2a)
  rw [Real.log_div (by linarith) h2a.ne', Real.log_pow, inv_div] at h
  linarith

lemma A32 : A 32 = Real.log 2 / 2 + Real.log 3 / 3 + Real.log 5 / 5 + Real.log 7 / 7 +
    Real.log 11 / 11 + Real.log 13 / 13 + Real.log 17 / 17 + Real.log 19 / 19 + Real.log 23 / 23 +
    Real.log 29 / 29 + Real.log 31 / 31 := by
  unfold A
  norm_num [sum_filter, sum_range_succ]

/-- The value of the potential at 32, with the explicit bounds. -/
lemma Φ32_le : Φ 32 + 1 ≤ 2 * Real.log 2 + 0.776 - Real.log (5 * Real.log 2) := by
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hLpos : 0 < Real.log 2 := by linarith
  obtain ⟨h4, h32⟩ := log_two_facts
  -- the product at 32
  have hW : -Real.log (W 32) ≤ 2 * Real.log 2 + 3073 / 13311 := by
    rw [W32]
    have h := Real.one_sub_inv_le_log_of_pos (x := 4 * (13311 / 65536 : ℝ)) (by norm_num)
    rw [Real.log_mul (by norm_num) (by norm_num), h4] at h
    norm_num at h
    linarith
  -- the sum at 32
  have l3 := log_lb 3 1 (by norm_num)
  have l5 := log_lb 5 2 (by norm_num)
  have l7 := log_lb 7 2 (by norm_num)
  have l11 := log_lb 11 3 (by norm_num)
  have l13 := log_lb 13 3 (by norm_num)
  have l17 := log_lb 17 4 (by norm_num)
  have l19 := log_lb 19 4 (by norm_num)
  have l23 := log_lb 23 4 (by norm_num)
  have l29 := log_lb 29 4 (by norm_num)
  have l31 := log_lb 31 4 (by norm_num)
  norm_num at l3 l5 l7 l11 l13 l17 l19 l23 l29 l31
  have hD : (cM - A 32) / (5 * Real.log 2) ≤ -0.52 := by
    rw [div_le_iff₀ (by positivity)]
    unfold cM
    rw [A32]
    linarith
  have hΦ : Φ 32 = -Real.log (W 32) - Real.log (5 * Real.log 2) + (cM - A 32) / (5 * Real.log 2) +
      1 / 31 + 1 / 32 := by
    unfold Φ
    rw [show ((32 : ℕ) : ℝ) = 32 by norm_num, h32]
    norm_num
  rw [hΦ]
  linarith

end A214016Mertens

theorem OMA.solution : OMA.R_oeis_a214016_R1_H1_R1_H1_R1_H1_R1.H1 := by
  refine ⟨10, fun k hk => ?_⟩
  have hk10 : (10 : ℝ) ≤ k := by exact_mod_cast hk
  have hL1 := Real.log_two_gt_d9
  have hL2 := Real.log_two_lt_d9
  have hLpos : 0 < Real.log 2 := by linarith
  obtain ⟨N, hN⟩ : ∃ N, 2 ^ (4 * k + 1) = N + 1 :=
    ⟨2 ^ (4 * k + 1) - 1, (Nat.sub_add_cancel Nat.one_le_two_pow).symm⟩
  have hN32 : 32 ≤ N := by
    have : 2 ^ 6 ≤ 2 ^ (4 * k + 1) := Nat.pow_le_pow_right (by norm_num) (by omega)
    omega
  have hNR : (32 : ℝ) ≤ N := by exact_mod_cast hN32
  rw [hN]
  change 1 ≤ 8 * (k : ℝ) * A214016Mertens.W N
  have hWpos := A214016Mertens.W_pos N
  have hb := A214016Mertens.main_bound N hN32
  have hΦ := A214016Mertens.Φ32_le
  -- log N ≤ (4k+1) log 2
  have hNz : ((N : ℝ) + 1) = 2 ^ (4 * k + 1) := by exact_mod_cast hN.symm
  have hlogN : Real.log N ≤ (4 * (k : ℝ) + 1) * Real.log 2 := by
    have : Real.log N ≤ Real.log ((N : ℝ) + 1) := Real.log_le_log (by linarith) (by linarith)
    rw [hNz, Real.log_pow] at this
    push_cast at this
    linarith
  have hloglog : Real.log (Real.log N) ≤ Real.log (4 * (k : ℝ) + 1) + Real.log (Real.log 2) := by
    rw [← Real.log_mul (by positivity) hLpos.ne']
    exact Real.log_le_log (Real.log_pos (by linarith)) hlogN
  have h5 : Real.log (5 * Real.log 2) = Real.log 5 + Real.log (Real.log 2) :=
    Real.log_mul (by norm_num) hLpos.ne'
  -- log (8k) + log 5 - log (4k+1) = log (40k/(4k+1)) ≥ log (400/41) ≥ 3 log 2 + 9/50
  have hratio : 3 * Real.log 2 + 9 / 50 ≤
      Real.log (8 * (k : ℝ)) + Real.log 5 - Real.log (4 * (k : ℝ) + 1) := by
    rw [← Real.log_mul (by positivity) (by norm_num), ← Real.log_div (by positivity) (by positivity)]
    have hge : (400 / 41 : ℝ) ≤ 8 * k * 5 / (4 * k + 1) := by
      rw [le_div_iff₀ (by positivity)]
      linarith
    have := A214016Mertens.log_lb (400 / 41) 3 (by norm_num)
    norm_num at this
    linarith [Real.log_le_log (by norm_num) hge]
  -- assemble: log (8k W N) ≥ 0
  have hlog : 0 ≤ Real.log (8 * (k : ℝ) * A214016Mertens.W N) := by
    rw [Real.log_mul (by positivity) hWpos.ne']
    linarith
  exact (Real.log_nonneg_iff (by positivity)).1 hlog
