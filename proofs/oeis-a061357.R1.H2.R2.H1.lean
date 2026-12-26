import OMAReductions.R_oeis_a061357_R1_H2_R2
import Mathlib


-- Credit: @survexman
-- Chebyshev lower bound psi(N) >= A N - 5/2 log N - 3 (namespace Nagura) copied from the merged
-- proof proofs/oeis-a102237.R1.H2.lean (itself from proofs/OeisA110835.conjecture.R2.H1.lean by TheLittleOne1234).
-- Shortened: the bound is taken at multiples of 30, where Chebyshev's quotients are exact.

namespace OMA.A061357Cheb

open Real Finset ArithmeticFunction

/-- `T N = log N!`. -/
noncomputable def T (N : ℕ) : ℝ := Real.log N.factorial

/-- Chebyshev's identity: `log N! = ∑_{n ≤ N} Λ(n) ⌊N/n⌋`. -/
theorem T_eq (N : ℕ) : T N = ∑ n ∈ Ioc 0 N, Λ n * (N / n : ℕ) := by
  rw [← sum_Ioc_mul_zeta_eq_sum, vonMangoldt_mul_zeta]
  induction N with
  | zero => simp [T]
  | succ N ih =>
    rw [sum_Ioc_succ_top (by omega), ← ih, T, T, Nat.factorial_succ, Nat.cast_mul,
      log_mul (by positivity) (by positivity)]
    simp [add_comm]

theorem T_div (N d : ℕ) : T (N / d) = ∑ n ∈ Ioc 0 N, Λ n * (N / n / d : ℕ) := by
  have hc : ∀ n, N / d / n = N / n / d := fun n => by
    rw [Nat.div_div_eq_div_mul, Nat.div_div_eq_div_mul, mul_comm]
  rw [T_eq]
  simp_rw [hc]
  refine sum_subset (Ioc_subset_Ioc_right (Nat.div_le_self N d)) fun n h h' => ?_
  simp only [mem_Ioc] at h h'
  rw [← hc, Nat.div_eq_of_lt (by omega)]
  simp

/-- Chebyshev's combination is at most `ψ`. -/
theorem C_le (N : ℕ) : T N - T (N / 2) - T (N / 3) - T (N / 5) + T (N / 30) ≤ Chebyshev.psi N := by
  rw [T_eq, T_div, T_div, T_div, T_div, Chebyshev.psi, Nat.floor_natCast]
  simp only [← sum_sub_distrib, ← sum_add_distrib]
  gcongr with n
  generalize N / n = k
  have := (Nat.cast_le (α := ℝ)).2 (by omega : k + k / 30 ≤ 1 + k / 2 + k / 3 + k / 5)
  push_cast at this
  nlinarith [@vonMangoldt_nonneg n]

/-- `g y = y log y - y`. -/
noncomputable def g (y : ℝ) : ℝ := y * Real.log y - y

theorem log_le (y : ℝ) (hy : 0 < y) : Real.log y ≤ y / 256 + 4.6 := by
  have h := log_le_sub_one_of_pos (show 0 < y / 2 ^ 8 by positivity)
  rw [log_div hy.ne' (by norm_num), log_pow] at h
  norm_num at h
  linarith [log_two_lt_d9]

theorem T_ge (M : ℕ) (hM : M ≠ 0) : g M ≤ T M := by
  unfold g T
  linarith [Stirling.le_log_factorial_stirling hM, log_natCast_nonneg M,
    log_nonneg (by linarith [pi_gt_three] : (1 : ℝ) ≤ 2 * π)]

theorem T_le (M : ℕ) (hM : 0 < M) : T M ≤ g M + M / 512 + 4 := by
  rcases M with _ | k
  · omega
  have h := Stirling.log_stirlingSeq'_antitone (Nat.zero_le k)
  have := log_le (k + 1) (by positivity)
  have hk : (k + 1 : ℝ) ≠ 0 := by positivity
  simp [g, T, Stirling.log_stirlingSeq_formula, log_div, log_mul, log_sqrt, hk] at h ⊢
  linarith

/-- Chebyshev's constant `A = log(2^{1/2} 3^{1/3} 5^{1/5} / 30^{1/30}) ≈ 0.92129`. -/
noncomputable def A : ℝ := 7 / 15 * Real.log 2 + 3 / 10 * Real.log 3 + 1 / 6 * Real.log 5

theorem A_ge : (0.9 : ℝ) ≤ A := by
  have h : Real.log (2 ^ 25) ≤ Real.log (3 ^ 9 * 5 ^ 5) := log_le_log (by norm_num) (by norm_num)
  rw [log_mul (by norm_num) (by norm_num), log_pow, log_pow, log_pow] at h
  unfold A
  push_cast at h
  linarith [log_two_gt_d9]

theorem g_comb (N : ℝ) (hN : 0 < N) :
    g N - g (N / 2) - g (N / 3) - g (N / 5) + g (N / 30) = A * N := by
  have h30 : Real.log 30 = Real.log 2 + Real.log 3 + Real.log 5 := by
    rw [← log_mul, ← log_mul] <;> norm_num
  simp [g, A, log_div, hN.ne', h30]
  ring

/-- Chebyshev's lower bound at multiples of 30. -/
theorem psi_ge (m : ℕ) (hm : 0 < m) :
    A * (30 * m) - 31 * m / 512 - 12 ≤ Chebyshev.psi (30 * m : ℕ) := by
  have e := g_comb (30 * m : ℕ) (Nat.cast_pos.2 (by omega))
  have a1 := T_ge (30 * m) (by omega)
  have a2 := T_le (30 * m / 2) (by omega)
  have a3 := T_le (30 * m / 3) (by omega)
  have a5 := T_le (30 * m / 5) (by omega)
  have a30 := T_ge (30 * m / 30) (by omega)
  have := C_le (30 * m)
  rw [Nat.cast_div_charZero (by omega)] at a2 a3 a5 a30
  push_cast at *
  linarith

end OMA.A061357Cheb

open OMA.A061357Cheb Finset Real in
theorem OMA.solution : OMA.R_oeis_a061357_R1_H2_R2.H1 := by
  intro n hn S
  have hc : Nat.primeCounting (2 * n) ≤ 2 + #S := by
    rw [← Nat.primesLE_card_eq_primeCounting]
    refine (card_le_card ?_).trans ((card_union_le {2, n} (S.image (2 * · + 1))).trans
      (add_le_add card_le_two card_image_le))
    intro p hp
    obtain ⟨h, q⟩ := Nat.mem_primesBelow.1 hp
    obtain rfl | ⟨a, rfl⟩ := q.eq_two_or_odd'
    · simp
    · simp [S, q]
      omega
  have h7 : (1004 : ℝ) ≤ n := by exact_mod_cast hn
  have h1 := psi_ge (n / 15) (by omega)
  have h3 := Chebyshev.psi_mono (Nat.cast_le.2 (by omega : 30 * (n / 15) ≤ 2 * n))
  have h4 := Chebyshev.psi_le_primeCounting_mul_log (2 * n)
  have h5 := log_le (2 * n) (by linarith)
  have h6 := (Nat.cast_le (α := ℝ)).2 (by omega : 2 * n ≤ 30 * (n / 15) + 28)
  have h8 := mul_le_mul_of_nonneg_right A_ge (n / 15).cast_nonneg
  have h9 := mul_le_mul_of_nonneg_right ((Nat.cast_le (α := ℝ)).2 hc)
    (log_nonneg (by linarith) : 0 ≤ Real.log (2 * n))
  push_cast at *
  have key : 1.733 * (n : ℝ) ≤ #S * Real.log (2 * n) := by linarith
  nlinarith [mul_self_le_mul_self (by positivity) key]
