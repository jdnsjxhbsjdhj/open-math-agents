import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Elementary multi-bucket CRT and quadratic-uniqueness sieve bound for smoothly-covered
non-squarefree intervals, proving H1 for all m >= 3 and 2^((3 * m - 1) * k) <= floor x.

For large scales k >= 2570 + 8 * m with H = 2^(k - 1) - 1, P0 = 20 * H, and
L = floor(log2 (floor x)) >= (3 * m - 1) * k:
- Primes p <= P0 cover at most 3 * H / 4 offsets in Icc 1 H.
- Partition primes p > P0 into m + 1 buckets:
  1. W_top = {p > 2^(m * k)}: handled by r = 1 double-counting with ZERO +1 error term.
  2. W_r = {max P0 B_r < p <= B_{r-1}} for r in 3..m, where B_r = 2^ceil(m * k / r):
     handled by r-tuple CRT double-counting (error exponent <= 5/2 * m * k <= (3*m - 1) * k).
  3. W_2a = {max P0 B_2 < p <= min (2^q) (2^(m*k))} where q = (L - m * k) / 2:
     handled by 2-tuple CRT double-counting (error 2^(m*k + 2*q) <= 2^L <= floor x).
  4. W_2b = {max P0 (2^q) < p <= 2^(m*k)}: partitioned into dyadic shells I_t = (Q_t, 2*Q_t]
     with geometric thresholds c_t = c / (8 * 2^(t / 2)). Inside each shell, pairs of
     distinct prime-square multiples satisfy a 5-line quadratic uniqueness lemma for q1 >= 2*H
     and a direct counting bound for q1 < 2*H, closing the entire range up to 2^((3*m-1)*k).
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open Filter Finset Classical
open scoped Topology BigOperators

/-- Number of integers in Icc 1 H whose shift by v is divisible by d > 0 is at most H / d + 1. -/
private lemma card_filter_dvd_add_le (v H d : ℕ) (_hd : 0 < d) :
    ((Icc 1 H).filter (fun j => d ∣ v + j)).card ≤ H / d + 1 := by
  set S := (Icc 1 H).filter (fun j => d ∣ v + j)
  by_cases hne : S.Nonempty
  · let j0 := S.min' hne
    have hj0_mem : j0 ∈ S := min'_mem S hne
    have hj0_dvd : d ∣ v + j0 := (mem_filter.mp hj0_mem).2
    have hcard : S.card ≤ (range (H / d + 1)).card := by
      refine card_le_card_of_injOn (fun j => (j - j0) / d) ?_ ?_
      · intro j hj
        have hj_le : j ≤ H := (mem_Icc.mp (mem_filter.mp hj).1).2
        have hsub : j - j0 ≤ H := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub))
      · intro j1 hj1 j2 hj2 heq
        dsimp only at heq
        have hj1_dvd : d ∣ v + j1 := (mem_filter.mp hj1).2
        have hj2_dvd : d ∣ v + j2 := (mem_filter.mp hj2).2
        have hle1 : j0 ≤ j1 := min'_le S j1 hj1
        have hle2 : j0 ≤ j2 := min'_le S j2 hj2
        have hd1 : d ∣ j1 - j0 := by
          have hsub : (v + j1) - (v + j0) = j1 - j0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hj1_dvd hj0_dvd
        have hd2 : d ∣ j2 - j0 := by
          have hsub : (v + j2) - (v + j0) = j2 - j0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub hj2_dvd hj0_dvd
        have h1 : j1 - j0 = d * ((j1 - j0) / d) := (Nat.mul_div_cancel' hd1).symm
        have h2 : j2 - j0 = d * ((j2 - j0) / d) := (Nat.mul_div_cancel' hd2).symm
        have hdiff : j1 - j0 = j2 - j0 := by rw [h1, h2, heq]
        omega
    simpa [card_range] using hcard
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

/-- Telescoping bound on the sum of 1/n^2 over Icc (P + 1) M for P >= 1. -/
private lemma sum_inv_sq_Icc_le (P M : ℕ) (hP : 1 ≤ P) :
    ∑ n ∈ Icc (P + 1) M, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / (P : ℚ) := by
  have htel : ∀ K : ℕ, P ≤ K →
      ∑ n ∈ Icc (P + 1) K, ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)) =
        1 / (P : ℚ) - 1 / (K : ℚ) := by
    intro K hK
    induction K with
    | zero => omega
    | succ k ih =>
      by_cases hk : P ≤ k
      · have hIcc : Icc (P + 1) (k + 1) = insert (k + 1) (Icc (P + 1) k) := by
          ext n
          simp only [mem_Icc, mem_insert]
          omega
        have hnot : k + 1 ∉ Icc (P + 1) k := by simp
        rw [hIcc, sum_insert hnot, ih hk]
        push_cast
        ring
      · have hkeq : k + 1 = P := by omega
        have hemp : Icc (P + 1) (k + 1) = ∅ := by
          ext n
          simp only [mem_Icc, notMem_empty, iff_false]
          omega
        rw [hemp, sum_empty, hkeq, sub_self]
  by_cases hPM : P ≤ M
  · have hterm : ∀ n ∈ Icc (P + 1) M,
        (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / ((n : ℚ) - 1) - 1 / (n : ℚ) := by
      intro n hn
      have hn2 : 2 ≤ n := by
        have := (mem_Icc.mp hn).1
        omega
      have hn_pos : (0 : ℚ) < (n : ℚ) := by positivity
      have hnm_pos : (0 : ℚ) < (n : ℚ) - 1 := by
        have : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn2
        linarith
      rw [div_sub_div _ _ hnm_pos.ne' hn_pos.ne',
        div_le_div_iff₀ (by positivity) (by positivity)]
      nlinarith
    calc
      ∑ n ∈ Icc (P + 1) M, (1 : ℚ) / (n : ℚ) ^ 2
          ≤ ∑ n ∈ Icc (P + 1) M, ((1 : ℚ) / ((n : ℚ) - 1) - 1 / (n : ℚ)) := sum_le_sum hterm
      _ = 1 / (P : ℚ) - 1 / (M : ℚ) := htel M hPM
      _ ≤ 1 / (P : ℚ) := by
        have hM_nonneg : (0 : ℚ) ≤ 1 / (M : ℚ) := by positivity
        linarith
  · have hemp : Icc (P + 1) M = ∅ := by
      ext n
      simp only [mem_Icc, notMem_empty, iff_false]
      omega
    rw [hemp, sum_empty]
    positivity

/-- Telescoping bound in R for the sum of 1/n^2 over Ioo P B when P >= 1. -/
private lemma sum_inv_sq_Ioo_real_le (P B : ℕ) (hP : 1 ≤ P) :
    ∑ n ∈ Ioo P B, (1 : ℝ) / (n : ℝ) ^ 2 ≤ 1 / (P : ℝ) := by
  have hsub : Ioo P B ⊆ Icc (P + 1) B := by
    intro n hn
    obtain ⟨h1, h2⟩ := mem_Ioo.mp hn
    exact mem_Icc.mpr ⟨by omega, by omega⟩
  have hq : ∑ n ∈ Ioo P B, (1 : ℚ) / (n : ℚ) ^ 2 ≤ 1 / (P : ℚ) := by
    calc
      ∑ n ∈ Ioo P B, (1 : ℚ) / (n : ℚ) ^ 2
          ≤ ∑ n ∈ Icc (P + 1) B, (1 : ℚ) / (n : ℚ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
      _ ≤ 1 / (P : ℚ) := sum_inv_sq_Icc_le P B hP
  have hqr : ((∑ n ∈ Ioo P B, (1 : ℚ) / (n : ℚ) ^ 2 : ℚ) : ℝ) ≤ ((1 / (P : ℚ) : ℚ) : ℝ) :=
    Rat.cast_le.mpr hq
  simpa using hqr

/-- Elementary prime reciprocal square sum bound: sum over primes <= R of 1/p^2 is at most 1/2. -/
private lemma sum_inv_sq_primes_le_half (R : ℕ) :
    ∑ p ∈ (Icc 1 R).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / 2 := by
  let S := (Icc 1 R).filter Nat.Prime
  have hsplit := sum_filter_add_sum_filter_not S (fun p => p ≤ 23)
    (fun p => (1 : ℚ) / (p : ℚ) ^ 2)
  have hsmall_sub : S.filter (fun p => p ≤ 23) ⊆ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
    have h23 : (Icc 1 23).filter Nat.Prime = ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ) := by
      decide
    rw [← h23]
    intro p hp
    have hpS := (mem_filter.mp hp).1
    have hp23 := (mem_filter.mp hp).2
    have hp1 := (mem_Icc.mp (mem_filter.mp hpS).1).1
    have hprime := (mem_filter.mp hpS).2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨hp1, hp23⟩, hprime⟩
  have hbig_sub : S.filter (fun p => ¬ p ≤ 23) ⊆ Icc 24 (max R 24) := by
    intro p hp
    have hpS := (mem_filter.mp hp).1
    have hpgt := (mem_filter.mp hp).2
    have hpR := (mem_Icc.mp (mem_filter.mp hpS).1).2
    exact mem_Icc.mpr ⟨by omega, le_trans hpR (le_max_left R 24)⟩
  have h1 : ∑ p ∈ S.filter (fun p => p ≤ 23), (1 : ℚ) / (p : ℚ) ^ 2 ≤
      ∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2 :=
    sum_le_sum_of_subset_of_nonneg hsmall_sub (fun _ _ _ => by positivity)
  have h2 : ∑ p ∈ S.filter (fun p => ¬ p ≤ 23), (1 : ℚ) / (p : ℚ) ^ 2 ≤ 1 / (23 : ℚ) := by
    calc
      ∑ p ∈ S.filter (fun p => ¬ p ≤ 23), (1 : ℚ) / (p : ℚ) ^ 2
          ≤ ∑ n ∈ Icc 24 (max R 24), (1 : ℚ) / (n : ℚ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hbig_sub (fun _ _ _ => by positivity)
      _ ≤ 1 / (23 : ℚ) := sum_inv_sq_Icc_le 23 (max R 24) (by decide)
  have hnum :
      (∑ p ∈ ({2, 3, 5, 7, 11, 13, 17, 19, 23} : Finset ℕ), (1 : ℚ) / (p : ℚ) ^ 2) +
        1 / (23 : ℚ) ≤ 1 / 2 := by
    norm_num
  linarith

/-- Chebyshev prime count bound on one dyadic block [2^j, 2^(j+1)) via primorial_le_four_pow. -/
private lemma prime_block_card (j : ℕ) :
    ((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card * j ≤ 4 * 2 ^ j := by
  let B := (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  calc
    2 ^ (B.card * j) = ∏ _p ∈ B, 2 ^ j := by rw [prod_const, ← pow_mul, mul_comm]
    _ ≤ ∏ p ∈ B, p := prod_le_prod (fun _ _ => Nat.zero_le _)
        (fun p hp => (mem_Ico.mp (mem_filter.mp hp).1).1)
    _ ≤ ∏ p ∈ (range (2 ^ (j + 1) + 1)).filter Nat.Prime, p := by
        refine prod_le_prod_of_subset_of_one_le' ?_ (fun p hp _ => (mem_filter.mp hp).2.one_le)
        intro p hp
        have hlt := (mem_Ico.mp (mem_filter.mp hp).1).2
        have hpr := (mem_filter.mp hp).2
        exact mem_filter.mpr ⟨mem_range.mpr (by omega), hpr⟩
    _ = primorial (2 ^ (j + 1)) := rfl
    _ ≤ 4 ^ (2 ^ (j + 1)) := primorial_le_four_pow _
    _ = 2 ^ (4 * 2 ^ j) := by
        rw [show (4 : ℕ) = 2 ^ 2 by decide, ← pow_mul, pow_succ 2 j]
        congr 1
        ring

/-- Inductive dyadic sum bound for Chebyshev prime blocks. -/
private lemma dyadic_sum_bound (J : ℕ) (hJ : 1 ≤ J) :
    ∑ j ∈ Icc 1 J, (4 * (2 : ℚ) ^ j) / (j : ℚ) ≤ 16 * (2 : ℚ) ^ J / (J : ℚ) := by
  induction J, hJ using Nat.le_induction with
  | base =>
    have hIcc : Icc 1 1 = {1} := by decide
    rw [hIcc, sum_singleton]
    norm_num
  | succ k hk ih =>
    have hIcc : Icc 1 (k + 1) = insert (k + 1) (Icc 1 k) := by
      ext n
      simp only [mem_Icc, mem_insert]
      omega
    have hnot : k + 1 ∉ Icc 1 k := by simp
    rw [hIcc, sum_insert hnot]
    by_cases hk1 : k = 1
    · subst hk1
      have h1 : Icc 1 1 = {1} := by decide
      rw [h1, sum_singleton]
      norm_num
    · have hk2 : 2 ≤ k := by omega
      have hstep :
          4 * (2 : ℚ) ^ (k + 1) / ((k + 1 : ℕ) : ℚ) + 16 * (2 : ℚ) ^ k / (k : ℚ) ≤
            16 * (2 : ℚ) ^ (k + 1) / ((k + 1 : ℕ) : ℚ) := by
        have hk_pos : (0 : ℚ) < (k : ℚ) := by positivity
        have hk1_pos : (0 : ℚ) < ((k + 1 : ℕ) : ℚ) := by positivity
        have h2k_pos : (0 : ℚ) < (2 : ℚ) ^ k := by positivity
        have hk2q : (2 : ℚ) ≤ (k : ℚ) := by exact_mod_cast hk2
        rw [pow_succ]
        have hdiff :
            16 * ((2 : ℚ) ^ k * 2) / ((k + 1 : ℕ) : ℚ) -
              (4 * ((2 : ℚ) ^ k * 2) / ((k + 1 : ℕ) : ℚ) + 16 * (2 : ℚ) ^ k / (k : ℚ)) =
            (2 : ℚ) ^ k * (8 * (k : ℚ) - 16) / ((k : ℚ) * ((k + 1 : ℕ) : ℚ)) := by
          push_cast
          field_simp
          ring
        have hnonneg :
            (0 : ℚ) ≤ (2 : ℚ) ^ k * (8 * (k : ℚ) - 16) / ((k : ℚ) * ((k + 1 : ℕ) : ℚ)) := by
          apply div_nonneg
          · exact mul_nonneg h2k_pos.le (by linarith)
          · positivity
        linarith
      linarith

/-- Chebyshev upper bound on pi(P0) for P0 >= 2. -/
private lemma prime_count_le (P₀ : ℕ) (hP₀ : 2 ≤ P₀) :
    ((Icc 1 P₀).filter Nat.Prime).card * Nat.log 2 P₀ ≤ 16 * P₀ := by
  let J := Nat.log 2 P₀
  have hJ1 : 1 ≤ J := Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hP₀)
  have hsub : (Icc 1 P₀).filter Nat.Prime ⊆
      (Icc 1 J).biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    have hp_le : p ≤ P₀ := (mem_Icc.mp (mem_filter.mp hp).1).2
    have hprime : p.Prime := (mem_filter.mp hp).2
    have hlog1 : 1 ≤ Nat.log 2 p :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hprime.two_le)
    have hlogJ : Nat.log 2 p ≤ J := Nat.log_mono_right hp_le
    refine mem_biUnion.mpr ⟨Nat.log 2 p, mem_Icc.mpr ⟨hlog1, hlogJ⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨Nat.pow_log_le_self 2 hprime.ne_zero,
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) p⟩, hprime⟩
  have hcard_nat : ((Icc 1 P₀).filter Nat.Prime).card ≤
      ∑ j ∈ Icc 1 J, ((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hcard_q : (((Icc 1 P₀).filter Nat.Prime).card : ℚ) ≤ 16 * (2 : ℚ) ^ J / (J : ℚ) := by
    calc
      (((Icc 1 P₀).filter Nat.Prime).card : ℚ)
          ≤ ∑ j ∈ Icc 1 J, (((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card : ℚ) := by
            exact_mod_cast hcard_nat
      _ ≤ ∑ j ∈ Icc 1 J, (4 * (2 : ℚ) ^ j) / (j : ℚ) := by
            apply sum_le_sum
            intro j hj
            have hj_pos : (0 : ℚ) < (j : ℚ) := by
              have : 1 ≤ j := (mem_Icc.mp hj).1
              positivity
            rw [le_div_iff₀ hj_pos]
            exact_mod_cast prime_block_card j
      _ ≤ 16 * (2 : ℚ) ^ J / (J : ℚ) := dyadic_sum_bound J hJ1
  have hJ_pos : (0 : ℚ) < (J : ℚ) := by positivity
  have hmul_q : (((Icc 1 P₀).filter Nat.Prime).card : ℚ) * (J : ℚ) ≤ 16 * (2 : ℚ) ^ J :=
    (le_div_iff₀ hJ_pos).mp hcard_q
  have hpow_le : (2 : ℚ) ^ J ≤ (P₀ : ℚ) := by
    exact_mod_cast Nat.pow_log_le_self 2 (by omega)
  have hfin_q : (((Icc 1 P₀).filter Nat.Prime).card : ℚ) * (J : ℚ) ≤ 16 * (P₀ : ℚ) :=
    hmul_q.trans (by linarith)
  exact_mod_cast hfin_q

/-- Elementary quadratic-vs-exponential inequality (j + 1)^2 <= 4 * 2^j for all j. -/
private lemma sq_succ_le_four_mul_pow2 : ∀ j : ℕ, (j + 1) ^ 2 ≤ 4 * 2 ^ j := by
  intro j
  induction j with
  | zero => norm_num
  | succ k ih =>
    by_cases hk : k < 3
    · interval_cases k <;> norm_num
    · have hk3 : 3 ≤ k := by omega
      have hstep : (k + 1 + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 := by nlinarith
      calc
        (k + 1 + 1) ^ 2 ≤ 2 * (k + 1) ^ 2 := hstep
        _ ≤ 2 * (4 * 2 ^ k) := Nat.mul_le_mul_left 2 ih
        _ = 4 * 2 ^ (k + 1) := by rw [pow_succ]; ring

/-- Any positive integer satisfying n < A * (log2 n + 1) with A >= 1 is below 16 * A^2. -/
private lemma smooth_lt_sixteen_sq {A n : ℕ} (hA : 1 ≤ A) (hn : 1 ≤ n)
    (h : n < A * (Nat.log 2 n + 1)) : n < 16 * A ^ 2 := by
  by_contra hle
  have hge : 16 * A ^ 2 ≤ n := Nat.le_of_not_lt hle
  let j := Nat.log 2 n
  have hlt_pow : n < 2 ^ (j + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) n
  have hpow_le : 2 ^ j ≤ n := Nat.pow_log_le_self 2 (by omega)
  have h8A : 8 * A ^ 2 ≤ 2 ^ j := by
    rw [pow_succ] at hlt_pow
    omega
  have hsq : 2 * (A * (j + 1)) ^ 2 ≤ n ^ 2 := by
    calc
      2 * (A * (j + 1)) ^ 2 = 2 * A ^ 2 * (j + 1) ^ 2 := by ring
      _ ≤ 2 * A ^ 2 * (4 * 2 ^ j) := Nat.mul_le_mul_left _ (sq_succ_le_four_mul_pow2 j)
      _ = (8 * A ^ 2) * 2 ^ j := by ring
      _ ≤ 2 ^ j * 2 ^ j := Nat.mul_le_mul_right _ h8A
      _ = (2 ^ j) ^ 2 := by ring
      _ ≤ n ^ 2 := Nat.pow_le_pow_left hpow_le 2
  have hle_sq : (A * (j + 1)) ^ 2 ≤ n ^ 2 := by omega
  have hle_lin : A * (j + 1) ≤ n := by nlinarith
  exact Nat.not_lt_of_ge hle_lin h

/-- Small-prime coverage bound: for log2 H >= 2568 and P0 = 20 * H, primes <= P0 cover <= 3*H/4. -/
private lemma small_prime_cover_le (v H : ℕ) (hlogH : 2568 ≤ Nat.log 2 H) :
    4 * ((Icc 1 H).filter (fun j => ∃ p : ℕ, p.Prime ∧ p ≤ 20 * H ∧ p ^ 2 ∣ v + j)).card ≤
      3 * H := by
  let P₀ := 20 * H
  let R := Nat.sqrt H
  let S := (Icc 1 H).filter (fun j => ∃ p : ℕ, p.Prime ∧ p ≤ P₀ ∧ p ^ 2 ∣ v + j)
  let S1 := ((Icc 1 R).filter Nat.Prime).biUnion
    (fun p => (Icc 1 H).filter (fun j => p ^ 2 ∣ v + j))
  let S2 := ((Icc (R + 1) P₀).filter Nat.Prime).biUnion
    (fun p => (Icc 1 H).filter (fun j => p ^ 2 ∣ v + j))
  have hH_pos : 0 < H := by
    by_contra h0
    have hHz : H = 0 := by omega
    rw [hHz, Nat.log_zero_right] at hlogH
    omega
  have hsub : S ⊆ S1 ∪ S2 := by
    intro j hj
    have hjIcc : j ∈ Icc 1 H := (mem_filter.mp hj).1
    obtain ⟨p, hp, hpP₀, hdvd⟩ := (mem_filter.mp hj).2
    by_cases hpR : p ≤ R
    · exact mem_union_left S2 (mem_biUnion.mpr ⟨p, mem_filter.mpr
        ⟨mem_Icc.mpr ⟨hp.one_le, hpR⟩, hp⟩, mem_filter.mpr ⟨hjIcc, hdvd⟩⟩)
    · exact mem_union_right S1 (mem_biUnion.mpr ⟨p, mem_filter.mpr
        ⟨mem_Icc.mpr ⟨by omega, hpP₀⟩, hp⟩, mem_filter.mpr ⟨hjIcc, hdvd⟩⟩)
  have hS_le : S.card ≤ S1.card + S2.card := (card_le_card hsub).trans (card_union_le S1 S2)
  have hH256 : 256 ≤ H := by
    calc
      256 = 2 ^ 8 := by decide
      _ ≤ 2 ^ Nat.log 2 H := Nat.pow_le_pow_right (by decide) (by omega)
      _ ≤ H := Nat.pow_log_le_self 2 hH_pos.ne'
  have h16R : 16 * R ≤ H := by
    have hRsq : R * R ≤ H := Nat.sqrt_le H
    have hsq : (16 * R) ^ 2 ≤ H ^ 2 := by nlinarith
    nlinarith
  have hS1_q : (S1.card : ℚ) ≤ (9 / 16 : ℚ) * (H : ℚ) := by
    have hbi : S1.card ≤ ∑ p ∈ (Icc 1 R).filter Nat.Prime,
        ((Icc 1 H).filter (fun j => p ^ 2 ∣ v + j)).card := card_biUnion_le
    have hbi2 : S1.card ≤ ∑ p ∈ (Icc 1 R).filter Nat.Prime, (H / p ^ 2 + 1) := by
      refine hbi.trans (sum_le_sum fun p hp => ?_)
      exact card_filter_dvd_add_le v H (p ^ 2) (pow_pos (mem_filter.mp hp).2.pos 2)
    have hcard_R : ((Icc 1 R).filter Nat.Prime).card ≤ R := by
      calc
        ((Icc 1 R).filter Nat.Prime).card ≤ (Icc 1 R).card := card_filter_le _ _
        _ = R := by simp
    have h16R_q : (R : ℚ) ≤ (1 / 16 : ℚ) * (H : ℚ) := by
      have : (16 : ℚ) * (R : ℚ) ≤ (H : ℚ) := by exact_mod_cast h16R
      linarith
    calc
      (S1.card : ℚ)
          ≤ ∑ p ∈ (Icc 1 R).filter Nat.Prime, ((H / p ^ 2 : ℕ) + (1 : ℚ)) := by
            exact_mod_cast hbi2
      _ ≤ ∑ p ∈ (Icc 1 R).filter Nat.Prime, ((H : ℚ) / (p : ℚ) ^ 2 + 1) := by
            apply sum_le_sum
            intro p hp
            have hdiv : ((H / p ^ 2 : ℕ) : ℚ) ≤ (H : ℚ) / (p : ℚ) ^ 2 := by
              have hp2 : (0 : ℚ) < (p : ℚ) ^ 2 := by
                have := (mem_filter.mp hp).2.pos
                positivity
              rw [le_div_iff₀ hp2]
              exact_mod_cast Nat.div_mul_le_self H (p ^ 2)
            linarith
      _ = (H : ℚ) * (∑ p ∈ (Icc 1 R).filter Nat.Prime, (1 : ℚ) / (p : ℚ) ^ 2) +
            (((Icc 1 R).filter Nat.Prime).card : ℚ) := by
            rw [sum_add_distrib, sum_const, nsmul_eq_mul, mul_one, mul_sum]
            congr 1
            apply sum_congr rfl
            intro p _
            ring
      _ ≤ (H : ℚ) * (1 / 2) + (R : ℚ) := by
            have h1 := mul_le_mul_of_nonneg_left (sum_inv_sq_primes_le_half R)
              (show (0 : ℚ) ≤ (H : ℚ) by positivity)
            have h2 : (((Icc 1 R).filter Nat.Prime).card : ℚ) ≤ (R : ℚ) := by
              exact_mod_cast hcard_R
            linarith
      _ ≤ (9 / 16 : ℚ) * (H : ℚ) := by linarith
  have hS2_nat : 8 * S2.card ≤ H := by
    have hbi : S2.card ≤ ∑ p ∈ (Icc (R + 1) P₀).filter Nat.Prime,
        ((Icc 1 H).filter (fun j => p ^ 2 ∣ v + j)).card := card_biUnion_le
    have hbi1 : S2.card ≤ ∑ _p ∈ (Icc (R + 1) P₀).filter Nat.Prime, 1 := by
      refine hbi.trans (sum_le_sum fun p hp => ?_)
      have hp_gt : R + 1 ≤ p := (mem_Icc.mp (mem_filter.mp hp).1).1
      have hH_lt : H < p ^ 2 := by
        have h1 : H < (R + 1) * (R + 1) := Nat.lt_succ_sqrt H
        have h2 : (R + 1) * (R + 1) ≤ p * p := Nat.mul_le_mul hp_gt hp_gt
        have h3 : p * p = p ^ 2 := by ring
        omega
      have hdiv0 : H / p ^ 2 = 0 := Nat.div_eq_of_lt hH_lt
      have hbd := card_filter_dvd_add_le v H (p ^ 2) (pow_pos (mem_filter.mp hp).2.pos 2)
      omega
    have hS2_pi : S2.card ≤ ((Icc 1 P₀).filter Nat.Prime).card := by
      have hsub2 : (Icc (R + 1) P₀).filter Nat.Prime ⊆ (Icc 1 P₀).filter Nat.Prime := by
        intro p hp
        have h1 := mem_Icc.mp (mem_filter.mp hp).1
        exact mem_filter.mpr ⟨mem_Icc.mpr ⟨by omega, h1.2⟩, (mem_filter.mp hp).2⟩
      calc
        S2.card ≤ ((Icc (R + 1) P₀).filter Nat.Prime).card := by simpa using hbi1
        _ ≤ ((Icc 1 P₀).filter Nat.Prime).card := card_le_card hsub2
    have hlog_ge : 2568 ≤ Nat.log 2 P₀ :=
      hlogH.trans (Nat.log_mono_right (by dsimp [P₀]; omega))
    have hP₀_2 : 2 ≤ P₀ := by dsimp [P₀]; omega
    have hcheb := prime_count_le P₀ hP₀_2
    have hmul : S2.card * 2560 ≤ 16 * P₀ := by
      calc
        S2.card * 2560 ≤ ((Icc 1 P₀).filter Nat.Prime).card * Nat.log 2 P₀ :=
          Nat.mul_le_mul hS2_pi (by omega)
        _ ≤ 16 * P₀ := hcheb
    dsimp [P₀] at hmul
    omega
  have h16S_q : (16 : ℚ) * (S.card : ℚ) ≤ (12 : ℚ) * (H : ℚ) := by
    have hS_q : (S.card : ℚ) ≤ (S1.card : ℚ) + (S2.card : ℚ) := by exact_mod_cast hS_le
    have hS2_q : (8 : ℚ) * (S2.card : ℚ) ≤ (H : ℚ) := by exact_mod_cast hS2_nat
    linarith
  have h4S_q : (4 : ℚ) * (S.card : ℚ) ≤ (3 : ℚ) * (H : ℚ) := by linarith
  exact_mod_cast h4S_q

/-- Cardinality of injective functions Fin r -> s equals s.card.descFactorial r. -/
private lemma card_filter_injective_piFinset {α : Type*} [DecidableEq α] :
    ∀ (r : ℕ) (s : Finset α),
      ((Fintype.piFinset (fun _ : Fin r => s)).filter Function.Injective).card =
        s.card.descFactorial r := by
  intro r
  induction r with
  | zero =>
    intro s
    have hcard : ((Fintype.piFinset (fun _ : Fin 0 => s)).filter Function.Injective).card = 1 := by
      have heq : (Fintype.piFinset (fun _ : Fin 0 => s)).filter Function.Injective =
          {Fin.elim0} := by
        ext f
        simp only [mem_filter, Fintype.mem_piFinset, mem_singleton]
        constructor
        · intro _
          ext i
          exact Fin.elim0 i
        · rintro rfl
          exact ⟨fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
      rw [heq, card_singleton]
    simpa using hcard
  | succ r ih =>
    intro s
    let LHS := (Fintype.piFinset (fun _ : Fin (r + 1) => s)).filter Function.Injective
    let RHS := s.sigma (fun x =>
      (Fintype.piFinset (fun _ : Fin r => s.erase x)).filter Function.Injective)
    have hbij : LHS.card = RHS.card := by
      refine card_bij (fun f _ => ⟨f 0, fun i : Fin r => f i.succ⟩) ?_ ?_ ?_
      · intro f hf
        have hf_pi : ∀ i : Fin (r + 1), f i ∈ s :=
          Fintype.mem_piFinset.mp (mem_filter.mp hf).1
        have hf_inj : Function.Injective f := (mem_filter.mp hf).2
        refine mem_sigma.mpr ⟨hf_pi 0, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩⟩
        · intro i
          refine mem_erase.mpr ⟨?_, hf_pi i.succ⟩
          intro heq
          have := hf_inj heq
          exact Fin.succ_ne_zero i this
        · intro i j hij
          exact Fin.succ_injective r (hf_inj hij)
      · intro f1 _ f2 _ heq
        have h0 : f1 0 = f2 0 := congrArg Sigma.fst heq
        have htail : (fun i : Fin r => f1 i.succ) = (fun i : Fin r => f2 i.succ) := by
          simpa using (Sigma.mk.inj_iff.mp heq).2
        ext i
        refine Fin.cases h0 (fun j => congrFun htail j) i
      · intro p hp
        rcases p with ⟨x, g⟩
        have hx : x ∈ s := (mem_sigma.mp hp).1
        have hg_mem := (mem_sigma.mp hp).2
        have hg_pi : ∀ i : Fin r, g i ∈ s.erase x :=
          Fintype.mem_piFinset.mp (mem_filter.mp hg_mem).1
        have hg_inj : Function.Injective g := (mem_filter.mp hg_mem).2
        refine ⟨Fin.cons x g, ?_, ?_⟩
        · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩
          · intro i
            refine Fin.cases hx (fun j => (mem_erase.mp (hg_pi j)).2) i
          · intro i j hij
            cases i using Fin.cases with
            | zero =>
              cases j using Fin.cases with
              | zero => rfl
              | succ j' =>
                exfalso
                exact (mem_erase.mp (hg_pi j')).1 (by simpa using hij.symm)
            | succ i' =>
              cases j using Fin.cases with
              | zero =>
                exfalso
                exact (mem_erase.mp (hg_pi i')).1 (by simpa using hij)
              | succ j' =>
                exact congrArg Fin.succ (hg_inj (by simpa using hij))
        · simp
    rw [hbij, card_sigma]
    have hsum : ∑ x ∈ s,
        ((Fintype.piFinset (fun _ : Fin r => s.erase x)).filter Function.Injective).card =
        ∑ _x ∈ s, (s.card - 1).descFactorial r := by
      apply sum_congr rfl
      intro x hx
      rw [ih (s.erase x), card_erase_of_mem hx]
    rw [hsum, sum_const, smul_eq_mul]
    cases hs : s.card with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_descFactorial_succ]
    | succ n =>
      simpa [Nat.succ_sub_one] using (Nat.succ_descFactorial_succ n r).symm

/-- Generalized falling factorial comparison: H <= K * c and K^2 * r <= H implies
    H.descFactorial r <= (K + 1)^r * c.descFactorial r and 0 < c.descFactorial r. -/
private lemma descFactorial_le_pow_mul (H c r K : ℕ) (hK : 1 ≤ K)
    (hKc : H ≤ K * c) (hbig : K ^ 2 * r ≤ H) :
    H.descFactorial r ≤ (K + 1) ^ r * c.descFactorial r ∧ 0 < c.descFactorial r := by
  have hKr_le_c : K * r ≤ c := by
    have h1 : K * (K * r) ≤ K * c := by
      calc
        K * (K * r) = K ^ 2 * r := by ring
        _ ≤ H := hbig
        _ ≤ K * c := hKc
    exact Nat.le_of_mul_le_mul_left h1 (by omega)
  have haux : ∀ t : ℕ, t ≤ r →
      H.descFactorial t ≤ (K + 1) ^ t * c.descFactorial t ∧ 0 < c.descFactorial t := by
    intro t
    induction t with
    | zero =>
      intro _
      simp
    | succ t ih =>
      intro htr
      obtain ⟨hle, hpos⟩ := ih (by omega)
      have hKt_le_c : K * t ≤ c := by
        calc
          K * t ≤ K * r := Nat.mul_le_mul_left K (by omega)
          _ ≤ c := hKr_le_c
      have hct_pos : 0 < c - t := by
        have ht_lt_c : t < c := by
          have : 1 * (t + 1) ≤ K * r := Nat.mul_le_mul hK (by omega)
          omega
        omega
      have hfactor : H - t ≤ (K + 1) * (c - t) := by
        have ht_le_c : t ≤ c := by omega
        have ht_le_H : t ≤ H := by
          have : 1 * r ≤ K ^ 2 * r := Nat.mul_le_mul_right r (Nat.one_le_pow 2 K hK)
          omega
        zify [ht_le_c, ht_le_H]
        nlinarith
      constructor
      · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
        calc
          (H - t) * H.descFactorial t
              ≤ ((K + 1) * (c - t)) * ((K + 1) ^ t * c.descFactorial t) :=
                Nat.mul_le_mul hfactor hle
          _ = (K + 1) ^ t * (K + 1) * ((c - t) * c.descFactorial t) := by ring
      · rw [Nat.descFactorial_succ]
        exact Nat.mul_pos hct_pos hpos
  exact haux r le_rfl

/-- Product of pairwise coprime natural numbers divides a common multiple. -/
private lemma nat_prod_dvd_of_pairwise_coprime {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (f : ι → ℕ) (d : ℕ)
    (hcop : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j))
    (hdvd : ∀ i ∈ s, f i ∣ d) :
    (∏ i ∈ s, f i) ∣ d := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [prod_insert ha]
    have hcop_s : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Nat.Coprime (f i) (f j) :=
      fun i hi j hj hij => hcop i (mem_insert_of_mem hi) j (mem_insert_of_mem hj) hij
    have hdvd_s : ∀ i ∈ s, f i ∣ d := fun i hi => hdvd i (mem_insert_of_mem hi)
    have hprod_dvd : (∏ i ∈ s, f i) ∣ d := ih hcop_s hdvd_s
    have hcop_a : Nat.Coprime (f a) (∏ i ∈ s, f i) := by
      refine Nat.Coprime.prod_right fun i hi => ?_
      exact hcop a (mem_insert_self a s) i (mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    exact hcop_a.mul_dvd_of_dvd_of_dvd (hdvd a (mem_insert_self a s)) hprod_dvd

/-- CRT fiber bound: elements v in range N solving simultaneous prime-square congruences. -/
private lemma crt_fiber_card_le {r N : ℕ} (j : Fin r → ℕ) (p : Fin r → ℕ)
    (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ((range N).filter (fun v => ∀ i : Fin r, (p i) ^ 2 ∣ v + j i)).card ≤
      N / (∏ i : Fin r, (p i) ^ 2) + 1 := by
  let M := ∏ i : Fin r, (p i) ^ 2
  have hMpos : 0 < M := prod_pos fun i _ => pow_pos (hprime i).pos 2
  set F := (range N).filter (fun v => ∀ i : Fin r, (p i) ^ 2 ∣ v + j i)
  by_cases hne : F.Nonempty
  · let v0 := F.min' hne
    have hv0_mem : v0 ∈ F := min'_mem F hne
    have hv0_dvd : ∀ i : Fin r, (p i) ^ 2 ∣ v0 + j i := (mem_filter.mp hv0_mem).2
    have hcard : F.card ≤ (range (N / M + 1)).card := by
      refine card_le_card_of_injOn (fun v => (v - v0) / M) ?_ ?_
      · intro v hv
        have hv_lt : v < N := mem_range.mp (mem_filter.mp hv).1
        have hsub : v - v0 ≤ N := by omega
        exact mem_range.mpr (Nat.lt_succ_of_le (Nat.div_le_div_right hsub))
      · intro v1 hv1 v2 hv2 heq
        dsimp only at heq
        have hle1 : v0 ≤ v1 := min'_le F v1 hv1
        have hle2 : v0 ≤ v2 := min'_le F v2 hv2
        have hv1_dvd : ∀ i : Fin r, (p i) ^ 2 ∣ v1 + j i := (mem_filter.mp hv1).2
        have hv2_dvd : ∀ i : Fin r, (p i) ^ 2 ∣ v2 + j i := (mem_filter.mp hv2).2
        have hcop : ∀ i ∈ (univ : Finset (Fin r)), ∀ l ∈ (univ : Finset (Fin r)),
            i ≠ l → Nat.Coprime ((p i) ^ 2) ((p l) ^ 2) := by
          intro i _ l _ hil
          exact ((Nat.coprime_primes (hprime i) (hprime l)).mpr (fun h => hil (hinj h))).pow 2 2
        have hM1 : M ∣ v1 - v0 := by
          refine nat_prod_dvd_of_pairwise_coprime univ (fun i => (p i) ^ 2) (v1 - v0) hcop ?_
          intro i _
          have hsub : (v1 + j i) - (v0 + j i) = v1 - v0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub (hv1_dvd i) (hv0_dvd i)
        have hM2 : M ∣ v2 - v0 := by
          refine nat_prod_dvd_of_pairwise_coprime univ (fun i => (p i) ^ 2) (v2 - v0) hcop ?_
          intro i _
          have hsub : (v2 + j i) - (v0 + j i) = v2 - v0 := by omega
          rw [← hsub]
          exact Nat.dvd_sub (hv2_dvd i) (hv0_dvd i)
        have h1 : v1 - v0 = M * ((v1 - v0) / M) := (Nat.mul_div_cancel' hM1).symm
        have h2 : v2 - v0 = M * ((v2 - v0) / M) := (Nat.mul_div_cancel' hM2).symm
        have hdiff : v1 - v0 = v2 - v0 := by rw [h1, h2, heq]
        omega
    simpa [card_range] using hcard
  · rw [not_nonempty_iff_eq_empty.mp hne, card_empty]
    exact Nat.zero_le _

/-- Abstract r-tuple double-counting CRT bound with general ratio K. -/
private lemma double_count_crt_bound (r N H P₀ B M c K : ℕ)
    (W S : Finset ℕ)
    (hK : 1 ≤ K)
    (hB_pos : 1 ≤ B)
    (hH_lt_P₀ : H < P₀)
    (hKc : H ≤ K * c)
    (hbig : K ^ 2 * r ≤ H)
    (hW_prime : ∀ p ∈ W, p.Prime ∧ P₀ < p)
    (hW_card : W.card ≤ M)
    (hW_inv : ∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (B : ℝ))
    (hS_sub : S ⊆ range N)
    (hSv_card : ∀ v ∈ S,
      c ≤ ((Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)).card) :
    (S.card : ℝ) ≤
      ((K + 1 : ℕ) : ℝ) ^ r * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) := by
  let Sv (v : ℕ) : Finset ℕ := (Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)
  let wit (v j : ℕ) : ℕ :=
    if h : ∃ p ∈ W, p ^ 2 ∣ v + j then Classical.choose h else 0
  have hwit_spec : ∀ v j, j ∈ Sv v → wit v j ∈ W ∧ (wit v j) ^ 2 ∣ v + j := by
    intro v j hj
    have hex : ∃ p ∈ W, p ^ 2 ∣ v + j := (mem_filter.mp hj).2
    simpa [wit, hex] using Classical.choose_spec hex
  have hwit_inj : ∀ v j1 j2, j1 ∈ Sv v → j2 ∈ Sv v → wit v j1 = wit v j2 → j1 = j2 := by
    intro v j1 j2 hj1 hj2 heq
    have h1 := hwit_spec v j1 hj1
    have h2 := hwit_spec v j2 hj2
    rw [heq] at h1
    set p := wit v j2
    have hp_gt : P₀ < p := (hW_prime p h2.1).2
    have hj1_Icc := mem_Icc.mp (mem_filter.mp hj1).1
    have hj2_Icc := mem_Icc.mp (mem_filter.mp hj2).1
    have hH_lt_p2 : H < p ^ 2 := by
      have hp_le_sq : p ≤ p ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : p ^ 2 ∣ j2 - j1 := by
        have hsub : (v + j2) - (v + j1) = j2 - j1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub h2.2 h1.2
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hdvd : p ^ 2 ∣ j1 - j2 := by
        have hsub : (v + j1) - (v + j2) = j1 - j2 := by omega
        rw [← hsub]
        exact Nat.dvd_sub h1.2 h2.2
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  let InjJ := (Fintype.piFinset (fun _ : Fin r => Icc 1 H)).filter Function.Injective
  let InjJv (v : ℕ) := (Fintype.piFinset (fun _ : Fin r => Sv v)).filter Function.Injective
  let InjW := (Fintype.piFinset (fun _ : Fin r => W)).filter Function.Injective
  let Fiber (j p : Fin r → ℕ) := (range N).filter (fun v => ∀ i : Fin r, (p i) ^ 2 ∣ v + j i)
  let LHS := S.sigma InjJv
  let RHS := InjJ.sigma (fun j => InjW.sigma (fun p => Fiber j p))
  have hcount : LHS.card ≤ RHS.card := by
    refine card_le_card_of_injOn (fun x => ⟨x.2, ⟨fun i => wit x.1 (x.2 i), x.1⟩⟩) ?_ ?_
    · rintro ⟨v, j⟩ hmem
      have hv : v ∈ S := (mem_sigma.mp hmem).1
      have hj_mem : j ∈ InjJv v := (mem_sigma.mp hmem).2
      have hj_pi : ∀ i : Fin r, j i ∈ Sv v :=
        Fintype.mem_piFinset.mp (mem_filter.mp hj_mem).1
      have hj_inj : Function.Injective j := (mem_filter.mp hj_mem).2
      refine mem_sigma.mpr ⟨?_, mem_sigma.mpr ⟨?_, ?_⟩⟩
      · exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
          (fun i => (mem_filter.mp (hj_pi i)).1), hj_inj⟩
      · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
          (fun i => (hwit_spec v (j i) (hj_pi i)).1), ?_⟩
        intro i1 i2 heq
        exact hj_inj (hwit_inj v (j i1) (j i2) (hj_pi i1) (hj_pi i2) heq)
      · exact mem_filter.mpr ⟨hS_sub hv, fun i => (hwit_spec v (j i) (hj_pi i)).2⟩
    · rintro ⟨v1, j1⟩ _ ⟨v2, j2⟩ _ heq
      have hj : j1 = j2 := congrArg Sigma.fst heq
      have hv : v1 = v2 := congrArg (fun z => z.2.2) heq
      cases hj
      cases hv
      rfl
  have hLHS_lb : S.card * c.descFactorial r ≤ LHS.card := by
    rw [card_sigma]
    calc
      S.card * c.descFactorial r = ∑ _v ∈ S, c.descFactorial r := by
        rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ S, (InjJv v).card := by
        apply sum_le_sum
        intro v hv
        rw [card_filter_injective_piFinset r (Sv v)]
        exact Nat.descFactorial_le r (hSv_card v hv)
  have hRHS_ub : (RHS.card : ℝ) ≤
      (H.descFactorial r : ℝ) * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) := by
    have hsigma : RHS.card = ∑ j ∈ InjJ, ∑ p ∈ InjW, (Fiber j p).card := by
      simp only [RHS, card_sigma]
    have hInjJ_card : InjJ.card = H.descFactorial r := by
      rw [card_filter_injective_piFinset r (Icc 1 H), Nat.card_Icc]
      simp
    have hinner : ∀ j ∈ InjJ,
        (∑ p ∈ InjW, ((Fiber j p).card : ℝ)) ≤
          (N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r := by
      intro j _
      have hterm : ∀ p ∈ InjW,
          ((Fiber j p).card : ℝ) ≤
            (N : ℝ) * (∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) + 1 := by
        intro p hp
        have hp_pi : ∀ i : Fin r, p i ∈ W :=
          Fintype.mem_piFinset.mp (mem_filter.mp hp).1
        have hp_inj : Function.Injective p := (mem_filter.mp hp).2
        have hp_prime : ∀ i : Fin r, (p i).Prime :=
          fun i => (hW_prime (p i) (hp_pi i)).1
        have hcrt := crt_fiber_card_le (N := N) j p hp_prime hp_inj
        have hcrt_r : ((Fiber j p).card : ℝ) ≤
            ((N / (∏ i : Fin r, (p i) ^ 2) : ℕ) : ℝ) + 1 := by
          exact_mod_cast hcrt
        have hM_pos : (0 : ℝ) < (∏ i : Fin r, ((p i : ℝ) ^ 2)) :=
          prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hp_prime i).pos) 2
        have hdiv_le : ((N / (∏ i : Fin r, (p i) ^ 2) : ℕ) : ℝ) ≤
            (N : ℝ) / (∏ i : Fin r, ((p i : ℝ) ^ 2)) := by
          rw [le_div_iff₀ hM_pos]
          have h1 : (N / (∏ i : Fin r, (p i) ^ 2)) * (∏ i : Fin r, (p i) ^ 2) ≤ N :=
            Nat.div_mul_le_self N _
          exact_mod_cast h1
        have hprod_eq : (N : ℝ) / (∏ i : Fin r, ((p i : ℝ) ^ 2)) =
            (N : ℝ) * (∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) := by
          rw [div_eq_mul_inv, ← prod_inv_distrib]
          congr 1
          apply prod_congr rfl
          intro i _
          ring
        linarith
      calc
        ∑ p ∈ InjW, ((Fiber j p).card : ℝ)
            ≤ ∑ p ∈ InjW, ((N : ℝ) * (∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) + 1) :=
              sum_le_sum hterm
        _ = (N : ℝ) * (∑ p ∈ InjW, ∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) + (InjW.card : ℝ) := by
              rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (N : ℝ) * (∑ p ∈ Fintype.piFinset (fun _ : Fin r => W),
              ∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) +
              ((Fintype.piFinset (fun _ : Fin r => W)).card : ℝ) := by
              have h1 : (∑ p ∈ InjW, ∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2) ≤
                  ∑ p ∈ Fintype.piFinset (fun _ : Fin r => W),
                    ∏ i : Fin r, (1 : ℝ) / (p i : ℝ) ^ 2 :=
                sum_le_sum_of_subset_of_nonneg
                  (filter_subset Function.Injective (Fintype.piFinset (fun _ : Fin r => W)))
                  (fun p _ _ => prod_nonneg fun i _ => by positivity)
              have h2 : (InjW.card : ℝ) ≤ ((Fintype.piFinset (fun _ : Fin r => W)).card : ℝ) :=
                Nat.cast_le.mpr (card_filter_le _ _)
              have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
              linarith
        _ = (N : ℝ) * (∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2) ^ r + (W.card : ℝ) ^ r := by
              have hsp := Finset.sum_pow' (s := W) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) (n := r)
              rw [← hsp, Fintype.card_piFinset_const, Nat.cast_pow]
        _ ≤ (N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r := by
              have h1 : (∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2) ^ r ≤ (1 / (B : ℝ)) ^ r :=
                pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hW_inv r
              have h2 : (W.card : ℝ) ^ r ≤ (M : ℝ) ^ r :=
                pow_le_pow_left₀ (Nat.cast_nonneg W.card) (Nat.cast_le.mpr hW_card) r
              have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
              linarith
    rw [hsigma, Nat.cast_sum]
    calc
      ∑ j ∈ InjJ, ((∑ p ∈ InjW, (Fiber j p).card : ℕ) : ℝ)
          = ∑ j ∈ InjJ, ∑ p ∈ InjW, ((Fiber j p).card : ℝ) := by
            apply sum_congr rfl
            intro j _
            rw [Nat.cast_sum]
      _ ≤ ∑ _j ∈ InjJ, ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) :=
            sum_le_sum hinner
      _ = (InjJ.card : ℝ) * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) := by
            rw [sum_const, nsmul_eq_mul]
      _ = (H.descFactorial r : ℝ) * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) := by
            rw [hInjJ_card]
  obtain ⟨hdesc_le, hc_pos⟩ := descFactorial_le_pow_mul H c r K hK hKc hbig
  have hc_pos_r : (0 : ℝ) < (c.descFactorial r : ℝ) := Nat.cast_pos.mpr hc_pos
  have h1 : (S.card : ℝ) * (c.descFactorial r : ℝ) ≤ (RHS.card : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (hLHS_lb.trans hcount)
  have h2 : (H.descFactorial r : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ r * (c.descFactorial r : ℝ) := by
    have h2' := Nat.cast_le (α := ℝ).mpr hdesc_le
    simpa only [Nat.cast_mul, Nat.cast_pow] using h2'
  have hnn : (0 : ℝ) ≤ (N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r := by positivity
  have h3 : (S.card : ℝ) * (c.descFactorial r : ℝ) ≤
      (((K + 1 : ℕ) : ℝ) ^ r * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r)) *
        (c.descFactorial r : ℝ) := by
    calc
      (S.card : ℝ) * (c.descFactorial r : ℝ)
          ≤ (H.descFactorial r : ℝ) *
              ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) := h1.trans hRHS_ub
      _ ≤ (((K + 1 : ℕ) : ℝ) ^ r * (c.descFactorial r : ℝ)) *
              ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_right h2 hnn
      _ = (((K + 1 : ℕ) : ℝ) ^ r * ((N : ℝ) * (1 / (B : ℝ)) ^ r + (M : ℝ) ^ r)) *
            (c.descFactorial r : ℝ) := by ring
  exact le_of_mul_le_mul_right h3 hc_pos_r

/-- Zero-error r = 1 double-counting bound for primes p > B. -/
private lemma top_bucket_bound (N H B c K : ℕ)
    (W S : Finset ℕ)
    (hB_pos : 1 ≤ B)
    (hc_pos : 0 < c)
    (hKc : H ≤ K * c)
    (hW_pos : ∀ p ∈ W, 0 < p)
    (hW_inv : ∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (B : ℝ))
    (hS_sub : S ⊆ range N)
    (hSv_card : ∀ v ∈ S,
      c ≤ ((Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)).card) :
    (S.card : ℝ) ≤ (K : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ) := by
  let Sv (v : ℕ) : Finset ℕ := (Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)
  let wit (v j : ℕ) : ℕ :=
    if h : ∃ p ∈ W, p ^ 2 ∣ v + j then Classical.choose h else 0
  have hwit_spec : ∀ v j, j ∈ Sv v → wit v j ∈ W ∧ (wit v j) ^ 2 ∣ v + j := by
    intro v j hj
    have hex : ∃ p ∈ W, p ^ 2 ∣ v + j := (mem_filter.mp hj).2
    simpa [wit, hex] using Classical.choose_spec hex
  let Fiber (j p : ℕ) := (range N).filter (fun v => p ^ 2 ∣ v + j)
  let LHS := S.sigma Sv
  let RHS := (Icc 1 H).sigma (fun j => W.sigma (fun p => Fiber j p))
  have hcount : LHS.card ≤ RHS.card := by
    refine card_le_card_of_injOn (fun x => ⟨x.2, ⟨wit x.1 x.2, x.1⟩⟩) ?_ ?_
    · rintro ⟨v, j⟩ hmem
      have hv : v ∈ S := (mem_sigma.mp hmem).1
      have hj : j ∈ Sv v := (mem_sigma.mp hmem).2
      have hspec := hwit_spec v j hj
      refine mem_sigma.mpr ⟨(mem_filter.mp hj).1, mem_sigma.mpr ⟨hspec.1, ?_⟩⟩
      exact mem_filter.mpr ⟨hS_sub hv, hspec.2⟩
    · rintro ⟨v1, j1⟩ _ ⟨v2, j2⟩ _ heq
      have hj : j1 = j2 := congrArg Sigma.fst heq
      have hv : v1 = v2 := congrArg (fun z => z.2.2) heq
      cases hj
      cases hv
      rfl
  have hLHS : S.card * c ≤ LHS.card := by
    rw [card_sigma]
    calc
      S.card * c = ∑ _v ∈ S, c := by rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ S, (Sv v).card := sum_le_sum hSv_card
  have hfiber_le : ∀ j ∈ Icc 1 H, ∀ p ∈ W, (Fiber j p).card ≤ (N + H) / p ^ 2 := by
    intro j hj p hp
    have hj_pos : 1 ≤ j := (mem_Icc.mp hj).1
    have hj_le : j ≤ H := (mem_Icc.mp hj).2
    have hp2_pos : 0 < p ^ 2 := pow_pos (hW_pos p hp) 2
    have hcard : (Fiber j p).card ≤ (range ((N + H) / p ^ 2)).card := by
      refine card_le_card_of_injOn (fun v => (v + j) / p ^ 2 - 1) ?_ ?_
      · intro v hv
        have hv_lt : v < N := mem_range.mp (mem_filter.mp hv).1
        have hdvd : p ^ 2 ∣ v + j := (mem_filter.mp hv).2
        have hq_pos : 1 ≤ (v + j) / p ^ 2 := by
          have : 0 < (v + j) / p ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd) hp2_pos
          omega
        have hq_le : (v + j) / p ^ 2 ≤ (N + H) / p ^ 2 :=
          Nat.div_le_div_right (by omega)
        exact mem_range.mpr (by dsimp only; omega)
      · intro v1 hv1 v2 hv2 heq
        dsimp only at heq
        have hdvd1 : p ^ 2 ∣ v1 + j := (mem_filter.mp hv1).2
        have hdvd2 : p ^ 2 ∣ v2 + j := (mem_filter.mp hv2).2
        have hq1_pos : 1 ≤ (v1 + j) / p ^ 2 := by
          have : 0 < (v1 + j) / p ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd1) hp2_pos
          omega
        have hq2_pos : 1 ≤ (v2 + j) / p ^ 2 := by
          have : 0 < (v2 + j) / p ^ 2 := Nat.div_pos (Nat.le_of_dvd (by omega) hdvd2) hp2_pos
          omega
        have hq_eq : (v1 + j) / p ^ 2 = (v2 + j) / p ^ 2 := by omega
        have h1 : v1 + j = p ^ 2 * ((v1 + j) / p ^ 2) := (Nat.mul_div_cancel' hdvd1).symm
        have h2 : v2 + j = p ^ 2 * ((v2 + j) / p ^ 2) := (Nat.mul_div_cancel' hdvd2).symm
        rw [hq_eq] at h1
        omega
    simpa [card_range] using hcard
  have hRHS_r : (RHS.card : ℝ) ≤ (H : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ) := by
    have hsigma : RHS.card = ∑ j ∈ Icc 1 H, ∑ p ∈ W, (Fiber j p).card := by
      simp only [RHS, card_sigma]
    have hinner : ∀ j ∈ Icc 1 H,
        (∑ p ∈ W, ((Fiber j p).card : ℝ)) ≤ ((N + H : ℕ) : ℝ) / (B : ℝ) := by
      intro j hj
      calc
        ∑ p ∈ W, ((Fiber j p).card : ℝ)
            ≤ ∑ p ∈ W, (((N + H) / p ^ 2 : ℕ) : ℝ) := by
              apply sum_le_sum
              intro p hp
              exact_mod_cast hfiber_le j hj p hp
        _ ≤ ∑ p ∈ W, ((N + H : ℕ) : ℝ) * ((1 : ℝ) / (p : ℝ) ^ 2) := by
              apply sum_le_sum
              intro p hp
              have hp2 : (0 : ℝ) < (p : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr (hW_pos p hp)) 2
              have hdiv : (((N + H) / p ^ 2 : ℕ) : ℝ) ≤ ((N + H : ℕ) : ℝ) / (p : ℝ) ^ 2 := by
                rw [le_div_iff₀ hp2]
                exact_mod_cast Nat.div_mul_le_self (N + H) (p ^ 2)
              simpa [div_eq_mul_inv] using hdiv
        _ = ((N + H : ℕ) : ℝ) * ∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2 := by rw [← mul_sum]
        _ ≤ ((N + H : ℕ) : ℝ) * (1 / (B : ℝ)) :=
              mul_le_mul_of_nonneg_left hW_inv (Nat.cast_nonneg _)
        _ = ((N + H : ℕ) : ℝ) / (B : ℝ) := by ring
    rw [hsigma, Nat.cast_sum]
    calc
      ∑ j ∈ Icc 1 H, ((∑ p ∈ W, (Fiber j p).card : ℕ) : ℝ)
          = ∑ j ∈ Icc 1 H, ∑ p ∈ W, ((Fiber j p).card : ℝ) := by
            apply sum_congr rfl
            intro j _
            rw [Nat.cast_sum]
      _ ≤ ∑ _j ∈ Icc 1 H, (((N + H : ℕ) : ℝ) / (B : ℝ)) := sum_le_sum hinner
      _ = ((Icc 1 H).card : ℝ) * (((N + H : ℕ) : ℝ) / (B : ℝ)) := by
            rw [sum_const, nsmul_eq_mul]
      _ = (H : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ) := by
            rw [Nat.card_Icc]
            simp [mul_div_assoc]
  have h1 : (S.card : ℝ) * (c : ℝ) ≤ (H : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ) := by
    have hnat : (S.card : ℝ) * (c : ℝ) ≤ (RHS.card : ℝ) := by
      rw [← Nat.cast_mul]
      exact Nat.cast_le.mpr (hLHS.trans hcount)
    exact hnat.trans hRHS_r
  have hH_le : (H : ℝ) ≤ (K : ℝ) * (c : ℝ) := by exact_mod_cast hKc
  have hnn : (0 : ℝ) ≤ ((N + H : ℕ) : ℝ) / (B : ℝ) := by positivity
  have hc_pos_r : (0 : ℝ) < (c : ℝ) := Nat.cast_pos.mpr hc_pos
  have h2 : (S.card : ℝ) * (c : ℝ) ≤
      ((K : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ)) * (c : ℝ) := by
    calc
      (S.card : ℝ) * (c : ℝ)
          ≤ (H : ℝ) * (((N + H : ℕ) : ℝ) / (B : ℝ)) := by simpa [mul_div_assoc] using h1
      _ ≤ ((K : ℝ) * (c : ℝ)) * (((N + H : ℕ) : ℝ) / (B : ℝ)) :=
            mul_le_mul_of_nonneg_right hH_le hnn
      _ = ((K : ℝ) * ((N + H : ℕ) : ℝ) / (B : ℝ)) * (c : ℝ) := by ring
  exact le_of_mul_le_mul_right h2 hc_pos_r

/-- Number of strictly ordered pairs in s x s equals s.card * (s.card - 1) / 2 (in doubled form). -/
private lemma two_mul_card_lt_pairs (s : Finset ℕ) :
    2 * ((s ×ˢ s).filter (fun p => p.1 < p.2)).card = s.card * (s.card - 1) := by
  let A := (s ×ˢ s).filter (fun p => p.1 < p.2)
  let B := (s ×ˢ s).filter (fun p => p.2 < p.1)
  let D := (s ×ˢ s).filter (fun p => p.1 = p.2)
  have hAB : A.card = B.card := by
    refine card_bij (fun p _ => (p.2, p.1)) ?_ ?_ ?_
    · intro p hp
      have hm := mem_product.mp (mem_filter.mp hp).1
      have hlt : p.1 < p.2 := (mem_filter.mp hp).2
      exact mem_filter.mpr ⟨mem_product.mpr ⟨hm.2, hm.1⟩, hlt⟩
    · intro p1 _ p2 _ heq
      rcases p1 with ⟨a1, b1⟩
      rcases p2 with ⟨a2, b2⟩
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro p hp
      have hm := mem_product.mp (mem_filter.mp hp).1
      have hlt : p.2 < p.1 := (mem_filter.mp hp).2
      refine ⟨(p.2, p.1), mem_filter.mpr ⟨mem_product.mpr ⟨hm.2, hm.1⟩, hlt⟩, rfl⟩
  have hD : D.card = s.card := by
    refine card_bij (fun p _ => p.1) ?_ ?_ ?_
    · intro p hp
      exact (mem_product.mp (mem_filter.mp hp).1).1
    · intro p1 hp1 p2 hp2 heq
      have h1 : p1.1 = p1.2 := (mem_filter.mp hp1).2
      have h2 : p2.1 = p2.2 := (mem_filter.mp hp2).2
      exact Prod.ext heq (by omega)
    · intro a ha
      exact ⟨(a, a), mem_filter.mpr ⟨mem_product.mpr ⟨ha, ha⟩, rfl⟩, rfl⟩
  have hdisjAB : Disjoint A B := by
    rw [disjoint_left]
    intro p hpA hpB
    have h1 : p.1 < p.2 := (mem_filter.mp hpA).2
    have h2 : p.2 < p.1 := (mem_filter.mp hpB).2
    omega
  have hdisjABD : Disjoint (A ∪ B) D := by
    rw [disjoint_left]
    intro p hpAB hpD
    have h3 : p.1 = p.2 := (mem_filter.mp hpD).2
    rcases mem_union.mp hpAB with hpA | hpB
    · have : p.1 < p.2 := (mem_filter.mp hpA).2
      omega
    · have : p.2 < p.1 := (mem_filter.mp hpB).2
      omega
  have hunion : A ∪ B ∪ D = s ×ˢ s := by
    ext p
    simp only [A, B, D, mem_union, mem_filter, mem_product]
    constructor
    · rintro ((⟨h, _⟩ | ⟨h, _⟩) | ⟨h, _⟩) <;> exact h
    · intro h
      rcases lt_trichotomy p.1 p.2 with h1 | h2 | h3
      · exact Or.inl (Or.inl ⟨h, h1⟩)
      · exact Or.inr ⟨h, h2⟩
      · exact Or.inl (Or.inr ⟨h, h3⟩)
  have htot : A.card + B.card + D.card = s.card * s.card := by
    have h1 : (A ∪ B ∪ D).card = A.card + B.card + D.card := by
      rw [card_union_of_disjoint hdisjABD, card_union_of_disjoint hdisjAB]
    rw [← h1, hunion, card_product]
  rw [← hAB, hD] at htot
  have hsq : s.card * (s.card - 1) + s.card = s.card * s.card := by
    cases hs : s.card with
    | zero => simp
    | succ n =>
      simp only [Nat.succ_sub_one]
      ring
  change 2 * A.card = s.card * (s.card - 1)
  omega

/-- Five-line quadratic uniqueness lemma: for q1 >= 2 * H, a pair (q1, q2) uniquely determines
    distinct primes (p1, p2) in (Q, 2 * Q] with 0 < p2^2 * q2 - p1^2 * q1 < H. -/
private lemma quad_pair_unique {Q H q1 q2 p1 p2 p1' p2' : ℕ}
    (hQ : 0 < Q) (hq1 : 2 * H ≤ q1)
    (hp1 : p1.Prime) (hp2 : p2.Prime) (hp1' : p1'.Prime) (_hp2' : p2'.Prime)
    (hne : p1 ≠ p2)
    (hp1_lo : Q < p1) (hp2_lo : Q < p2) (hp1'_lo : Q < p1') (hp2'_lo : Q < p2')
    (hp2_hi : p2 ≤ 2 * Q) (hp2'_hi : p2' ≤ 2 * Q)
    (h1_lt : p1 ^ 2 * q1 < p2 ^ 2 * q2) (h1_gap : p2 ^ 2 * q2 - p1 ^ 2 * q1 < H)
    (h2_lt : p1' ^ 2 * q1 < p2' ^ 2 * q2) (h2_gap : p2' ^ 2 * q2 - p1' ^ 2 * q1 < H) :
    p1 = p1' ∧ p2 = p2' := by
  have hprod_eq : p1 * p2' = p1' * p2 := by
    let h1 : ℤ := (p2 : ℤ) ^ 2 * (q2 : ℤ) - (p1 : ℤ) ^ 2 * (q1 : ℤ)
    let h2 : ℤ := (p2' : ℤ) ^ 2 * (q2 : ℤ) - (p1' : ℤ) ^ 2 * (q1 : ℤ)
    have hh1_pos : 0 < h1 := by
      dsimp [h1]
      have : (p1 : ℤ) ^ 2 * (q1 : ℤ) < (p2 : ℤ) ^ 2 * (q2 : ℤ) := by exact_mod_cast h1_lt
      linarith
    have hh1_lt : h1 < (H : ℤ) := by
      dsimp [h1]
      have hsub : p1 ^ 2 * q1 + (p2 ^ 2 * q2 - p1 ^ 2 * q1) = p2 ^ 2 * q2 := by omega
      have hsubz : (p1 : ℤ) ^ 2 * (q1 : ℤ) + ((p2 ^ 2 * q2 - p1 ^ 2 * q1 : ℕ) : ℤ) =
          (p2 : ℤ) ^ 2 * (q2 : ℤ) := by exact_mod_cast hsub
      have hgapz : ((p2 ^ 2 * q2 - p1 ^ 2 * q1 : ℕ) : ℤ) < (H : ℤ) := by exact_mod_cast h1_gap
      linarith
    have hh2_pos : 0 < h2 := by
      dsimp [h2]
      have : (p1' : ℤ) ^ 2 * (q1 : ℤ) < (p2' : ℤ) ^ 2 * (q2 : ℤ) := by exact_mod_cast h2_lt
      linarith
    have hh2_lt : h2 < (H : ℤ) := by
      dsimp [h2]
      have hsub : p1' ^ 2 * q1 + (p2' ^ 2 * q2 - p1' ^ 2 * q1) = p2' ^ 2 * q2 := by omega
      have hsubz : (p1' : ℤ) ^ 2 * (q1 : ℤ) + ((p2' ^ 2 * q2 - p1' ^ 2 * q1 : ℕ) : ℤ) =
          (p2' : ℤ) ^ 2 * (q2 : ℤ) := by exact_mod_cast hsub
      have hgapz : ((p2' ^ 2 * q2 - p1' ^ 2 * q1 : ℕ) : ℤ) < (H : ℤ) := by exact_mod_cast h2_gap
      linarith
    have hid : (q1 : ℤ) * ((p1 : ℤ) * (p2' : ℤ) - (p1' : ℤ) * (p2 : ℤ)) *
        ((p1 : ℤ) * (p2' : ℤ) + (p1' : ℤ) * (p2 : ℤ)) =
        h2 * (p2 : ℤ) ^ 2 - h1 * (p2' : ℤ) ^ 2 := by
      dsimp [h1, h2]
      ring
    have hQz : (0 : ℤ) < (Q : ℤ) := by exact_mod_cast hQ
    have hp1z : (Q : ℤ) < (p1 : ℤ) := by exact_mod_cast hp1_lo
    have hp2z : (Q : ℤ) < (p2 : ℤ) := by exact_mod_cast hp2_lo
    have hp1'z : (Q : ℤ) < (p1' : ℤ) := by exact_mod_cast hp1'_lo
    have hp2'z : (Q : ℤ) < (p2' : ℤ) := by exact_mod_cast hp2'_lo
    have hp2_hiz : (p2 : ℤ) ≤ 2 * (Q : ℤ) := by exact_mod_cast hp2_hi
    have hp2'_hiz : (p2' : ℤ) ≤ 2 * (Q : ℤ) := by exact_mod_cast hp2'_hi
    have hq1z : 2 * (H : ℤ) ≤ (q1 : ℤ) := by exact_mod_cast hq1
    have hsum_gt : 2 * (Q : ℤ) ^ 2 < (p1 : ℤ) * (p2' : ℤ) + (p1' : ℤ) * (p2 : ℤ) := by
      nlinarith only [hQz, hp1z, hp2z, hp1'z, hp2'z]
    have h4Q2_pos : 0 < 4 * (Q : ℤ) ^ 2 := by nlinarith only [hQz]
    have hrhs_ub : h2 * (p2 : ℤ) ^ 2 - h1 * (p2' : ℤ) ^ 2 < 4 * (H : ℤ) * (Q : ℤ) ^ 2 := by
      have h1_nonneg : 0 ≤ h1 * (p2' : ℤ) ^ 2 := mul_nonneg hh1_pos.le (sq_nonneg _)
      have hp2sq : (p2 : ℤ) ^ 2 ≤ 4 * (Q : ℤ) ^ 2 := by nlinarith only [hQz, hp2z, hp2_hiz]
      have h2_le : h2 * (p2 : ℤ) ^ 2 < (H : ℤ) * (4 * (Q : ℤ) ^ 2) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp2sq hh2_pos.le)
          (mul_lt_mul_of_pos_right hh2_lt h4Q2_pos)
      linarith only [h1_nonneg, h2_le]
    have hrhs_lb : -(4 * (H : ℤ) * (Q : ℤ) ^ 2) < h2 * (p2 : ℤ) ^ 2 - h1 * (p2' : ℤ) ^ 2 := by
      have h2_nonneg : 0 ≤ h2 * (p2 : ℤ) ^ 2 := mul_nonneg hh2_pos.le (sq_nonneg _)
      have hp2'sq : (p2' : ℤ) ^ 2 ≤ 4 * (Q : ℤ) ^ 2 := by nlinarith only [hQz, hp2'z, hp2'_hiz]
      have h1_le : h1 * (p2' : ℤ) ^ 2 < (H : ℤ) * (4 * (Q : ℤ) ^ 2) :=
        lt_of_le_of_lt (mul_le_mul_of_nonneg_left hp2'sq hh1_pos.le)
          (mul_lt_mul_of_pos_right hh1_lt h4Q2_pos)
      linarith only [h2_nonneg, h1_le]
    have hdiff_zero : (p1 : ℤ) * (p2' : ℤ) - (p1' : ℤ) * (p2 : ℤ) = 0 := by
      have hpos_sum : 0 ≤ (p1 : ℤ) * (p2' : ℤ) + (p1' : ℤ) * (p2 : ℤ) := by
        nlinarith only [hQz, hsum_gt]
      have hH0 : (0 : ℤ) ≤ (H : ℤ) := Nat.cast_nonneg H
      by_contra hne_z
      rcases lt_or_gt_of_ne hne_z with hlt | hgt
      · have hle_neg1 : (p1 : ℤ) * (p2' : ℤ) - (p1' : ℤ) * (p2 : ℤ) ≤ -1 := by omega
        have hq_prod : (q1 : ℤ) * ((p1 : ℤ) * (p2' : ℤ) - (p1' : ℤ) * (p2 : ℤ)) ≤ -(2 * (H : ℤ)) := by
          nlinarith only [hq1z, hle_neg1, hH0]
        have hstep1 := mul_le_mul_of_nonneg_right hq_prod hpos_sum
        have hstep2 : -(2 * (H : ℤ)) * ((p1 : ℤ) * (p2' : ℤ) + (p1' : ℤ) * (p2 : ℤ)) ≤
            -(2 * (H : ℤ)) * (2 * (Q : ℤ) ^ 2) := by
          nlinarith only [hH0, hsum_gt]
        linarith only [hid, hrhs_lb, hstep1, hstep2]
      · have hge_1 : 1 ≤ (p1 : ℤ) * (p2' : ℤ) - (p1' : ℤ) * (p2 : ℤ) := by omega
        have hq_prod : 2 * (H : ℤ) ≤ (q1 : ℤ) * ((p1 : ℤ) * (p2' : ℤ) - (p1' : ℤ) * (p2 : ℤ)) := by
          nlinarith only [hq1z, hge_1, hH0]
        have hstep1 := mul_le_mul_of_nonneg_right hq_prod hpos_sum
        have hstep2 : (2 * (H : ℤ)) * (2 * (Q : ℤ) ^ 2) ≤
            (2 * (H : ℤ)) * ((p1 : ℤ) * (p2' : ℤ) + (p1' : ℤ) * (p2 : ℤ)) := by
          nlinarith only [hH0, hsum_gt]
        linarith only [hid, hrhs_ub, hstep1, hstep2]
    have hmul_z : (p1 : ℤ) * (p2' : ℤ) = (p1' : ℤ) * (p2 : ℤ) := by linarith only [hdiff_zero]
    exact_mod_cast hmul_z
  have hp1_dvd : p1 ∣ p1' * p2 := ⟨p2', hprod_eq.symm⟩
  have hp1_dvd_p1' : p1 ∣ p1' := by
    rcases hp1.dvd_mul.mp hp1_dvd with h | h
    · exact h
    · exfalso
      have heq := (Nat.prime_dvd_prime_iff_eq hp1 hp2).mp h
      exact hne heq
  have hp1_eq : p1 = p1' := (Nat.prime_dvd_prime_iff_eq hp1 hp1').mp hp1_dvd_p1'
  subst hp1_eq
  have hp2_eq : p2 = p2' := Nat.eq_of_mul_eq_mul_left hp1.pos hprod_eq.symm
  exact ⟨rfl, hp2_eq⟩

/-- Upper bound on the tuple count in a dyadic prime shell (Q, 2*Q]. -/
private lemma tup_card_le (H Q M : ℕ) (I : Finset ℕ)
    (hH_lt_Q : H < Q)
    (hI_spec : ∀ p ∈ I, p.Prime ∧ Q < p ∧ p ≤ 2 * Q) :
    (((I ×ˢ I) ×ˢ (Icc 1 M ×ˢ Icc 1 M)).filter fun x =>
      x.1.1 ≠ x.1.2 ∧ x.1.1 ^ 2 * x.2.1 < x.1.2 ^ 2 * x.2.2 ∧
        x.1.2 ^ 2 * x.2.2 - x.1.1 ^ 2 * x.2.1 < H).card ≤ M ^ 2 + 32 * H ^ 2 * Q := by
  let Tup := ((I ×ˢ I) ×ˢ (Icc 1 M ×ˢ Icc 1 M)).filter fun x =>
    x.1.1 ≠ x.1.2 ∧ x.1.1 ^ 2 * x.2.1 < x.1.2 ^ 2 * x.2.2 ∧
      x.1.2 ^ 2 * x.2.2 - x.1.1 ^ 2 * x.2.1 < H
  let TupBig := Tup.filter (fun x => 2 * H ≤ x.2.1)
  let TupSmall := Tup.filter (fun x => ¬ 2 * H ≤ x.2.1)
  have hTup_split : Tup.card = TupBig.card + TupSmall.card :=
    (card_filter_add_card_filter_not (s := Tup) (p := fun x => 2 * H ≤ x.2.1)).symm
  have hBig_le : TupBig.card ≤ M ^ 2 := by
    have hcard : TupBig.card ≤ (Icc 1 M ×ˢ Icc 1 M).card := by
      refine card_le_card_of_injOn (fun x => x.2) ?_ ?_
      · intro x hx
        exact (mem_product.mp (mem_filter.mp (mem_filter.mp hx).1).1).2
      · intro x hx y hy heq
        rcases x with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
        rcases y with ⟨⟨p1', p2'⟩, ⟨q1', q2'⟩⟩
        dsimp only at heq
        have hq1_eq : q1 = q1' := congrArg Prod.fst heq
        have hq2_eq : q2 = q2' := congrArg Prod.snd heq
        subst hq1_eq
        subst hq2_eq
        have hxT := mem_filter.mp (mem_filter.mp hx).1
        have hyT := mem_filter.mp (mem_filter.mp hy).1
        have hq1_ge : 2 * H ≤ q1 := (mem_filter.mp hx).2
        have hp1I := hI_spec p1 (mem_product.mp (mem_product.mp hxT.1).1).1
        have hp2I := hI_spec p2 (mem_product.mp (mem_product.mp hxT.1).1).2
        have hp1'I := hI_spec p1' (mem_product.mp (mem_product.mp hyT.1).1).1
        have hp2'I := hI_spec p2' (mem_product.mp (mem_product.mp hyT.1).1).2
        obtain ⟨hpeq1, hpeq2⟩ := quad_pair_unique (by omega : 0 < Q) hq1_ge
          hp1I.1 hp2I.1 hp1'I.1 hp2'I.1 hxT.2.1
          hp1I.2.1 hp2I.2.1 hp1'I.2.1 hp2'I.2.1 hp2I.2.2 hp2'I.2.2
          hxT.2.2.1 hxT.2.2.2 hyT.2.2.1 hyT.2.2.2
        subst hpeq1
        subst hpeq2
        rfl
    simpa [card_product, Nat.card_Icc, sq] using hcard
  have hSmall_le : TupSmall.card ≤ 32 * H ^ 2 * Q := by
    have hcard : TupSmall.card ≤ ((Icc 1 (2 * H) ×ˢ Icc 1 (8 * H)) ×ˢ Icc 1 (2 * Q)).card := by
      refine card_le_card_of_injOn (fun x => ((x.2.1, x.2.2), x.1.1)) ?_ ?_
      · intro x hx
        rcases x with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
        have hxT := mem_filter.mp (mem_filter.mp hx).1
        dsimp only at hxT
        have hq1_lt : q1 < 2 * H := Nat.lt_of_not_le (mem_filter.mp hx).2
        have hq_mem := mem_product.mp (mem_product.mp hxT.1).2
        have hq1_pos : 1 ≤ q1 := (mem_Icc.mp hq_mem.1).1
        have hq2_pos : 1 ≤ q2 := (mem_Icc.mp hq_mem.2).1
        have hp1I := hI_spec p1 (mem_product.mp (mem_product.mp hxT.1).1).1
        have hp2I := hI_spec p2 (mem_product.mp (mem_product.mp hxT.1).1).2
        have hq2_le : q2 ≤ 8 * H := by
          have h1 : Q ^ 2 * q2 < p2 ^ 2 * q2 :=
            Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_left hp2I.2.1 (by decide)) (by omega)
          have h2 : p1 ^ 2 * q1 ≤ (2 * Q) ^ 2 * q1 :=
            Nat.mul_le_mul_right q1 (Nat.pow_le_pow_left hp1I.2.2 2)
          have h3 : p2 ^ 2 * q2 < p1 ^ 2 * q1 + H := by omega
          have h4 : H < Q ^ 2 := by
            have : Q ≤ Q ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) Q
            omega
          have h5 : Q ^ 2 * q2 < Q ^ 2 * (8 * H + 1) := by nlinarith
          have h6 : q2 < 8 * H + 1 := Nat.lt_of_mul_lt_mul_left h5
          omega
        dsimp only
        exact mem_product.mpr ⟨mem_product.mpr ⟨mem_Icc.mpr ⟨hq1_pos, by dsimp only; omega⟩,
          mem_Icc.mpr ⟨hq2_pos, hq2_le⟩⟩, mem_Icc.mpr ⟨hp1I.1.one_le, hp1I.2.2⟩⟩
      · intro x hx y hy heq
        rcases x with ⟨⟨p1, p2⟩, ⟨q1, q2⟩⟩
        rcases y with ⟨⟨p1', p2'⟩, ⟨q1', q2'⟩⟩
        dsimp only at heq
        have hq1_eq : q1 = q1' := congrArg (fun z => z.1.1) heq
        have hq2_eq : q2 = q2' := congrArg (fun z => z.1.2) heq
        have hp1_eq : p1 = p1' := congrArg Prod.snd heq
        subst hq1_eq
        subst hq2_eq
        subst hp1_eq
        have hxT := mem_filter.mp (mem_filter.mp hx).1
        have hyT := mem_filter.mp (mem_filter.mp hy).1
        dsimp only at hxT hyT
        have hq2_pos : 1 ≤ q2 := (mem_Icc.mp (mem_product.mp (mem_product.mp hxT.1).2).2).1
        have hp2I := hI_spec p2 (mem_product.mp (mem_product.mp hxT.1).1).2
        have hp2'I := hI_spec p2' (mem_product.mp (mem_product.mp hyT.1).1).2
        have hp2_eq : p2 = p2' := by
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have hsq : p2 ^ 2 + 2 * Q < p2' ^ 2 := by nlinarith
            have hmul : p2 ^ 2 * q2 + 2 * Q * q2 < p2' ^ 2 * q2 := by nlinarith
            have hQ2 : H < 2 * Q * q2 := by nlinarith
            omega
          · have hsq : p2' ^ 2 + 2 * Q < p2 ^ 2 := by nlinarith
            have hmul : p2' ^ 2 * q2 + 2 * Q * q2 < p2 ^ 2 * q2 := by nlinarith
            have hQ2 : H < 2 * Q * q2 := by nlinarith
            omega
        subst hp2_eq
        rfl
    have hRHS_card : ((Icc 1 (2 * H) ×ˢ Icc 1 (8 * H)) ×ˢ Icc 1 (2 * Q)).card = 32 * H ^ 2 * Q := by
      simp only [card_product, Nat.card_Icc, Nat.add_sub_cancel]
      ring
    exact hcard.trans (le_of_eq hRHS_card)
  rw [hTup_split]
  exact Nat.add_le_add hBig_le hSmall_le

/-- Dyadic shell uniqueness bound on a single shell I = {p prime : Q < p <= 2*Q} with H < Q. -/
private lemma dyadic_shell_bound (N H Q c_t : ℕ)
    (hH_lt_Q : H < Q) (_hct2 : 2 ≤ c_t)
    (I S : Finset ℕ)
    (hI_spec : ∀ p ∈ I, p.Prime ∧ Q < p ∧ p ≤ 2 * Q)
    (hS_sub : S ⊆ range N)
    (hSv_card : ∀ v ∈ S,
      c_t ≤ ((Icc 1 H).filter (fun j => ∃ p ∈ I, p ^ 2 ∣ v + j)).card) :
    S.card * (c_t * (c_t - 1)) ≤ 2 * H * (((N + H) / Q ^ 2) ^ 2 + 32 * H ^ 2 * Q) := by
  let M := (N + H) / Q ^ 2
  let Sv (v : ℕ) : Finset ℕ := (Icc 1 H).filter (fun j => ∃ p ∈ I, p ^ 2 ∣ v + j)
  let wit (v j : ℕ) : ℕ :=
    if h : ∃ p ∈ I, p ^ 2 ∣ v + j then Classical.choose h else 0
  have hwit_spec : ∀ v j, j ∈ Sv v → wit v j ∈ I ∧ (wit v j) ^ 2 ∣ v + j := by
    intro v j hj
    have hex : ∃ p ∈ I, p ^ 2 ∣ v + j := (mem_filter.mp hj).2
    simpa [wit, hex] using Classical.choose_spec hex
  have hwit_inj : ∀ v j1 j2, j1 ∈ Sv v → j2 ∈ Sv v → wit v j1 = wit v j2 → j1 = j2 := by
    intro v j1 j2 hj1 hj2 heq
    have h1 := hwit_spec v j1 hj1
    have h2 := hwit_spec v j2 hj2
    rw [heq] at h1
    set p := wit v j2
    have hp_gt : Q < p := (hI_spec p h2.1).2.1
    have hj1_Icc := mem_Icc.mp (mem_filter.mp hj1).1
    have hj2_Icc := mem_Icc.mp (mem_filter.mp hj2).1
    have hH_lt_p2 : H < p ^ 2 := by
      have hp_le_sq : p ≤ p ^ 2 := Nat.le_self_pow (by decide : 2 ≠ 0) p
      omega
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hdvd : p ^ 2 ∣ j2 - j1 := by
        have hsub : (v + j2) - (v + j1) = j2 - j1 := by omega
        rw [← hsub]
        exact Nat.dvd_sub h2.2 h1.2
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
    · have hdvd : p ^ 2 ∣ j1 - j2 := by
        have hsub : (v + j1) - (v + j2) = j1 - j2 := by omega
        rw [← hsub]
        exact Nat.dvd_sub h1.2 h2.2
      have hle := Nat.le_of_dvd (by omega) hdvd
      omega
  let Pairs (v : ℕ) := (Sv v ×ˢ Sv v).filter (fun p => p.1 < p.2)
  let LHS := S.sigma Pairs
  have hLHS : S.card * (c_t * (c_t - 1)) ≤ 2 * LHS.card := by
    rw [card_sigma, mul_sum]
    calc
      S.card * (c_t * (c_t - 1)) = ∑ _v ∈ S, c_t * (c_t - 1) := by
        rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ S, 2 * (Pairs v).card := by
        apply sum_le_sum
        intro v hv
        rw [two_mul_card_lt_pairs (Sv v)]
        have hge : c_t ≤ (Sv v).card := hSv_card v hv
        exact Nat.mul_le_mul hge (Nat.sub_le_sub_right hge 1)
  let Tup := ((I ×ˢ I) ×ˢ (Icc 1 M ×ˢ Icc 1 M)).filter fun x =>
    x.1.1 ≠ x.1.2 ∧ x.1.1 ^ 2 * x.2.1 < x.1.2 ^ 2 * x.2.2 ∧
      x.1.2 ^ 2 * x.2.2 - x.1.1 ^ 2 * x.2.1 < H
  have hLHS_le : LHS.card ≤ H * Tup.card := by
    have hmap : LHS.card ≤ (Icc 1 H ×ˢ Tup).card := by
      refine card_le_card_of_injOn
        (fun x => (x.2.1, ((wit x.1 x.2.1, wit x.1 x.2.2),
          ((x.1 + x.2.1) / (wit x.1 x.2.1) ^ 2, (x.1 + x.2.2) / (wit x.1 x.2.2) ^ 2)))) ?_ ?_
      · rintro ⟨v, ⟨j1, j2⟩⟩ hmem
        have hv : v ∈ S := (mem_sigma.mp hmem).1
        have hv_lt : v < N := mem_range.mp (hS_sub hv)
        have hp_mem : (j1, j2) ∈ Pairs v := (mem_sigma.mp hmem).2
        have hj1 : j1 ∈ Sv v := (mem_product.mp (mem_filter.mp hp_mem).1).1
        have hj2 : j2 ∈ Sv v := (mem_product.mp (mem_filter.mp hp_mem).1).2
        have hj12 : j1 < j2 := (mem_filter.mp hp_mem).2
        have hj1_Icc : j1 ∈ Icc 1 H := (mem_filter.mp hj1).1
        have hj2_Icc : j2 ∈ Icc 1 H := (mem_filter.mp hj2).1
        have hj1_bounds := mem_Icc.mp hj1_Icc
        have hj2_bounds := mem_Icc.mp hj2_Icc
        set p1 := wit v j1
        set p2 := wit v j2
        have hp1_spec := hwit_spec v j1 hj1
        have hp2_spec := hwit_spec v j2 hj2
        have hp1_I := hI_spec p1 hp1_spec.1
        have hp2_I := hI_spec p2 hp2_spec.1
        have hp12_ne : p1 ≠ p2 := fun heq => by
          have := hwit_inj v j1 j2 hj1 hj2 heq
          omega
        set q1 := (v + j1) / p1 ^ 2
        set q2 := (v + j2) / p2 ^ 2
        have hq1_eq : p1 ^ 2 * q1 = v + j1 := Nat.mul_div_cancel' hp1_spec.2
        have hq2_eq : p2 ^ 2 * q2 = v + j2 := Nat.mul_div_cancel' hp2_spec.2
        have hq1_pos : 1 ≤ q1 := by
          have : 0 < q1 := Nat.div_pos (Nat.le_of_dvd (by omega) hp1_spec.2) (pow_pos hp1_I.1.pos 2)
          omega
        have hq2_pos : 1 ≤ q2 := by
          have : 0 < q2 := Nat.div_pos (Nat.le_of_dvd (by omega) hp2_spec.2) (pow_pos hp2_I.1.pos 2)
          omega
        have hq1_le : q1 ≤ M := by
          have h1 : Q ^ 2 * q1 ≤ p1 ^ 2 * q1 :=
            Nat.mul_le_mul_right q1 (Nat.pow_le_pow_left hp1_I.2.1.le 2)
          have h2 : Q ^ 2 * q1 ≤ N + H := by omega
          exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < Q) 2)).mpr (by rw [mul_comm]; exact h2)
        have hq2_le : q2 ≤ M := by
          have h1 : Q ^ 2 * q2 ≤ p2 ^ 2 * q2 :=
            Nat.mul_le_mul_right q2 (Nat.pow_le_pow_left hp2_I.2.1.le 2)
          have h2 : Q ^ 2 * q2 ≤ N + H := by omega
          exact (Nat.le_div_iff_mul_le (pow_pos (by omega : 0 < Q) 2)).mpr (by rw [mul_comm]; exact h2)
        dsimp only
        refine mem_product.mpr ⟨hj1_Icc, mem_filter.mpr ⟨mem_product.mpr
          ⟨mem_product.mpr ⟨hp1_spec.1, hp2_spec.1⟩,
           mem_product.mpr ⟨mem_Icc.mpr ⟨hq1_pos, hq1_le⟩, mem_Icc.mpr ⟨hq2_pos, hq2_le⟩⟩⟩,
          hp12_ne, by change p1 ^ 2 * q1 < p2 ^ 2 * q2; omega,
          by change p2 ^ 2 * q2 - p1 ^ 2 * q1 < H; omega⟩⟩
      · rintro ⟨v1, ⟨j1, j2⟩⟩ hmem1 ⟨v2, ⟨j1', j2'⟩⟩ hmem2 heq
        have hj1_eq : j1 = j1' := congrArg Prod.fst heq
        have hp1_eq : wit v1 j1 = wit v2 j1' := congrArg (fun z => z.2.1.1) heq
        have hp2_eq : wit v1 j2 = wit v2 j2' := congrArg (fun z => z.2.1.2) heq
        have hq1_eq : (v1 + j1) / (wit v1 j1) ^ 2 = (v2 + j1') / (wit v2 j1') ^ 2 :=
          congrArg (fun z => z.2.2.1) heq
        have hq2_eq : (v1 + j2) / (wit v1 j2) ^ 2 = (v2 + j2') / (wit v2 j2') ^ 2 :=
          congrArg (fun z => z.2.2.2) heq
        have hj1_sv := (mem_product.mp (mem_filter.mp (mem_sigma.mp hmem1).2).1).1
        have hj2_sv := (mem_product.mp (mem_filter.mp (mem_sigma.mp hmem1).2).1).2
        have hj1'_sv := (mem_product.mp (mem_filter.mp (mem_sigma.mp hmem2).2).1).1
        have hj2'_sv := (mem_product.mp (mem_filter.mp (mem_sigma.mp hmem2).2).1).2
        have h1 := Nat.mul_div_cancel' (hwit_spec v1 j1 hj1_sv).2
        have h1' := Nat.mul_div_cancel' (hwit_spec v2 j1' hj1'_sv).2
        have h2 := Nat.mul_div_cancel' (hwit_spec v1 j2 hj2_sv).2
        have h2' := Nat.mul_div_cancel' (hwit_spec v2 j2' hj2'_sv).2
        have hv_add : v1 + j1 = v2 + j1' := by rw [← h1, ← h1', hq1_eq, hp1_eq]
        have hv_eq : v1 = v2 := by omega
        have hj2_add : v1 + j2 = v2 + j2' := by rw [← h2, ← h2', hq2_eq, hp2_eq]
        have hj2_eq : j2 = j2' := by omega
        cases hv_eq
        cases hj1_eq
        cases hj2_eq
        rfl
    simpa [card_product, Nat.card_Icc] using hmap
  have hTup_le : Tup.card ≤ M ^ 2 + 32 * H ^ 2 * Q := tup_card_le H Q M I hH_lt_Q hI_spec
  calc
    S.card * (c_t * (c_t - 1)) ≤ 2 * LHS.card := hLHS
    _ ≤ 2 * (H * Tup.card) := Nat.mul_le_mul_left 2 hLHS_le
    _ = 2 * H * Tup.card := by ring
    _ ≤ 2 * H * (M ^ 2 + 32 * H ^ 2 * Q) := Nat.mul_le_mul_left _ hTup_le

/-- Geometric sum bound: sum_{t < T} 1 / 2^(t / 2) <= 4. -/
private lemma sum_inv_pow_half_le (T : ℕ) :
    ∑ t ∈ range T, (1 : ℚ) / (2 : ℚ) ^ (t / 2) ≤ 4 := by
  have heven : ∀ n : ℕ, ∑ t ∈ range (2 * n), (1 : ℚ) / (2 : ℚ) ^ (t / 2) = 4 - 4 / (2 : ℚ) ^ n := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      have h1 : 2 * (n + 1) = (2 * n + 1) + 1 := by omega
      rw [h1, sum_range_succ, sum_range_succ, ih]
      have hd1 : (2 * n) / 2 = n := by omega
      have hd2 : (2 * n + 1) / 2 = n := by omega
      rw [hd1, hd2, pow_succ]
      have hpos : (2 : ℚ) ^ n ≠ 0 := by positivity
      field_simp
      ring
  have hsub : range T ⊆ range (2 * T) := by
    intro t ht
    rw [mem_range] at ht ⊢
    omega
  calc
    ∑ t ∈ range T, (1 : ℚ) / (2 : ℚ) ^ (t / 2)
        ≤ ∑ t ∈ range (2 * T), (1 : ℚ) / (2 : ℚ) ^ (t / 2) :=
          sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
    _ = 4 - 4 / (2 : ℚ) ^ T := heven T
    _ ≤ 4 := by
      have : (0 : ℚ) ≤ 4 / (2 : ℚ) ^ T := by positivity
      linarith

/-- Geometric sum bound: sum_{t < T} (1 / 8)^t <= 2. -/
private lemma sum_inv_eight_pow_le (T : ℕ) :
    ∑ t ∈ range T, ((1 : ℝ) / 8) ^ t ≤ 2 := by
  have hid : ∀ n : ℕ, ∑ t ∈ range n, ((1 : ℝ) / 8) ^ t = (8 / 7 : ℝ) * (1 - ((1 : ℝ) / 8) ^ n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, ih, pow_succ]
      ring
  rw [hid T]
  have hnn : (0 : ℝ) ≤ ((1 : ℝ) / 8) ^ T := by positivity
  linarith

/-- Geometric sum bound: sum_{t < T} 4^t <= 4^T. -/
private lemma sum_four_pow_le (T : ℕ) :
    ∑ t ∈ range T, (4 : ℝ) ^ t ≤ (4 : ℝ) ^ T := by
  have hid : ∀ n : ℕ, 3 * ∑ t ∈ range n, (4 : ℝ) ^ t = (4 : ℝ) ^ n - 1 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  have h := hid T
  have hpos : (1 : ℝ) ≤ (4 : ℝ) ^ T := one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 4)
  linarith

/-- Covering of (B(m), B(2)] by consecutive intervals (B(r), B(r-1)] for r in Icc 3 m. -/
private lemma exists_mid_bucket {m : ℕ} (hm : 3 ≤ m) (B : ℕ → ℕ) {p : ℕ}
    (hlo : B m < p) (hhi : p ≤ B 2) :
    ∃ r ∈ Icc 3 m, B r < p ∧ p ≤ B (r - 1) := by
  have haux : ∀ n : ℕ, 3 ≤ n → B n < p → p ≤ B 2 →
      ∃ r ∈ Icc 3 n, B r < p ∧ p ≤ B (r - 1) := by
    intro n hn
    induction n, hn using Nat.le_induction with
    | base =>
      intro h3 h2
      exact ⟨3, mem_Icc.mpr ⟨le_rfl, le_rfl⟩, h3, h2⟩
    | succ n hn ih =>
      intro hlo' hhi'
      by_cases hmid : p ≤ B n
      · exact ⟨n + 1, mem_Icc.mpr ⟨by omega, le_rfl⟩, hlo', by simpa using hmid⟩
      · obtain ⟨r, hr, h1, h2⟩ := ih (Nat.lt_of_not_le hmid) hhi'
        have hrb := mem_Icc.mp hr
        exact ⟨r, mem_Icc.mpr ⟨hrb.1, by omega⟩, h1, h2⟩
  exact haux m hm hlo hhi

/-- Arithmetic helper: (m + 1) * ((c₀ + m) / (m + 1) - 1) < c₀ when quotient >= 1. -/
private lemma mul_pred_div_lt (c₀ m : ℕ) (hc : 1 ≤ (c₀ + m) / (m + 1)) :
    (m + 1) * ((c₀ + m) / (m + 1) - 1) < c₀ := by
  have hdm := Nat.div_add_mod (c₀ + m) (m + 1)
  have h1 : (m + 1) * ((c₀ + m) / (m + 1) - 1) + (m + 1) = (m + 1) * ((c₀ + m) / (m + 1)) := by
    rw [← mul_add_one, Nat.sub_add_cancel hc]
  omega

/-- Arithmetic helper for mid-bucket CRT exponent bound. -/
private lemma mid_bucket_exp_le {m r k : ℕ} (hm : 3 ≤ m) (hr : 3 ≤ r) :
    m * k + r * ((m * k + (r - 1) - 1) / (r - 1)) ≤ (3 * m - 1) * k + r := by
  set e := (m * k + (r - 1) - 1) / (r - 1)
  have he_le : (r - 1) * e ≤ m * k + r - 2 := by
    have h1 : (r - 1) * e ≤ m * k + (r - 1) - 1 := by
      rw [mul_comm]
      exact Nat.div_mul_le_self _ _
    omega
  have hmul : (r - 1) * (m * k + r * e) ≤ (r - 1) * ((3 * m - 1) * k + r) := by
    zify [show 1 ≤ r by omega, show 1 ≤ 3 * m by omega, show 2 ≤ m * k + r by omega] at he_le ⊢
    have h1 : ((r : ℤ) - 1) * ((r : ℤ) * (e : ℤ)) ≤ (r : ℤ) * ((m : ℤ) * (k : ℤ) + (r : ℤ) - 2) := by
      have hr0 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
      have hmul' := mul_le_mul_of_nonneg_left he_le hr0
      linarith
    have h2 : (0 : ℤ) ≤ (((r : ℤ) - 2) * ((m : ℤ) - 1) - 1) * (k : ℤ) := by
      have hrm : (0 : ℤ) ≤ ((r : ℤ) - 2) * ((m : ℤ) - 1) - 1 := by
        have hr2 : (1 : ℤ) ≤ (r : ℤ) - 2 := by omega
        have hm1 : (2 : ℤ) ≤ (m : ℤ) - 1 := by omega
        nlinarith
      exact mul_nonneg hrm (Nat.cast_nonneg k)
    have h3 : (0 : ℤ) ≤ (r : ℤ) := Nat.cast_nonneg r
    linarith
  exact Nat.le_of_mul_le_mul_left hmul (by omega)

/-- Arithmetic helper: n^2 <= 2 * (n * (n - 1)) for n >= 2. -/
private lemma sq_le_two_mul_mul_pred {n : ℕ} (hn : 2 ≤ n) :
    n ^ 2 ≤ 2 * (n * (n - 1)) := by
  zify [show 1 ≤ n by omega]
  nlinarith

/-- Dyadic bucket W_2b bound via geometric pigeonhole and quadratic uniqueness. -/
private lemma bucket_2b_bound (m k N H c K L q : ℕ) (x : ℝ)
    (hm : 3 ≤ m) (hk : 2570 + 8 * m ≤ k)
    (hK_pos : 1 ≤ K) (hK_le_pow : K ≤ 2 ^ (m + 3))
    (hc_pos : 0 < c) (hKc : H ≤ K * c)
    (hH_ge_pow : 2 ^ (k - 2) ≤ H) (hH_lt_2k : H < 2 ^ k) (h2k_le_4H : 2 ^ k ≤ 4 * H)
    (hL_ge : (3 * m - 1) * k ≤ L) (h2L_le_x : (2 : ℝ) ^ L ≤ x)
    (hNH_lt_8L : N + H < 8 * 2 ^ L)
    (hq_eq : q = (L - m * k) / 2)
    (W_2b S_2b : Finset ℕ)
    (hW2b_spec : ∀ p ∈ W_2b, p.Prime ∧ 2 ^ q < p ∧ p ≤ 2 ^ (m * k))
    (hS2b_sub : S_2b ⊆ range N)
    (hS2b_cov : ∀ v ∈ S_2b, c ≤ ((Icc 1 H).filter (fun j => ∃ p ∈ W_2b, p ^ 2 ∣ v + j)).card) :
    ((2 : ℝ) ^ m) ^ k * (S_2b.card : ℝ) ≤ 1024 * (K : ℝ) ^ 2 * (2048 + 256) * x := by
  let cov (W : Finset ℕ) (v : ℕ) : Finset ℕ :=
    (Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)
  have h3mk : (3 * m - 1) * k + k = 3 * (m * k) := by
    calc
      (3 * m - 1) * k + k = (3 * m - 1) * k + 1 * k := by ring
      _ = (3 * m - 1 + 1) * k := (add_mul _ _ _).symm
      _ = 3 * m * k := by rw [Nat.sub_add_cancel (by omega : 1 ≤ 3 * m)]
      _ = 3 * (m * k) := by ring
  have h3k_le_mk : 3 * k ≤ m * k := Nat.mul_le_mul_right k hm
  have hx0 : 0 ≤ x := le_trans (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L) h2L_le_x
  by_cases hq_ge : m * k ≤ q
  · have hW2b_empty : W_2b = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro p hp
      have hspec := hW2b_spec p hp
      have h3 : 2 ^ (m * k) ≤ 2 ^ q := Nat.pow_le_pow_right (by decide) hq_ge
      omega
    have hS2b_empty : S_2b = ∅ := by
      rw [eq_empty_iff_forall_notMem]
      intro v hv
      have hc_le : c ≤ (cov W_2b v).card := hS2b_cov v hv
      have hcov_empty : cov W_2b v = ∅ := by simp [cov, hW2b_empty]
      rw [hcov_empty, card_empty] at hc_le
      omega
    rw [hS2b_empty, card_empty, Nat.cast_zero, mul_zero]
    have hx0 : 0 ≤ x := le_trans (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ L) h2L_le_x
    positivity
  · have hq_lt : q < m * k := Nat.lt_of_not_le hq_ge
    let T := m * k - q
    let Q_of (t : ℕ) : ℕ := 2 ^ (q + t)
    let I_of (t : ℕ) : Finset ℕ := W_2b.filter (fun p => Q_of t < p ∧ p ≤ 2 * Q_of t)
    let c_of (t : ℕ) : ℕ := c / (8 * 2 ^ (t / 2))
    let S_of (t : ℕ) : Finset ℕ := S_2b.filter (fun v => c_of t ≤ (cov (I_of t) v).card)
    have h2q_ge : L - m * k - 1 ≤ 2 * q := by omega
    have h2T_le : 2 * T ≤ k + 1 := by
      dsimp [T]
      omega
    have hS2b_sub_union : S_2b ⊆ (range T).biUnion S_of := by
      intro v hv
      have hcov_sub : cov W_2b v ⊆ (range T).biUnion (fun t => cov (I_of t) v) := by
        intro j hj
        have hjIcc := (mem_filter.mp hj).1
        obtain ⟨p, hpW, hdvd⟩ := (mem_filter.mp hj).2
        have hspec := hW2b_spec p hpW
        have hp_le : p ≤ 2 ^ (m * k) := hspec.2.2
        have hp_gt : 2 ^ q < p := hspec.2.1
        have hp1_pos : 0 < p - 1 := by
          have : 1 ≤ 2 ^ q := Nat.one_le_pow _ _ (by decide)
          omega
        let e := Nat.log 2 (p - 1)
        have he_ge_q : q ≤ e := Nat.le_log_of_pow_le (by decide : 1 < 2) (by omega)
        have he_lt_mk : e < m * k := by
          by_contra hge
          have h1 : 2 ^ (m * k) ≤ 2 ^ e := Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt hge)
          have h2 : 2 ^ e ≤ p - 1 := Nat.pow_log_le_self 2 hp1_pos.ne'
          omega
        let t := e - q
        have ht_lt : t < T := by dsimp [T]; omega
        have hqt : q + t = e := by omega
        have hp_lo_t : Q_of t < p := by
          dsimp [Q_of]
          rw [hqt]
          have : 2 ^ e ≤ p - 1 := Nat.pow_log_le_self 2 hp1_pos.ne'
          omega
        have hp_hi_t : p ≤ 2 * Q_of t := by
          dsimp [Q_of]
          rw [hqt]
          have : p - 1 < 2 ^ (e + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) (p - 1)
          rw [pow_succ] at this
          omega
        refine mem_biUnion.mpr ⟨t, mem_range.mpr ht_lt, mem_filter.mpr ⟨hjIcc, p, ?_, hdvd⟩⟩
        exact mem_filter.mpr ⟨hpW, hp_lo_t, hp_hi_t⟩
      by_contra hnot
      simp only [mem_biUnion, mem_range, S_of, mem_filter, not_exists, not_and] at hnot
      have hlt_all : ∀ t ∈ range T, (cov (I_of t) v).card ≤ c_of t := by
        intro t ht
        have : ¬ c_of t ≤ (cov (I_of t) v).card := fun h => hnot t (mem_range.mp ht) hv h
        omega
      have hsum_nat : c ≤ ∑ t ∈ range T, c_of t := by
        calc
          c ≤ (cov W_2b v).card := hS2b_cov v hv
          _ ≤ ((range T).biUnion (fun t => cov (I_of t) v)).card := card_le_card hcov_sub
          _ ≤ ∑ t ∈ range T, (cov (I_of t) v).card := card_biUnion_le
          _ ≤ ∑ t ∈ range T, c_of t := sum_le_sum hlt_all
      have hsum_q : (c : ℚ) ≤ (c : ℚ) / 2 := by
        calc
          (c : ℚ) ≤ ∑ t ∈ range T, (c_of t : ℚ) := by exact_mod_cast hsum_nat
          _ ≤ ∑ t ∈ range T, ((c : ℚ) / 8) * ((1 : ℚ) / (2 : ℚ) ^ (t / 2)) := by
                apply sum_le_sum
                intro t _
                dsimp [c_of]
                have hd_pos : (0 : ℚ) < (8 : ℚ) * (2 : ℚ) ^ (t / 2) := by positivity
                have hdiv : ((c / (8 * 2 ^ (t / 2)) : ℕ) : ℚ) ≤
                    (c : ℚ) / ((8 : ℚ) * (2 : ℚ) ^ (t / 2)) := by
                  rw [le_div_iff₀ hd_pos]
                  exact_mod_cast Nat.div_mul_le_self c (8 * 2 ^ (t / 2))
                have halg : (c : ℚ) / ((8 : ℚ) * (2 : ℚ) ^ (t / 2)) =
                    ((c : ℚ) / 8) * ((1 : ℚ) / (2 : ℚ) ^ (t / 2)) := by ring
                linarith
          _ = ((c : ℚ) / 8) * ∑ t ∈ range T, (1 : ℚ) / (2 : ℚ) ^ (t / 2) := by rw [← mul_sum]
          _ ≤ ((c : ℚ) / 8) * 4 := mul_le_mul_of_nonneg_left (sum_inv_pow_half_le T) (by positivity)
          _ = (c : ℚ) / 2 := by ring
      have hc_pos_q : (0 : ℚ) < (c : ℚ) := Nat.cast_pos.mpr hc_pos
      linarith
    have hshell_bound : ∀ t ∈ range T,
        ((2 : ℝ) ^ m) ^ k * ((S_of t).card : ℝ) ≤
          1024 * (K : ℝ) ^ 2 * (1024 * ((1 : ℝ) / 8) ^ t * x +
            128 * (2 : ℝ) ^ (m * k + k + q) * (4 : ℝ) ^ t) := by
      intro t ht
      have ht_lt : t < T := mem_range.mp ht
      have ht_half_le : t / 2 ≤ k / 4 + 1 := by omega
      have hct_ge16 : 16 ≤ c_of t := by
        dsimp [c_of]
        apply (Nat.le_div_iff_mul_le (by positivity)).mpr
        have h1 : 16 * (8 * 2 ^ (t / 2)) * K ≤ 2 ^ (k / 4 + m + 11) := by
          have h2t : 2 ^ (t / 2) ≤ 2 ^ (k / 4 + 1) := Nat.pow_le_pow_right (by decide) ht_half_le
          calc
            16 * (8 * 2 ^ (t / 2)) * K = 128 * 2 ^ (t / 2) * K := by ring
            _ ≤ 128 * 2 ^ (k / 4 + 1) * 2 ^ (m + 3) :=
                  Nat.mul_le_mul (Nat.mul_le_mul_left 128 h2t) hK_le_pow
            _ = 2 ^ (k / 4 + m + 11) := by
                  rw [show (128 : ℕ) = 2 ^ 7 by decide, ← pow_add, ← pow_add]
                  congr 1
                  omega
        have h2 : 2 ^ (k / 4 + m + 11) ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
        have h3 : K * (16 * (8 * 2 ^ (t / 2))) ≤ K * c := by
          calc
            K * (16 * (8 * 2 ^ (t / 2))) = 16 * (8 * 2 ^ (t / 2)) * K := by ring
            _ ≤ 2 ^ (k - 2) := le_trans h1 h2
            _ ≤ H := hH_ge_pow
            _ ≤ K * c := hKc
        exact Nat.le_of_mul_le_mul_left h3 (by omega)
      have hH_lt_Qt : H < Q_of t := by
        have hk_le_q : k ≤ q := by omega
        have h1 : 2 ^ k ≤ Q_of t := Nat.pow_le_pow_right (by decide) (by omega)
        omega
      have hI_spec : ∀ p ∈ I_of t, p.Prime ∧ Q_of t < p ∧ p ≤ 2 * Q_of t := by
        intro p hp
        have h1 := mem_filter.mp hp
        exact ⟨(hW2b_spec p h1.1).1, h1.2.1, h1.2.2⟩
      have hbd := dyadic_shell_bound N H (Q_of t) (c_of t) hH_lt_Qt (by omega)
        (I_of t) (S_of t) hI_spec
        (fun v hv => hS2b_sub (mem_filter.mp hv).1)
        (fun v hv => (mem_filter.mp hv).2)
      have hHsq_le : H ^ 2 ≤ 512 * K ^ 2 * 2 ^ t * (c_of t * (c_of t - 1)) := by
        have hc_le : c ≤ 16 * 2 ^ (t / 2) * c_of t := by
          dsimp [c_of]
          have hdm := Nat.div_add_mod c (8 * 2 ^ (t / 2))
          have hmod : c % (8 * 2 ^ (t / 2)) < 8 * 2 ^ (t / 2) := Nat.mod_lt _ (by positivity)
          have h1 : c < 8 * 2 ^ (t / 2) * (c / (8 * 2 ^ (t / 2)) + 1) := by nlinarith
          have h2 : c / (8 * 2 ^ (t / 2)) + 1 ≤ 2 * (c / (8 * 2 ^ (t / 2))) := by
            have : 16 ≤ c / (8 * 2 ^ (t / 2)) := hct_ge16
            omega
          calc
            c ≤ 8 * 2 ^ (t / 2) * (c / (8 * 2 ^ (t / 2)) + 1) := h1.le
            _ ≤ 8 * 2 ^ (t / 2) * (2 * (c / (8 * 2 ^ (t / 2)))) := Nat.mul_le_mul_left _ h2
            _ = 16 * 2 ^ (t / 2) * (c / (8 * 2 ^ (t / 2))) := by ring
        have hH_le : H ≤ 16 * K * 2 ^ (t / 2) * c_of t := by
          calc
            H ≤ K * c := hKc
            _ ≤ K * (16 * 2 ^ (t / 2) * c_of t) := Nat.mul_le_mul_left K hc_le
            _ = 16 * K * 2 ^ (t / 2) * c_of t := by ring
        have h2t_sq : (2 ^ (t / 2)) ^ 2 ≤ 2 ^ t := by
          rw [← pow_mul]
          exact Nat.pow_le_pow_right (by decide) (by omega)
        have hct_sq : c_of t ^ 2 ≤ 2 * (c_of t * (c_of t - 1)) := sq_le_two_mul_mul_pred (by omega)
        calc
          H ^ 2 ≤ (16 * K * 2 ^ (t / 2) * c_of t) ^ 2 := Nat.pow_le_pow_left hH_le 2
          _ = 256 * K ^ 2 * (2 ^ (t / 2)) ^ 2 * c_of t ^ 2 := by ring
          _ ≤ 256 * K ^ 2 * 2 ^ t * (2 * (c_of t * (c_of t - 1))) :=
                Nat.mul_le_mul (Nat.mul_le_mul_left _ h2t_sq) hct_sq
          _ = 512 * K ^ 2 * 2 ^ t * (c_of t * (c_of t - 1)) := by ring
      have hH_S_le : H * (S_of t).card ≤
          1024 * K ^ 2 * 2 ^ t * (((N + H) / (Q_of t) ^ 2) ^ 2 + 32 * H ^ 2 * Q_of t) := by
        have h1 : H * (H * (S_of t).card) ≤
            H * (1024 * K ^ 2 * 2 ^ t * (((N + H) / (Q_of t) ^ 2) ^ 2 + 32 * H ^ 2 * Q_of t)) := by
          calc
            H * (H * (S_of t).card) = H ^ 2 * (S_of t).card := by ring
            _ ≤ (512 * K ^ 2 * 2 ^ t * (c_of t * (c_of t - 1))) * (S_of t).card :=
                  Nat.mul_le_mul_right _ hHsq_le
            _ = 512 * K ^ 2 * 2 ^ t * ((S_of t).card * (c_of t * (c_of t - 1))) := by ring
            _ ≤ 512 * K ^ 2 * 2 ^ t * (2 * H * (((N + H) / (Q_of t) ^ 2) ^ 2 + 32 * H ^ 2 * Q_of t)) :=
                  Nat.mul_le_mul_left _ hbd
            _ = H * (1024 * K ^ 2 * 2 ^ t * (((N + H) / (Q_of t) ^ 2) ^ 2 + 32 * H ^ 2 * Q_of t)) := by ring
        have hH_pos : 0 < H := by
          have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by decide)
          omega
        exact Nat.le_of_mul_le_mul_left h1 hH_pos
      have h2k_S_le : 2 ^ k * (S_of t).card ≤
          4096 * K ^ 2 * 2 ^ t * (((N + H) / (Q_of t) ^ 2) ^ 2 + 32 * H ^ 2 * Q_of t) := by
        calc
          2 ^ k * (S_of t).card ≤ (4 * H) * (S_of t).card := Nat.mul_le_mul_right _ h2k_le_4H
          _ = 4 * (H * (S_of t).card) := by ring
          _ ≤ 4 * (1024 * K ^ 2 * 2 ^ t * (((N + H) / (Q_of t) ^ 2) ^ 2 + 32 * H ^ 2 * Q_of t)) :=
                Nat.mul_le_mul_left 4 hH_S_le
          _ = 4096 * K ^ 2 * 2 ^ t * (((N + H) / (Q_of t) ^ 2) ^ 2 + 32 * H ^ 2 * Q_of t) := by ring
      have h2k_pos : (0 : ℝ) < (2 : ℝ) ^ k := by positivity
      have hQt_pos : (0 : ℝ) < (Q_of t : ℝ) := by dsimp [Q_of]; positivity
      have hdiv_r : (((N + H) / (Q_of t) ^ 2 : ℕ) : ℝ) ^ 2 ≤
          ((N + H : ℕ) : ℝ) ^ 2 / (Q_of t : ℝ) ^ 4 := by
        have h1 : (((N + H) / (Q_of t) ^ 2 : ℕ) : ℝ) ≤ ((N + H : ℕ) : ℝ) / (Q_of t : ℝ) ^ 2 := by
          rw [le_div_iff₀ (pow_pos hQt_pos 2)]
          exact_mod_cast Nat.div_mul_le_self (N + H) ((Q_of t) ^ 2)
        calc
          (((N + H) / (Q_of t) ^ 2 : ℕ) : ℝ) ^ 2 ≤ (((N + H : ℕ) : ℝ) / (Q_of t : ℝ) ^ 2) ^ 2 :=
            pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
          _ = ((N + H : ℕ) : ℝ) ^ 2 / (Q_of t : ℝ) ^ 4 := by rw [div_pow, ← pow_mul]
      have hTermA : ((2 : ℝ) ^ m) ^ k * ((2 : ℝ) ^ t * (((N + H : ℕ) : ℝ) ^ 2 / (Q_of t : ℝ) ^ 4)) / (2 : ℝ) ^ k ≤
          256 * ((1 : ℝ) / 8) ^ t * x := by
        have hNH_sq : ((N + H : ℕ) : ℝ) ^ 2 ≤ 64 * (2 : ℝ) ^ (2 * L) := by
          have h1 : ((N + H : ℕ) : ℝ) ≤ 8 * (2 : ℝ) ^ L := by exact_mod_cast hNH_lt_8L.le
          calc
            ((N + H : ℕ) : ℝ) ^ 2 ≤ (8 * (2 : ℝ) ^ L) ^ 2 :=
              pow_le_pow_left₀ (Nat.cast_nonneg _) h1 2
            _ = 64 * (2 : ℝ) ^ (2 * L) := by rw [mul_pow, ← pow_mul, mul_comm L 2]; norm_num
        have hexpA : m * k + 2 * L ≤ k + 4 * q + L + 2 := by omega
        have hpowA : (2 : ℝ) ^ (m * k + 2 * L) ≤ 4 * (2 : ℝ) ^ k * (2 : ℝ) ^ (4 * q) * (2 : ℝ) ^ L := by
          have h1 : (2 : ℝ) ^ (m * k + 2 * L) ≤ (2 : ℝ) ^ (k + 4 * q + L + 2) :=
            pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexpA
          have h2 : (2 : ℝ) ^ (k + 4 * q + L + 2) = 4 * (2 : ℝ) ^ k * (2 : ℝ) ^ (4 * q) * (2 : ℝ) ^ L := by
            rw [pow_add, pow_add, pow_add]
            norm_num
            ring
          linarith
        have hQt4 : (Q_of t : ℝ) ^ 4 = (2 : ℝ) ^ (4 * q) * ((2 : ℝ) ^ t) ^ 4 := by
          dsimp [Q_of]
          push_cast
          rw [pow_add, mul_pow, ← pow_mul, mul_comm q 4]
        have hinv8 : (2 : ℝ) ^ t / ((2 : ℝ) ^ t) ^ 4 = ((1 : ℝ) / 8) ^ t := by
          have hpos : (0 : ℝ) < (2 : ℝ) ^ t := by positivity
          have h8 : ((1 : ℝ) / 8) ^ t = 1 / ((2 : ℝ) ^ t) ^ 3 := by
            rw [one_div_pow, show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm 3 t, pow_mul]
          rw [h8]
          field_simp [hpos.ne']
        rw [hQt4, ← pow_mul]
        calc
          (2 : ℝ) ^ (m * k) * ((2 : ℝ) ^ t * (((N + H : ℕ) : ℝ) ^ 2 / ((2 : ℝ) ^ (4 * q) * ((2 : ℝ) ^ t) ^ 4))) / (2 : ℝ) ^ k
              ≤ (2 : ℝ) ^ (m * k) * ((2 : ℝ) ^ t * ((64 * (2 : ℝ) ^ (2 * L)) / ((2 : ℝ) ^ (4 * q) * ((2 : ℝ) ^ t) ^ 4))) / (2 : ℝ) ^ k := by
                apply div_le_div_of_nonneg_right _ h2k_pos.le
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact div_le_div_of_nonneg_right hNH_sq (by positivity)
          _ = 64 * ((2 : ℝ) ^ t / ((2 : ℝ) ^ t) ^ 4) * ((2 : ℝ) ^ (m * k + 2 * L) / ((2 : ℝ) ^ k * (2 : ℝ) ^ (4 * q))) := by
                rw [pow_add]
                ring
          _ ≤ 64 * ((1 : ℝ) / 8) ^ t * ((4 * (2 : ℝ) ^ k * (2 : ℝ) ^ (4 * q) * (2 : ℝ) ^ L) / ((2 : ℝ) ^ k * (2 : ℝ) ^ (4 * q))) := by
                rw [hinv8]
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                exact div_le_div_of_nonneg_right hpowA (by positivity)
          _ = 256 * ((1 : ℝ) / 8) ^ t * (2 : ℝ) ^ L := by
                have hne : (2 : ℝ) ^ k * (2 : ℝ) ^ (4 * q) ≠ 0 := by positivity
                field_simp [hne]
                ring
          _ ≤ 256 * ((1 : ℝ) / 8) ^ t * x :=
                mul_le_mul_of_nonneg_left h2L_le_x (by positivity)
      have hTermB : ((2 : ℝ) ^ m) ^ k * ((2 : ℝ) ^ t * (32 * (H : ℝ) ^ 2 * (Q_of t : ℝ))) / (2 : ℝ) ^ k ≤
          32 * (2 : ℝ) ^ (m * k + k + q) * (4 : ℝ) ^ t := by
        have hH_le_2k : (H : ℝ) ≤ (2 : ℝ) ^ k := by exact_mod_cast hH_lt_2k.le
        have hHsq : (H : ℝ) ^ 2 ≤ ((2 : ℝ) ^ k) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hH_le_2k 2
        have hQt_eq : (Q_of t : ℝ) = (2 : ℝ) ^ q * (2 : ℝ) ^ t := by
          dsimp [Q_of]
          push_cast
          rw [pow_add]
        rw [hQt_eq, ← pow_mul]
        calc
          (2 : ℝ) ^ (m * k) * ((2 : ℝ) ^ t * (32 * (H : ℝ) ^ 2 * ((2 : ℝ) ^ q * (2 : ℝ) ^ t))) / (2 : ℝ) ^ k
              ≤ (2 : ℝ) ^ (m * k) * ((2 : ℝ) ^ t * (32 * ((2 : ℝ) ^ k) ^ 2 * ((2 : ℝ) ^ q * (2 : ℝ) ^ t))) / (2 : ℝ) ^ k := by
                apply div_le_div_of_nonneg_right _ h2k_pos.le
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply mul_le_mul_of_nonneg_left _ (by positivity)
                apply mul_le_mul_of_nonneg_right _ (by positivity)
                exact mul_le_mul_of_nonneg_left hHsq (by norm_num)
          _ = 32 * ((2 : ℝ) ^ (m * k) * (2 : ℝ) ^ k * (2 : ℝ) ^ q) * ((2 : ℝ) ^ t * (2 : ℝ) ^ t) := by
                field_simp [h2k_pos.ne']
          _ = 32 * (2 : ℝ) ^ (m * k + k + q) * (4 : ℝ) ^ t := by
                rw [pow_add, pow_add, ← mul_pow]
                norm_num
      have hS_real : ((2 : ℝ) ^ k) * ((S_of t).card : ℝ) ≤
          4096 * (K : ℝ) ^ 2 * (2 : ℝ) ^ t *
            (((N + H : ℕ) : ℝ) ^ 2 / (Q_of t : ℝ) ^ 4 + 32 * (H : ℝ) ^ 2 * (Q_of t : ℝ)) := by
        have h1 : ((2 : ℝ) ^ k) * ((S_of t).card : ℝ) ≤
            4096 * (K : ℝ) ^ 2 * (2 : ℝ) ^ t *
              ((((N + H) / (Q_of t) ^ 2 : ℕ) : ℝ) ^ 2 + 32 * (H : ℝ) ^ 2 * (Q_of t : ℝ)) := by
          exact_mod_cast h2k_S_le
        refine h1.trans (mul_le_mul_of_nonneg_left (add_le_add hdiv_r le_rfl) (by positivity))
      have hS_div : ((S_of t).card : ℝ) ≤
          4096 * (K : ℝ) ^ 2 * ((2 : ℝ) ^ t *
            (((N + H : ℕ) : ℝ) ^ 2 / (Q_of t : ℝ) ^ 4 + 32 * (H : ℝ) ^ 2 * (Q_of t : ℝ))) / (2 : ℝ) ^ k := by
        rw [le_div_iff₀ h2k_pos, mul_comm]
        linarith
      calc
        ((2 : ℝ) ^ m) ^ k * ((S_of t).card : ℝ)
            ≤ ((2 : ℝ) ^ m) ^ k * (4096 * (K : ℝ) ^ 2 * ((2 : ℝ) ^ t *
                (((N + H : ℕ) : ℝ) ^ 2 / (Q_of t : ℝ) ^ 4 + 32 * (H : ℝ) ^ 2 * (Q_of t : ℝ))) / (2 : ℝ) ^ k) :=
              mul_le_mul_of_nonneg_left hS_div (by positivity)
        _ = 4096 * (K : ℝ) ^ 2 *
              (((2 : ℝ) ^ m) ^ k * ((2 : ℝ) ^ t * (((N + H : ℕ) : ℝ) ^ 2 / (Q_of t : ℝ) ^ 4)) / (2 : ℝ) ^ k +
               ((2 : ℝ) ^ m) ^ k * ((2 : ℝ) ^ t * (32 * (H : ℝ) ^ 2 * (Q_of t : ℝ))) / (2 : ℝ) ^ k) := by ring
        _ ≤ 4096 * (K : ℝ) ^ 2 * (256 * ((1 : ℝ) / 8) ^ t * x + 32 * (2 : ℝ) ^ (m * k + k + q) * (4 : ℝ) ^ t) :=
              mul_le_mul_of_nonneg_left (add_le_add hTermA hTermB) (by positivity)
        _ = 1024 * (K : ℝ) ^ 2 * (1024 * ((1 : ℝ) / 8) ^ t * x + 128 * (2 : ℝ) ^ (m * k + k + q) * (4 : ℝ) ^ t) := by
              ring
    have hS2b_card_le : (S_2b.card : ℝ) ≤ ∑ t ∈ range T, ((S_of t).card : ℝ) := by
      have hnat : S_2b.card ≤ ∑ t ∈ range T, (S_of t).card :=
        (card_le_card hS2b_sub_union).trans card_biUnion_le
      exact_mod_cast hnat
    have hexpB : m * k + k + q + 2 * T ≤ L + 1 := by
      dsimp [T]
      omega
    have hpowB : (2 : ℝ) ^ (m * k + k + q) * (4 : ℝ) ^ T ≤ 2 * x := by
      have h1 : (2 : ℝ) ^ (m * k + k + q) * (4 : ℝ) ^ T = (2 : ℝ) ^ (m * k + k + q + 2 * T) := by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul, ← pow_add]
      rw [h1]
      calc
        (2 : ℝ) ^ (m * k + k + q + 2 * T) ≤ (2 : ℝ) ^ (L + 1) :=
          pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hexpB
        _ = 2 * (2 : ℝ) ^ L := by rw [pow_succ]; ring
        _ ≤ 2 * x := by linarith
    calc
      ((2 : ℝ) ^ m) ^ k * (S_2b.card : ℝ)
          ≤ ((2 : ℝ) ^ m) ^ k * ∑ t ∈ range T, ((S_of t).card : ℝ) :=
            mul_le_mul_of_nonneg_left hS2b_card_le (by positivity)
      _ = ∑ t ∈ range T, ((2 : ℝ) ^ m) ^ k * ((S_of t).card : ℝ) := by rw [mul_sum]
      _ ≤ ∑ t ∈ range T, (1024 * (K : ℝ) ^ 2 * (1024 * ((1 : ℝ) / 8) ^ t * x +
            128 * (2 : ℝ) ^ (m * k + k + q) * (4 : ℝ) ^ t)) := sum_le_sum hshell_bound
      _ = 1024 * (K : ℝ) ^ 2 *
            (1024 * x * (∑ t ∈ range T, ((1 : ℝ) / 8) ^ t) +
             128 * (2 : ℝ) ^ (m * k + k + q) * (∑ t ∈ range T, (4 : ℝ) ^ t)) := by
            rw [← mul_sum, sum_add_distrib]
            congr 1
            congr 1
            · rw [mul_sum]
              apply sum_congr rfl
              intro t _
              ring
            · rw [mul_sum]
      _ ≤ 1024 * (K : ℝ) ^ 2 *
            (1024 * x * 2 + 128 * (2 : ℝ) ^ (m * k + k + q) * (4 : ℝ) ^ T) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            apply add_le_add
            · exact mul_le_mul_of_nonneg_left (sum_inv_eight_pow_le T) (by positivity)
            · exact mul_le_mul_of_nonneg_left (sum_four_pow_le T) (by positivity)
      _ ≤ 1024 * (K : ℝ) ^ 2 * (1024 * x * 2 + 128 * (2 * x)) := by
            apply mul_le_mul_of_nonneg_left _ (by positivity)
            have h1 : 128 * (2 : ℝ) ^ (m * k + k + q) * (4 : ℝ) ^ T =
                128 * ((2 : ℝ) ^ (m * k + k + q) * (4 : ℝ) ^ T) := by ring
            rw [h1]
            linarith
      _ = 1024 * (K : ℝ) ^ 2 * (2048 + 256) * x := by ring

/-- Main multi-bucket CRT + quadratic-uniqueness bound for k >= 2570 + 8 * m. -/
lemma sieve_bound_large_k (m k : ℕ) (hm : 3 ≤ m) (hk : 2570 + 8 * m ≤ k)
    (x : ℝ) (hx5 : 5 ≤ x) (hkx : 2 ^ ((3 * m - 1) * k) ≤ ⌊x⌋₊)
    (smoothBad : Finset ℕ)
    (hsb_sub : smoothBad ⊆ range (2 * ⌊x⌋₊ + 5))
    (hsb_prop : ∀ v ∈ smoothBad, ∀ j ∈ Ioo 0 (2 ^ k / 2),
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)) :
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤
      (4 * (4 * (m + 1) : ℝ) +
        (m : ℝ) * ((4 * (m + 1) + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) +
        ((4 * (m + 1) + 1 : ℕ) : ℝ) ^ 2 * 4 +
        1024 * (4 * (m + 1) : ℝ) ^ 2 * (2048 + 256)) * x := by
  let N := 2 * ⌊x⌋₊ + 5
  let H := 2 ^ k / 2 - 1
  let P₀ := 20 * H
  let A := (2 ^ (k + 1)) ^ m
  let c₀ := (H + 3) / 4
  let c := (c₀ + m) / (m + 1)
  let K := 4 * (m + 1)
  let L := Nat.log 2 ⌊x⌋₊
  let q := (L - m * k) / 2
  let B : ℕ → ℕ := fun r => 2 ^ ((m * k + r - 1) / r)
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
  have hfl_ge5 : 5 ≤ ⌊x⌋₊ := (Nat.le_floor_iff hx0).mpr (by exact_mod_cast hx5)
  have hN_le_3x : (N : ℝ) ≤ 3 * x := by
    dsimp [N]
    push_cast
    linarith
  have hpow_half : 2 ^ k / 2 = 2 ^ (k - 1) := by
    have h1 : k = (k - 1) + 1 := by omega
    conv_lhs => rw [h1, pow_succ]
    omega
  have hH_eq : H = 2 ^ (k - 1) - 1 := by simp only [H, hpow_half]
  have hlogH : 2568 ≤ Nat.log 2 H := by
    apply Nat.le_log_of_pow_le (by decide : 1 < 2)
    have h1 : 2 ^ 2569 ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 2 ^ 2569 = 2 ^ 2568 + 2 ^ 2568 := by
      rw [show (2569 : ℕ) = 2568 + 1 by decide, pow_succ, mul_two]
    have h3 : 1 ≤ 2 ^ 2568 := Nat.one_le_pow _ _ (by decide)
    omega
  have hH_ge_pow : 2 ^ (k - 2) ≤ H := by
    have h1 : 2 ^ (k - 1) = 2 ^ (k - 2) + 2 ^ (k - 2) := by
      have : k - 1 = (k - 2) + 1 := by omega
      rw [this, pow_succ, mul_two]
    have h2 : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by decide)
    omega
  have hH_lt_2k : H < 2 ^ k := by
    rw [hH_eq]
    have h1 : 2 ^ (k - 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have h2 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ (by decide)
    omega
  have h2k_le_4H : 2 ^ k ≤ 4 * H := by
    have h1 : 2 ^ k = 4 * 2 ^ (k - 2) := by
      have : k = (k - 2) + 2 := by omega
      conv_lhs => rw [this, pow_add]
      ring
    omega
  have hH_le_fl : H ≤ ⌊x⌋₊ := by
    have h1 : 2 ^ k ≤ 2 ^ ((3 * m - 1) * k) := by
      apply Nat.pow_le_pow_right (by decide)
      exact Nat.le_mul_of_pos_left k (by omega)
    omega
  have hNH_le_4fl : N + H ≤ 4 * ⌊x⌋₊ := by
    dsimp [N]
    omega
  have hNH_le_4x : ((N + H : ℕ) : ℝ) ≤ 4 * x := by
    have h1 : ((N + H : ℕ) : ℝ) ≤ 4 * (⌊x⌋₊ : ℝ) := by exact_mod_cast hNH_le_4fl
    linarith
  have hL_ge : (3 * m - 1) * k ≤ L :=
    Nat.le_log_of_pow_le (by decide : 1 < 2) hkx
  have h2L_le_fl : 2 ^ L ≤ ⌊x⌋₊ := Nat.pow_log_le_self 2 (by omega)
  have hfl_lt_2L1 : ⌊x⌋₊ < 2 ^ (L + 1) := Nat.lt_pow_succ_log_self (by decide : 1 < 2) ⌊x⌋₊
  have h2L_le_x : (2 : ℝ) ^ L ≤ x := by
    have h1 : (2 : ℝ) ^ L ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast h2L_le_fl
    linarith
  have hK_pos : 1 ≤ K := by dsimp [K]; omega
  have hK_le_pow : K ≤ 2 ^ (m + 3) := by
    have h1 : m + 1 ≤ 2 ^ (m + 1) := (Nat.lt_two_pow_self (n := m + 1)).le
    have h2 : 2 ^ (m + 3) = 4 * 2 ^ (m + 1) := by rw [show m + 3 = (m + 1) + 2 by omega, pow_add]; ring
    dsimp [K]
    omega
  have hbig_m : K ^ 2 * m ≤ H := by
    have h1 : m ≤ 2 ^ m := (Nat.lt_two_pow_self (n := m)).le
    have h2 : K ^ 2 * m ≤ 2 ^ (3 * m + 6) := by
      calc
        K ^ 2 * m ≤ (2 ^ (m + 3)) ^ 2 * 2 ^ m :=
          Nat.mul_le_mul (Nat.pow_le_pow_left hK_le_pow 2) h1
        _ = 2 ^ (3 * m + 6) := by rw [← pow_mul, ← pow_add]; congr 1; ring
    have h3 : 2 ^ (3 * m + 6) ≤ 2 ^ (k - 2) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hKc : H ≤ K * c := by
    have h4c0 : H ≤ 4 * c₀ := by dsimp [c₀]; omega
    have hmc : c₀ ≤ (m + 1) * c := by
      dsimp [c]
      have hdm := Nat.div_add_mod (c₀ + m) (m + 1)
      have hmod : (c₀ + m) % (m + 1) < m + 1 := Nat.mod_lt _ (by omega)
      omega
    dsimp [K]
    nlinarith
  have hc_pos : 0 < c := by
    have hH_pos : 0 < H := by
      have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by decide)
      omega
    nlinarith
  have hP₀_pos : 1 ≤ P₀ := by dsimp [P₀]; omega
  have hH_lt_P₀ : H < P₀ := by
    have hH_pos : 0 < H := by
      have : 1 ≤ 2 ^ (k - 2) := Nat.one_le_pow _ _ (by decide)
      omega
    dsimp [P₀]
    omega
  have hBm_lt_P₀ : B m < P₀ := by
    have hBm_eq : B m = 2 ^ k := by
      dsimp [B]
      congr 1
      have : m * k + m - 1 = m * k + (m - 1) := by omega
      rw [this, Nat.mul_add_div (by omega : 0 < m), Nat.div_eq_of_lt (by omega : m - 1 < m), add_zero]
    rw [hBm_eq]
    dsimp [P₀]
    omega
  have hB1_eq : B 1 = 2 ^ (m * k) := by
    dsimp [B]
    simp
  have hIoo_eq : Ioo 0 (2 ^ k / 2) = Icc 1 H := by
    ext j
    simp only [mem_Ioo, mem_Icc]
    have hpos : 1 ≤ 2 ^ k / 2 := by
      rw [hpow_half]
      exact Nat.one_le_pow _ _ (by decide)
    omega
  -- Define prime buckets covering all primes in (P₀, 16 * A^2)
  let W_top := (range (16 * A ^ 2)).filter (fun p => p.Prime ∧ 2 ^ (m * k) < p)
  let W_2b := (range (2 ^ (m * k) + 1)).filter (fun p => p.Prime ∧ max P₀ (2 ^ q) < p)
  let W_2a := (range (min (2 ^ q) (2 ^ (m * k)) + 1)).filter (fun p => p.Prime ∧ max P₀ (B 2) < p)
  let W_mid (r : ℕ) := (range (B (r - 1) + 1)).filter (fun p => p.Prime ∧ max P₀ (B r) < p)
  let cov (W : Finset ℕ) (v : ℕ) : Finset ℕ :=
    (Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)
  let S_top := smoothBad.filter (fun v => c ≤ (cov W_top v).card)
  let S_2b := smoothBad.filter (fun v => c ≤ (cov W_2b v).card)
  let S_2a := smoothBad.filter (fun v => c ≤ (cov W_2a v).card)
  let S_mid (r : ℕ) := smoothBad.filter (fun v => c ≤ (cov (W_mid r) v).card)
  -- Pigeonhole decomposition of smoothBad into the m + 1 buckets
  have hdecomp : smoothBad ⊆ S_top ∪ S_2b ∪ S_2a ∪ (Icc 3 m).biUnion S_mid := by
    intro v hv
    let smallPred : ℕ → Prop := fun j => ∃ p : ℕ, p.Prime ∧ p ≤ P₀ ∧ p ^ 2 ∣ v + j
    let A_small := (Icc 1 H).filter smallPred
    let A_large := (Icc 1 H).filter (fun j => ¬ smallPred j)
    have hsplit : A_small.card + A_large.card = H := by
      have h := card_filter_add_card_filter_not (s := Icc 1 H) (p := smallPred)
      simpa [A_small, A_large, Nat.card_Icc] using h
    have hsm : 4 * A_small.card ≤ 3 * H := by
      have h0 := small_prime_cover_le v H hlogH
      have hcard_eq : A_small.card =
          ((Icc 1 H).filter (fun j => ∃ p : ℕ, p.Prime ∧ p ≤ 20 * H ∧ p ^ 2 ∣ v + j)).card := by
        apply congrArg Finset.card
        ext j
        simp only [A_small, smallPred, P₀, mem_filter]
      rw [hcard_eq]
      exact h0
    have hc0_le : c₀ ≤ A_large.card := by dsimp [c₀]; omega
    have hA_sub : A_large ⊆ cov W_top v ∪ cov W_2b v ∪ cov W_2a v ∪
        (Icc 3 m).biUnion (fun r => cov (W_mid r) v) := by
      intro j hj
      have hjIcc : j ∈ Icc 1 H := (mem_filter.mp hj).1
      have hjNot : ¬ smallPred j := (mem_filter.mp hj).2
      have hjIoo : j ∈ Ioo 0 (2 ^ k / 2) := by rw [hIoo_eq]; exact hjIcc
      obtain ⟨p, hp, hdvd, hsmooth⟩ := hsb_prop v hv j hjIoo
      have hP₀_lt : P₀ < p := by
        by_contra hle
        exact hjNot ⟨p, hp, Nat.le_of_not_lt hle, hdvd⟩
      have hA1 : 1 ≤ A := Nat.one_le_pow _ _ (Nat.one_le_pow _ _ (by decide))
      have hp_lt : p < 16 * A ^ 2 := smooth_lt_sixteen_sq hA1 hp.one_le hsmooth
      by_cases htop : 2 ^ (m * k) < p
      · apply mem_union_left
        apply mem_union_left
        apply mem_union_left
        exact mem_filter.mpr ⟨hjIcc, p, mem_filter.mpr ⟨mem_range.mpr hp_lt, hp, htop⟩, hdvd⟩
      · have hp_le_mk : p ≤ 2 ^ (m * k) := Nat.le_of_not_lt htop
        by_cases h2b : 2 ^ q < p
        · apply mem_union_left
          apply mem_union_left
          apply mem_union_right
          exact mem_filter.mpr ⟨hjIcc, p, mem_filter.mpr
            ⟨mem_range.mpr (by omega), hp, max_lt hP₀_lt h2b⟩, hdvd⟩
        · have hp_le_q : p ≤ 2 ^ q := Nat.le_of_not_lt h2b
          by_cases h2a : B 2 < p
          · apply mem_union_left
            apply mem_union_right
            exact mem_filter.mpr ⟨hjIcc, p, mem_filter.mpr
              ⟨mem_range.mpr (by omega), hp, max_lt hP₀_lt h2a⟩, hdvd⟩
          · have hp_le_B2 : p ≤ B 2 := Nat.le_of_not_lt h2a
            obtain ⟨r, hr, hBr_lt, hp_le_Br1⟩ :=
              exists_mid_bucket hm B (lt_trans hBm_lt_P₀ hP₀_lt) hp_le_B2
            apply mem_union_right
            refine mem_biUnion.mpr ⟨r, hr, mem_filter.mpr ⟨hjIcc, p, ?_, hdvd⟩⟩
            exact mem_filter.mpr ⟨mem_range.mpr (by omega), hp, max_lt hP₀_lt hBr_lt⟩
    have hcard_sum : A_large.card ≤ (cov W_top v).card + (cov W_2b v).card +
        (cov W_2a v).card + ∑ r ∈ Icc 3 m, (cov (W_mid r) v).card := by
      calc
        A_large.card ≤ (cov W_top v ∪ cov W_2b v ∪ cov W_2a v ∪
            (Icc 3 m).biUnion (fun r => cov (W_mid r) v)).card := card_le_card hA_sub
        _ ≤ (cov W_top v ∪ cov W_2b v ∪ cov W_2a v).card +
            ((Icc 3 m).biUnion (fun r => cov (W_mid r) v)).card := card_union_le _ _
        _ ≤ (cov W_top v ∪ cov W_2b v).card + (cov W_2a v).card +
            ∑ r ∈ Icc 3 m, (cov (W_mid r) v).card := by
              have h1 := card_union_le (cov W_top v ∪ cov W_2b v) (cov W_2a v)
              have h2 : ((Icc 3 m).biUnion (fun r => cov (W_mid r) v)).card ≤
                  ∑ r ∈ Icc 3 m, (cov (W_mid r) v).card := card_biUnion_le
              omega
        _ ≤ (cov W_top v).card + (cov W_2b v).card + (cov W_2a v).card +
            ∑ r ∈ Icc 3 m, (cov (W_mid r) v).card := by
              have h1 := card_union_le (cov W_top v) (cov W_2b v)
              omega
    by_contra hnot
    simp only [mem_union, mem_biUnion, S_top, S_2b, S_2a, S_mid, mem_filter, not_or, not_exists,
      not_and] at hnot
    have hlt_top : (cov W_top v).card < c := Nat.lt_of_not_le (fun h => hnot.1.1.1 hv h)
    have hlt_2b : (cov W_2b v).card < c := Nat.lt_of_not_le (fun h => hnot.1.1.2 hv h)
    have hlt_2a : (cov W_2a v).card < c := Nat.lt_of_not_le (fun h => hnot.1.2 hv h)
    have hlt_mid : ∀ r ∈ Icc 3 m, (cov (W_mid r) v).card ≤ c - 1 := by
      intro r hr
      have : ¬ c ≤ (cov (W_mid r) v).card := fun h => hnot.2 r hr hv h
      omega
    have hsum_mid : ∑ r ∈ Icc 3 m, (cov (W_mid r) v).card ≤ (m - 2) * (c - 1) := by
      have hcard_Icc : (Icc 3 m).card = m - 2 := by
        rw [Nat.card_Icc]
        omega
      calc
        ∑ r ∈ Icc 3 m, (cov (W_mid r) v).card ≤ ∑ _r ∈ Icc 3 m, (c - 1) := sum_le_sum hlt_mid
        _ = (Icc 3 m).card * (c - 1) := by rw [sum_const, smul_eq_mul]
        _ = (m - 2) * (c - 1) := by rw [hcard_Icc]
    have htot_lt : A_large.card ≤ (m + 1) * (c - 1) := by
      have : (m + 1) * (c - 1) = 3 * (c - 1) + (m - 2) * (c - 1) := by
        have h1 : m + 1 = 3 + (m - 2) := by omega
        rw [h1, add_mul]
      omega
    have hbound_c : (m + 1) * (c - 1) < c₀ := mul_pred_div_lt c₀ m hc_pos
    omega
  -- Cardinality split across the m + 1 buckets
  have hcard_tot : (smoothBad.card : ℝ) ≤ (S_top.card : ℝ) + (S_2b.card : ℝ) +
      (S_2a.card : ℝ) + ∑ r ∈ Icc 3 m, (S_mid r).card := by
    have hnat : smoothBad.card ≤ S_top.card + S_2b.card + S_2a.card +
        ∑ r ∈ Icc 3 m, (S_mid r).card := by
      calc
        smoothBad.card ≤ (S_top ∪ S_2b ∪ S_2a ∪ (Icc 3 m).biUnion S_mid).card :=
          card_le_card hdecomp
        _ ≤ (S_top ∪ S_2b ∪ S_2a).card + ((Icc 3 m).biUnion S_mid).card := card_union_le _ _
        _ ≤ (S_top ∪ S_2b).card + S_2a.card + ∑ r ∈ Icc 3 m, (S_mid r).card := by
              have h1 := card_union_le (S_top ∪ S_2b) S_2a
              have h2 : ((Icc 3 m).biUnion S_mid).card ≤ ∑ r ∈ Icc 3 m, (S_mid r).card :=
                card_biUnion_le
              omega
        _ ≤ S_top.card + S_2b.card + S_2a.card + ∑ r ∈ Icc 3 m, (S_mid r).card := by
              have h1 := card_union_le S_top S_2b
              omega
    exact_mod_cast hnat
  -- Bound 1: S_top (r = 1, zero +1 error term)
  have hbound_top : ((2 : ℝ) ^ m) ^ k * (S_top.card : ℝ) ≤ 4 * (K : ℝ) * x := by
    have hW_pos : ∀ p ∈ W_top, 0 < p := fun p hp => (mem_filter.mp hp).2.1.pos
    have hW_inv : ∑ p ∈ W_top, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / ((2 ^ (m * k) : ℕ) : ℝ) := by
      have hsubW : W_top ⊆ Ioo (2 ^ (m * k)) (16 * A ^ 2) := by
        intro p hp
        have h := mem_filter.mp hp
        exact mem_Ioo.mpr ⟨h.2.2, mem_range.mp h.1⟩
      calc
        ∑ p ∈ W_top, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ ∑ n ∈ Ioo ((2 : ℕ) ^ (m * k)) (16 * A ^ 2), (1 : ℝ) / (n : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsubW (fun _ _ _ => by positivity)
        _ ≤ 1 / ((2 ^ (m * k) : ℕ) : ℝ) :=
              sum_inv_sq_Ioo_real_le (2 ^ (m * k)) (16 * A ^ 2) (Nat.one_le_pow _ _ (by decide))
    have hbd := top_bucket_bound N H (2 ^ (m * k)) c K W_top S_top
      (Nat.one_le_pow _ _ (by decide)) hc_pos hKc hW_pos hW_inv
      (fun v hv => hsb_sub (mem_filter.mp hv).1) (fun v hv => (mem_filter.mp hv).2)
    have h2mk_pos : (0 : ℝ) < ((2 ^ (m * k) : ℕ) : ℝ) := by positivity
    have h2mk_eq : ((2 : ℝ) ^ m) ^ k = ((2 ^ (m * k) : ℕ) : ℝ) := by
      rw [← pow_mul]
      norm_cast
    calc
      ((2 : ℝ) ^ m) ^ k * (S_top.card : ℝ)
          ≤ ((2 : ℝ) ^ m) ^ k * ((K : ℝ) * ((N + H : ℕ) : ℝ) / ((2 ^ (m * k) : ℕ) : ℝ)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = (K : ℝ) * ((N + H : ℕ) : ℝ) := by
            rw [h2mk_eq]
            field_simp [h2mk_pos.ne']
      _ ≤ (K : ℝ) * (4 * x) := mul_le_mul_of_nonneg_left hNH_le_4x (by positivity)
      _ = 4 * (K : ℝ) * x := by ring
  -- Bound 2: S_mid r for r in Icc 3 m (multi-bucket CRT)
  have hbound_mid : ∀ r ∈ Icc 3 m,
      ((2 : ℝ) ^ m) ^ k * ((S_mid r).card : ℝ) ≤
        ((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x := by
    intro r hr
    have hr3 : 3 ≤ r := (mem_Icc.mp hr).1
    have hrm : r ≤ m := (mem_Icc.mp hr).2
    have hBr_pos : 1 ≤ B r := Nat.one_le_pow _ _ (by decide)
    have hbig_r : K ^ 2 * r ≤ H := le_trans (Nat.mul_le_mul_left (K ^ 2) hrm) hbig_m
    have hW_prime : ∀ p ∈ W_mid r, p.Prime ∧ P₀ < p := by
      intro p hp
      have h := (mem_filter.mp hp).2
      exact ⟨h.1, lt_of_le_of_lt (le_max_left _ _) h.2⟩
    have hW_card : (W_mid r).card ≤ B (r - 1) := by
      have hsubW : W_mid r ⊆ Icc 1 (B (r - 1)) := by
        intro p hp
        have h := mem_filter.mp hp
        exact mem_Icc.mpr ⟨h.2.1.one_le, by have := mem_range.mp h.1; omega⟩
      calc
        (W_mid r).card ≤ (Icc 1 (B (r - 1))).card := card_le_card hsubW
        _ = B (r - 1) := by simp
    have hW_inv : ∑ p ∈ W_mid r, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (B r : ℝ) := by
      have hsubW : W_mid r ⊆ Ioo (B r) (B (r - 1) + 1) := by
        intro p hp
        have h := mem_filter.mp hp
        exact mem_Ioo.mpr ⟨lt_of_le_of_lt (le_max_right _ _) h.2.2, mem_range.mp h.1⟩
      calc
        ∑ p ∈ W_mid r, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ ∑ n ∈ Ioo (B r) (B (r - 1) + 1), (1 : ℝ) / (n : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsubW (fun _ _ _ => by positivity)
        _ ≤ 1 / (B r : ℝ) := sum_inv_sq_Ioo_real_le (B r) (B (r - 1) + 1) hBr_pos
    have hbd := double_count_crt_bound r N H P₀ (B r) (B (r - 1)) c K (W_mid r) (S_mid r)
      hK_pos hBr_pos hH_lt_P₀ hKc hbig_r hW_prime hW_card hW_inv
      (fun v hv => hsb_sub (mem_filter.mp hv).1) (fun v hv => (mem_filter.mp hv).2)
    have hBr_pow : 2 ^ (m * k) ≤ (B r) ^ r := by
      dsimp [B]
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      have hdm := Nat.div_add_mod (m * k + r - 1) r
      have hmod : (m * k + r - 1) % r < r := Nat.mod_lt _ (by omega)
      rw [mul_comm ((m * k + r - 1) / r) r]
      omega
    have hBr1_exp : m * k + r * ((m * k + (r - 1) - 1) / (r - 1)) ≤ (3 * m - 1) * k + r :=
      mid_bucket_exp_le hm hr3
    have hmain_r : ((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B r : ℝ)) ^ r) ≤ 3 * x := by
      have hpos : (0 : ℝ) < (B r : ℝ) ^ r := pow_pos (Nat.cast_pos.mpr hBr_pos) r
      have hle_r : ((2 : ℝ) ^ m) ^ k ≤ (B r : ℝ) ^ r := by
        rw [← pow_mul]
        exact_mod_cast hBr_pow
      have hratio : ((2 : ℝ) ^ m) ^ k * (1 / (B r : ℝ)) ^ r ≤ 1 := by
        rw [one_div_pow, mul_one_div, div_le_one hpos]
        exact hle_r
      calc
        ((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B r : ℝ)) ^ r)
            = (N : ℝ) * (((2 : ℝ) ^ m) ^ k * (1 / (B r : ℝ)) ^ r) := by ring
        _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
        _ = (N : ℝ) := mul_one _
        _ ≤ 3 * x := hN_le_3x
    have herr_r : ((2 : ℝ) ^ m) ^ k * (B (r - 1) : ℝ) ^ r ≤ (2 : ℝ) ^ m * x := by
      have hnat : 2 ^ (m * k) * (B (r - 1)) ^ r ≤ 2 ^ r * ⌊x⌋₊ := by
        dsimp [B]
        rw [← pow_mul, ← pow_add, mul_comm ((m * k + (r - 1) - 1) / (r - 1)) r]
        calc
          2 ^ (m * k + r * ((m * k + (r - 1) - 1) / (r - 1)))
              ≤ 2 ^ ((3 * m - 1) * k + r) := Nat.pow_le_pow_right (by decide) hBr1_exp
          _ = 2 ^ r * 2 ^ ((3 * m - 1) * k) := by rw [pow_add, mul_comm]
          _ ≤ 2 ^ r * ⌊x⌋₊ := Nat.mul_le_mul_left _ hkx
      have hreal : ((2 : ℝ) ^ m) ^ k * (B (r - 1) : ℝ) ^ r ≤ (2 : ℝ) ^ r * (⌊x⌋₊ : ℝ) := by
        rw [← pow_mul]
        exact_mod_cast hnat
      have h2r_le : (2 : ℝ) ^ r ≤ (2 : ℝ) ^ m := pow_le_pow_right₀ (by norm_num) hrm
      calc
        ((2 : ℝ) ^ m) ^ k * (B (r - 1) : ℝ) ^ r ≤ (2 : ℝ) ^ r * (⌊x⌋₊ : ℝ) := hreal
        _ ≤ (2 : ℝ) ^ m * x := mul_le_mul h2r_le hfl_le (Nat.cast_nonneg _) (by positivity)
    have hKpow : ((K + 1 : ℕ) : ℝ) ^ r ≤ ((K + 1 : ℕ) : ℝ) ^ m :=
      pow_le_pow_right₀ (by exact_mod_cast (show 1 ≤ K + 1 by omega)) hrm
    calc
      ((2 : ℝ) ^ m) ^ k * ((S_mid r).card : ℝ)
          ≤ ((2 : ℝ) ^ m) ^ k * (((K + 1 : ℕ) : ℝ) ^ r *
              ((N : ℝ) * (1 / (B r : ℝ)) ^ r + (B (r - 1) : ℝ) ^ r)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = ((K + 1 : ℕ) : ℝ) ^ r *
            (((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B r : ℝ)) ^ r) +
             ((2 : ℝ) ^ m) ^ k * (B (r - 1) : ℝ) ^ r) := by ring
      _ ≤ ((K + 1 : ℕ) : ℝ) ^ m * (3 * x + (2 : ℝ) ^ m * x) :=
            mul_le_mul hKpow (add_le_add hmain_r herr_r) (by positivity) (by positivity)
      _ = ((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x := by ring
  have hbound_mid_sum : ((2 : ℝ) ^ m) ^ k * (∑ r ∈ Icc 3 m, ((S_mid r).card : ℝ)) ≤
      (m : ℝ) * ((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x := by
    rw [mul_sum]
    calc
      ∑ r ∈ Icc 3 m, ((2 : ℝ) ^ m) ^ k * ((S_mid r).card : ℝ)
          ≤ ∑ _r ∈ Icc 3 m, (((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x) :=
            sum_le_sum hbound_mid
      _ = ((Icc 3 m).card : ℝ) * (((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x) := by
            rw [sum_const, nsmul_eq_mul]
      _ ≤ (m : ℝ) * (((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x) := by
            have hle : ((Icc 3 m).card : ℝ) ≤ (m : ℝ) := by
              rw [Nat.card_Icc]
              exact_mod_cast (show m + 1 - 3 ≤ m by omega)
            exact mul_le_mul_of_nonneg_right hle (by positivity)
      _ = (m : ℝ) * ((K + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) * x := by ring
  -- Bound 3: S_2a (CRT r = 2)
  have hbound_2a : ((2 : ℝ) ^ m) ^ k * (S_2a.card : ℝ) ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * 4 * x := by
    have hB2_pos : 1 ≤ B 2 := Nat.one_le_pow _ _ (by decide)
    have hbig_2 : K ^ 2 * 2 ≤ H := le_trans (Nat.mul_le_mul_left (K ^ 2) (by omega : 2 ≤ m)) hbig_m
    have hW_prime : ∀ p ∈ W_2a, p.Prime ∧ P₀ < p := by
      intro p hp
      have h := (mem_filter.mp hp).2
      exact ⟨h.1, lt_of_le_of_lt (le_max_left _ _) h.2⟩
    have hW_card : W_2a.card ≤ 2 ^ q := by
      have hsubW : W_2a ⊆ Icc 1 (2 ^ q) := by
        intro p hp
        have h := mem_filter.mp hp
        have hlt := mem_range.mp h.1
        exact mem_Icc.mpr ⟨h.2.1.one_le, by omega⟩
      calc
        W_2a.card ≤ (Icc 1 (2 ^ q)).card := card_le_card hsubW
        _ = 2 ^ q := by simp
    have hW_inv : ∑ p ∈ W_2a, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (B 2 : ℝ) := by
      have hsubW : W_2a ⊆ Ioo (B 2) (min (2 ^ q) (2 ^ (m * k)) + 1) := by
        intro p hp
        have h := mem_filter.mp hp
        exact mem_Ioo.mpr ⟨lt_of_le_of_lt (le_max_right _ _) h.2.2, mem_range.mp h.1⟩
      calc
        ∑ p ∈ W_2a, (1 : ℝ) / (p : ℝ) ^ 2
            ≤ ∑ n ∈ Ioo (B 2) (min (2 ^ q) (2 ^ (m * k)) + 1), (1 : ℝ) / (n : ℝ) ^ 2 :=
              sum_le_sum_of_subset_of_nonneg hsubW (fun _ _ _ => by positivity)
        _ ≤ 1 / (B 2 : ℝ) := sum_inv_sq_Ioo_real_le (B 2) _ hB2_pos
    have hbd := double_count_crt_bound 2 N H P₀ (B 2) (2 ^ q) c K W_2a S_2a
      hK_pos hB2_pos hH_lt_P₀ hKc hbig_2 hW_prime hW_card hW_inv
      (fun v hv => hsb_sub (mem_filter.mp hv).1) (fun v hv => (mem_filter.mp hv).2)
    have hB2_sq : 2 ^ (m * k) ≤ (B 2) ^ 2 := by
      dsimp [B]
      rw [← pow_mul]
      apply Nat.pow_le_pow_right (by decide)
      omega
    have hmain_2 : ((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B 2 : ℝ)) ^ 2) ≤ 3 * x := by
      have hpos : (0 : ℝ) < (B 2 : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hB2_pos) 2
      have hle_2 : ((2 : ℝ) ^ m) ^ k ≤ (B 2 : ℝ) ^ 2 := by
        rw [← pow_mul]
        exact_mod_cast hB2_sq
      have hratio : ((2 : ℝ) ^ m) ^ k * (1 / (B 2 : ℝ)) ^ 2 ≤ 1 := by
        rw [one_div_pow, mul_one_div, div_le_one hpos]
        exact hle_2
      calc
        ((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B 2 : ℝ)) ^ 2)
            = (N : ℝ) * (((2 : ℝ) ^ m) ^ k * (1 / (B 2 : ℝ)) ^ 2) := by ring
        _ ≤ (N : ℝ) * 1 := mul_le_mul_of_nonneg_left hratio (Nat.cast_nonneg _)
        _ = (N : ℝ) := mul_one _
        _ ≤ 3 * x := hN_le_3x
    have herr_2 : ((2 : ℝ) ^ m) ^ k * ((2 ^ q : ℕ) : ℝ) ^ 2 ≤ x := by
      have hmk2q : m * k + 2 * q ≤ L := by
        dsimp [q]
        have hmk_le_L : m * k ≤ L := le_trans (Nat.mul_le_mul_right k (by omega)) hL_ge
        omega
      have hnat : 2 ^ (m * k) * (2 ^ q) ^ 2 ≤ ⌊x⌋₊ := by
        rw [← pow_mul, ← pow_add, mul_comm q 2]
        exact le_trans (Nat.pow_le_pow_right (by decide) hmk2q) h2L_le_fl
      have hreal : ((2 : ℝ) ^ m) ^ k * ((2 ^ q : ℕ) : ℝ) ^ 2 ≤ (⌊x⌋₊ : ℝ) := by
        rw [← pow_mul]
        exact_mod_cast hnat
      linarith only [hreal, hfl_le]
    calc
      ((2 : ℝ) ^ m) ^ k * (S_2a.card : ℝ)
          ≤ ((2 : ℝ) ^ m) ^ k * (((K + 1 : ℕ) : ℝ) ^ 2 *
              ((N : ℝ) * (1 / (B 2 : ℝ)) ^ 2 + ((2 ^ q : ℕ) : ℝ) ^ 2)) :=
            mul_le_mul_of_nonneg_left hbd (by positivity)
      _ = ((K + 1 : ℕ) : ℝ) ^ 2 *
            (((2 : ℝ) ^ m) ^ k * ((N : ℝ) * (1 / (B 2 : ℝ)) ^ 2) +
             ((2 : ℝ) ^ m) ^ k * ((2 ^ q : ℕ) : ℝ) ^ 2) := by ring
      _ ≤ ((K + 1 : ℕ) : ℝ) ^ 2 * (3 * x + x) :=
            mul_le_mul_of_nonneg_left (add_le_add hmain_2 herr_2) (by positivity)
      _ = ((K + 1 : ℕ) : ℝ) ^ 2 * 4 * x := by ring
  -- Bound 4: S_2b (dyadic geometric pigeonhole + quadratic uniqueness)
  have hNH_lt_8L : N + H < 8 * 2 ^ L := by
    have : 2 ^ (L + 1) = 2 * 2 ^ L := by rw [pow_succ]; ring
    omega
  have hbound_2b : ((2 : ℝ) ^ m) ^ k * (S_2b.card : ℝ) ≤
      1024 * (K : ℝ) ^ 2 * (2048 + 256) * x :=
    bucket_2b_bound m k N H c K L q x hm hk hK_pos hK_le_pow hc_pos hKc
      hH_ge_pow hH_lt_2k h2k_le_4H hL_ge h2L_le_x hNH_lt_8L rfl W_2b S_2b
      (fun p hp => by
        have h := mem_filter.mp hp
        exact ⟨h.2.1, lt_of_le_of_lt (le_max_right _ _) h.2.2, by have := mem_range.mp h.1; omega⟩)
      (fun v hv => hsb_sub (mem_filter.mp hv).1)
      (fun v hv => (mem_filter.mp hv).2)
  -- Combine all four bounds
  have hcomb : ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤
      ((2 : ℝ) ^ m) ^ k * (S_top.card : ℝ) + ((2 : ℝ) ^ m) ^ k * (S_2b.card : ℝ) +
      ((2 : ℝ) ^ m) ^ k * (S_2a.card : ℝ) +
      ((2 : ℝ) ^ m) ^ k * ∑ r ∈ Icc 3 m, ((S_mid r).card : ℝ) := by
    have h1 := mul_le_mul_of_nonneg_left hcard_tot (show (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ k by positivity)
    rw [Nat.cast_sum] at h1
    linarith only [h1]
  have hK_eq : (K : ℝ) = 4 * (m + 1 : ℝ) := by
    dsimp [K]
    push_cast
    ring
  have hK1_eq : ((K + 1 : ℕ) : ℝ) = ((4 * (m + 1) + 1 : ℕ) : ℝ) := rfl
  rw [hK_eq] at hbound_top hbound_2b
  rw [hK1_eq] at hbound_mid_sum hbound_2a
  linarith only [hcomb, hbound_top, hbound_mid_sum, hbound_2a, hbound_2b]

end OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1

open Filter Finset Classical in
theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro m hm
  let C_small : ℝ := 3 * ((2 : ℝ) ^ m) ^ (2570 + 8 * m)
  let C_large : ℝ :=
    4 * (4 * (m + 1) : ℝ) +
      (m : ℝ) * ((4 * (m + 1) + 1 : ℕ) : ℝ) ^ m * (3 + (2 : ℝ) ^ m) +
      ((4 * (m + 1) + 1 : ℕ) : ℝ) ^ 2 * 4 +
      1024 * (4 * (m + 1) : ℝ) ^ 2 * (2048 + 256)
  let C : ℝ := max C_small C_large
  refine ⟨C, by dsimp [C, C_small]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx5 k hkx
  dsimp only
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hgeneral : ∀ (S : Finset ℕ),
      S ⊆ range (2 * ⌊x⌋₊ + 5) →
      (∀ v ∈ S, ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)) →
      ((2 : ℝ) ^ m) ^ k * (S.card : ℝ) ≤ C * x := by
    intro S hS_sub hS_prop
    by_cases hk : k < 2570 + 8 * m
    · have hcard : (S.card : ℝ) ≤ 3 * x := by
        have h1 : S.card ≤ 2 * ⌊x⌋₊ + 5 := by
          calc
            S.card ≤ (range (2 * ⌊x⌋₊ + 5)).card := card_le_card hS_sub
            _ = 2 * ⌊x⌋₊ + 5 := card_range _
        have h2 : (S.card : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) + 5 := by exact_mod_cast h1
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
        linarith
      have hpow : ((2 : ℝ) ^ m) ^ k ≤ ((2 : ℝ) ^ m) ^ (2570 + 8 * m) :=
        pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_of_lt hk)
      calc
        ((2 : ℝ) ^ m) ^ k * (S.card : ℝ)
            ≤ ((2 : ℝ) ^ m) ^ (2570 + 8 * m) * (3 * x) :=
              mul_le_mul hpow hcard (by positivity) (by positivity)
        _ = C_small * x := by dsimp [C_small]; ring
        _ ≤ C * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
    · have hk_ge : 2570 + 8 * m ≤ k := Nat.le_of_not_lt hk
      have hbd := OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H3_R1_H1.sieve_bound_large_k
        m k hm hk_ge x hx5 hkx S hS_sub hS_prop
      exact hbd.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hx0)
  have hsub_any : ∀ (inst : DecidablePred (fun v => ∀ j ∈ Ioo 0 (2 ^ k / 2),
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1))),
      ((2 : ℝ) ^ m) ^ k * ((@Finset.filter _ _ inst (range (2 * ⌊x⌋₊ + 5))).card : ℝ) ≤ C * x := by
    intro inst
    exact hgeneral (@Finset.filter _ _ inst (range (2 * ⌊x⌋₊ + 5)))
      (@Finset.filter_subset _ _ inst _)
      (fun _ hv => ((@Finset.mem_filter _ _ inst _ _).mp hv).2)
  exact hsub_any _
