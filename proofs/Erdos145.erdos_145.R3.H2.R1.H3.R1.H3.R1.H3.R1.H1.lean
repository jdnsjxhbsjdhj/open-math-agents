import OMAReductions.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1
import Mathlib

/-!
Elementary polynomial-scale dyadic CRT sieve bound for smoothly-covered
non-squarefree intervals.

For any m >= 2, x >= 5, and dyadic scale k with 2^((m^2 + m) * k) <= floor x:
- Small scales k < 2570 + m are bounded trivially by 3 * (2^m)^(2570 + m) * x.
- Larger scales k >= 2570 + m have H = 2^(k - 1) - 1 >= 2^2568 and P0 = 20 * H.
  Primes p <= P0 cover at most 3 * H / 4 offsets in Icc 1 H (using sum 1/p^2 <= 1/2
  for p <= sqrt H and Chebyshev primorial bound for sqrt H < p <= P0).
  Hence every v in smoothBad leaves at least c = (H + 3) / 4 offsets covered by
  pairwise distinct primes in W = {p prime : P0 < p < A * (log2 p + 1)}, where
  A = (2^(k + 1))^m and |W| <= 32 * A by Chebyshev.
- Double-counting injective m-tuples of offsets j : Fin m -> Icc 1 H and applying
  the Chinese Remainder Theorem gives
    smoothBad.card * c.descFactorial m
      <= H.descFactorial m * (N * (1 / P0)^m + (32 * A)^m).
- Cancelling c.descFactorial m via H.descFactorial m <= 5^m * c.descFactorial m and
  multiplying by (2^m)^k yields (3 + (160 * 2^m)^m) * x using 2^((m^2 + m) * k) <= floor x.
-/
-- Credit: @bigdegenenergy

namespace OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H1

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

/-- Telescoping bound in ℝ for the sum of 1/n^2 over Ioo P B when P >= 1. -/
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

/-- Chebyshev bound on smooth primes: number of primes p < A * (log2 p + 1) is at most 32 * A. -/
private lemma smooth_prime_card_le (A : ℕ) (hA : 2 ≤ A) :
    ((range (16 * A ^ 2)).filter (fun p => p.Prime ∧ p < A * (Nat.log 2 p + 1))).card ≤
      32 * A := by
  let W := (range (16 * A ^ 2)).filter (fun p => p.Prime ∧ p < A * (Nat.log 2 p + 1))
  let SJ := (range (16 * A ^ 2)).filter (fun j => 1 ≤ j ∧ 2 ^ j < A * (j + 1))
  have h1_mem : 1 ∈ SJ := by
    refine mem_filter.mpr ⟨mem_range.mpr (by nlinarith), le_rfl, by omega⟩
  have hSJ_ne : SJ.Nonempty := ⟨1, h1_mem⟩
  let J := SJ.max' hSJ_ne
  have hJ_mem : J ∈ SJ := max'_mem SJ hSJ_ne
  have hJ1 : 1 ≤ J := (mem_filter.mp hJ_mem).2.1
  have hJ_lt : 2 ^ J < A * (J + 1) := (mem_filter.mp hJ_mem).2.2
  have hsub : W ⊆ (Icc 1 J).biUnion (fun j => (Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime) := by
    intro p hp
    have hp_lt : p < 16 * A ^ 2 := mem_range.mp (mem_filter.mp hp).1
    have hprime : p.Prime := (mem_filter.mp hp).2.1
    have hsm : p < A * (Nat.log 2 p + 1) := (mem_filter.mp hp).2.2
    have hlog1 : 1 ≤ Nat.log 2 p :=
      Nat.le_log_of_pow_le (by decide : 1 < 2) (by simpa using hprime.two_le)
    have hpow_le : 2 ^ Nat.log 2 p ≤ p := Nat.pow_log_le_self 2 hprime.ne_zero
    have hlog_lt_p : Nat.log 2 p < p := Nat.log_lt_self 2 hprime.ne_zero
    have hlog_mem : Nat.log 2 p ∈ SJ :=
      mem_filter.mpr ⟨mem_range.mpr (lt_trans hlog_lt_p hp_lt), hlog1, lt_of_le_of_lt hpow_le hsm⟩
    have hlog_le_J : Nat.log 2 p ≤ J := le_max' SJ (Nat.log 2 p) hlog_mem
    refine mem_biUnion.mpr ⟨Nat.log 2 p, mem_Icc.mpr ⟨hlog1, hlog_le_J⟩, ?_⟩
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨hpow_le,
      Nat.lt_pow_succ_log_self (by decide : 1 < 2) p⟩, hprime⟩
  have hcard_nat : W.card ≤ ∑ j ∈ Icc 1 J, ((Ico (2 ^ j) (2 ^ (j + 1))).filter Nat.Prime).card :=
    (card_le_card hsub).trans card_biUnion_le
  have hcard_q : (W.card : ℚ) ≤ 32 * (A : ℚ) := by
    have hJ_pos : (0 : ℚ) < (J : ℚ) := by positivity
    have hJ1q : (1 : ℚ) ≤ (J : ℚ) := by exact_mod_cast hJ1
    have h2J_le : (2 : ℚ) ^ J ≤ (A : ℚ) * ((J : ℚ) + 1) := by
      exact_mod_cast hJ_lt.le
    calc
      (W.card : ℚ)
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
      _ ≤ 16 * ((A : ℚ) * ((J : ℚ) + 1)) / (J : ℚ) := by
            apply div_le_div_of_nonneg_right _ hJ_pos.le
            linarith
      _ ≤ 32 * (A : ℚ) := by
            rw [div_le_iff₀ hJ_pos]
            have hA_nonneg : (0 : ℚ) ≤ (A : ℚ) := by positivity
            nlinarith
  exact_mod_cast hcard_q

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

/-- Cardinality of injective functions Fin m -> s equals s.card.descFactorial m. -/
private lemma card_filter_injective_piFinset {α : Type*} [DecidableEq α] :
    ∀ (m : ℕ) (s : Finset α),
      ((Fintype.piFinset (fun _ : Fin m => s)).filter Function.Injective).card =
        s.card.descFactorial m := by
  intro m
  induction m with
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
  | succ m ih =>
    intro s
    let LHS := (Fintype.piFinset (fun _ : Fin (m + 1) => s)).filter Function.Injective
    let RHS := s.sigma (fun x =>
      (Fintype.piFinset (fun _ : Fin m => s.erase x)).filter Function.Injective)
    have hbij : LHS.card = RHS.card := by
      refine card_bij (fun f _ => ⟨f 0, fun i : Fin m => f i.succ⟩) ?_ ?_ ?_
      · intro f hf
        have hf_pi : ∀ i : Fin (m + 1), f i ∈ s :=
          Fintype.mem_piFinset.mp (mem_filter.mp hf).1
        have hf_inj : Function.Injective f := (mem_filter.mp hf).2
        refine mem_sigma.mpr ⟨hf_pi 0, mem_filter.mpr ⟨Fintype.mem_piFinset.mpr ?_, ?_⟩⟩
        · intro i
          refine mem_erase.mpr ⟨?_, hf_pi i.succ⟩
          intro heq
          have := hf_inj heq
          exact Fin.succ_ne_zero i this
        · intro i j hij
          exact Fin.succ_injective m (hf_inj hij)
      · intro f1 _ f2 _ heq
        have h0 : f1 0 = f2 0 := congrArg Sigma.fst heq
        have htail : (fun i : Fin m => f1 i.succ) = (fun i : Fin m => f2 i.succ) := by
          simpa using (Sigma.mk.inj_iff.mp heq).2
        ext i
        refine Fin.cases h0 (fun j => congrFun htail j) i
      · intro p hp
        rcases p with ⟨x, g⟩
        have hx : x ∈ s := (mem_sigma.mp hp).1
        have hg_mem := (mem_sigma.mp hp).2
        have hg_pi : ∀ i : Fin m, g i ∈ s.erase x :=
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
        ((Fintype.piFinset (fun _ : Fin m => s.erase x)).filter Function.Injective).card =
        ∑ _x ∈ s, (s.card - 1).descFactorial m := by
      apply sum_congr rfl
      intro x hx
      rw [ih (s.erase x), card_erase_of_mem hx]
    rw [hsum, sum_const, smul_eq_mul]
    cases hs : s.card with
    | zero =>
      rw [Nat.zero_mul, Nat.zero_descFactorial_succ]
    | succ n =>
      simpa [Nat.succ_sub_one] using (Nat.succ_descFactorial_succ n m).symm

/-- Falling factorial comparison: if H <= 4 * c and 16 * m <= H then H.descFactorial m <= 5^m * c.descFactorial m. -/
private lemma descFactorial_le_five_pow_mul (H c m : ℕ) (h4c : H ≤ 4 * c) (h16m : 16 * m ≤ H) :
    H.descFactorial m ≤ 5 ^ m * c.descFactorial m ∧ 0 < c.descFactorial m := by
  have haux : ∀ r : ℕ, r ≤ m →
      H.descFactorial r ≤ 5 ^ r * c.descFactorial r ∧ 0 < c.descFactorial r := by
    intro r
    induction r with
    | zero =>
      intro _
      simp
    | succ r ih =>
      intro hrm
      obtain ⟨hle, hpos⟩ := ih (by omega)
      have hfactor : H - r ≤ 5 * (c - r) := by omega
      have hcr_pos : 0 < c - r := by omega
      constructor
      · rw [Nat.descFactorial_succ, Nat.descFactorial_succ, pow_succ]
        calc
          (H - r) * H.descFactorial r
              ≤ (5 * (c - r)) * (5 ^ r * c.descFactorial r) := Nat.mul_le_mul hfactor hle
          _ = 5 ^ r * 5 * ((c - r) * c.descFactorial r) := by ring
      · rw [Nat.descFactorial_succ]
        exact Nat.mul_pos hcr_pos hpos
  exact haux m le_rfl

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
private lemma crt_fiber_card_le {m N : ℕ} (j : Fin m → ℕ) (p : Fin m → ℕ)
    (hprime : ∀ i, (p i).Prime) (hinj : Function.Injective p) :
    ((range N).filter (fun v => ∀ i : Fin m, (p i) ^ 2 ∣ v + j i)).card ≤
      N / (∏ i : Fin m, (p i) ^ 2) + 1 := by
  let M := ∏ i : Fin m, (p i) ^ 2
  have hMpos : 0 < M := prod_pos fun i _ => pow_pos (hprime i).pos 2
  set F := (range N).filter (fun v => ∀ i : Fin m, (p i) ^ 2 ∣ v + j i)
  by_cases hne : F.Nonempty
  · let v0 := F.min' hne
    have hv0_mem : v0 ∈ F := min'_mem F hne
    have hv0_dvd : ∀ i : Fin m, (p i) ^ 2 ∣ v0 + j i := (mem_filter.mp hv0_mem).2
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
        have hv1_dvd : ∀ i : Fin m, (p i) ^ 2 ∣ v1 + j i := (mem_filter.mp hv1).2
        have hv2_dvd : ∀ i : Fin m, (p i) ^ 2 ∣ v2 + j i := (mem_filter.mp hv2).2
        have hcop : ∀ i ∈ (univ : Finset (Fin m)), ∀ l ∈ (univ : Finset (Fin m)),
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

/-- Abstract double-counting CRT bound with opaque parameters to avoid whnf unfolding. -/
private lemma double_count_crt_bound (m N H P₀ M c : ℕ)
    (W smoothBad : Finset ℕ)
    (hP₀_pos : 1 ≤ P₀)
    (hH_lt_P₀ : H < P₀)
    (h4c : H ≤ 4 * c)
    (h16m : 16 * m ≤ H)
    (hW_prime : ∀ p ∈ W, p.Prime ∧ P₀ < p)
    (hW_card : W.card ≤ M)
    (hW_inv : ∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (P₀ : ℝ))
    (hsb_sub : smoothBad ⊆ range N)
    (hSv_card : ∀ v ∈ smoothBad,
      c ≤ ((Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)).card) :
    (smoothBad.card : ℝ) ≤
      (5 : ℝ) ^ m * ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m) := by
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
  let InjJ := (Fintype.piFinset (fun _ : Fin m => Icc 1 H)).filter Function.Injective
  let InjJv (v : ℕ) := (Fintype.piFinset (fun _ : Fin m => Sv v)).filter Function.Injective
  let InjW := (Fintype.piFinset (fun _ : Fin m => W)).filter Function.Injective
  let Fiber (j p : Fin m → ℕ) := (range N).filter (fun v => ∀ i : Fin m, (p i) ^ 2 ∣ v + j i)
  let LHS := smoothBad.sigma InjJv
  let RHS := InjJ.sigma (fun j => InjW.sigma (fun p => Fiber j p))
  have hcount : LHS.card ≤ RHS.card := by
    refine card_le_card_of_injOn (fun x => ⟨x.2, ⟨fun i => wit x.1 (x.2 i), x.1⟩⟩) ?_ ?_
    · rintro ⟨v, j⟩ hmem
      have hv : v ∈ smoothBad := (mem_sigma.mp hmem).1
      have hj_mem : j ∈ InjJv v := (mem_sigma.mp hmem).2
      have hj_pi : ∀ i : Fin m, j i ∈ Sv v :=
        Fintype.mem_piFinset.mp (mem_filter.mp hj_mem).1
      have hj_inj : Function.Injective j := (mem_filter.mp hj_mem).2
      refine mem_sigma.mpr ⟨?_, mem_sigma.mpr ⟨?_, ?_⟩⟩
      · exact mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
          (fun i => (mem_filter.mp (hj_pi i)).1), hj_inj⟩
      · refine mem_filter.mpr ⟨Fintype.mem_piFinset.mpr
          (fun i => (hwit_spec v (j i) (hj_pi i)).1), ?_⟩
        intro i1 i2 heq
        exact hj_inj (hwit_inj v (j i1) (j i2) (hj_pi i1) (hj_pi i2) heq)
      · exact mem_filter.mpr ⟨hsb_sub hv, fun i => (hwit_spec v (j i) (hj_pi i)).2⟩
    · rintro ⟨v1, j1⟩ _ ⟨v2, j2⟩ _ heq
      have hj : j1 = j2 := congrArg Sigma.fst heq
      have hv : v1 = v2 := congrArg (fun z => z.2.2) heq
      cases hj
      cases hv
      rfl
  have hLHS_lb : smoothBad.card * c.descFactorial m ≤ LHS.card := by
    rw [card_sigma]
    calc
      smoothBad.card * c.descFactorial m = ∑ _v ∈ smoothBad, c.descFactorial m := by
        rw [sum_const, smul_eq_mul]
      _ ≤ ∑ v ∈ smoothBad, (InjJv v).card := by
        apply sum_le_sum
        intro v hv
        rw [card_filter_injective_piFinset m (Sv v)]
        exact Nat.descFactorial_le m (hSv_card v hv)
  have hRHS_ub : (RHS.card : ℝ) ≤
      (H.descFactorial m : ℝ) * ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m) := by
    have hsigma : RHS.card = ∑ j ∈ InjJ, ∑ p ∈ InjW, (Fiber j p).card := by
      simp only [RHS, card_sigma]
    have hInjJ_card : InjJ.card = H.descFactorial m := by
      rw [card_filter_injective_piFinset m (Icc 1 H), Nat.card_Icc]
      simp
    have hinner : ∀ j ∈ InjJ,
        (∑ p ∈ InjW, ((Fiber j p).card : ℝ)) ≤
          (N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m := by
      intro j _
      have hterm : ∀ p ∈ InjW,
          ((Fiber j p).card : ℝ) ≤
            (N : ℝ) * (∏ i : Fin m, (1 : ℝ) / (p i : ℝ) ^ 2) + 1 := by
        intro p hp
        have hp_pi : ∀ i : Fin m, p i ∈ W :=
          Fintype.mem_piFinset.mp (mem_filter.mp hp).1
        have hp_inj : Function.Injective p := (mem_filter.mp hp).2
        have hp_prime : ∀ i : Fin m, (p i).Prime :=
          fun i => (hW_prime (p i) (hp_pi i)).1
        have hcrt := crt_fiber_card_le (N := N) j p hp_prime hp_inj
        have hcrt_r : ((Fiber j p).card : ℝ) ≤
            ((N / (∏ i : Fin m, (p i) ^ 2) : ℕ) : ℝ) + 1 := by
          exact_mod_cast hcrt
        have hM_pos : (0 : ℝ) < (∏ i : Fin m, ((p i : ℝ) ^ 2)) :=
          prod_pos fun i _ => pow_pos (Nat.cast_pos.mpr (hp_prime i).pos) 2
        have hdiv_le : ((N / (∏ i : Fin m, (p i) ^ 2) : ℕ) : ℝ) ≤
            (N : ℝ) / (∏ i : Fin m, ((p i : ℝ) ^ 2)) := by
          rw [le_div_iff₀ hM_pos]
          have h1 : (N / (∏ i : Fin m, (p i) ^ 2)) * (∏ i : Fin m, (p i) ^ 2) ≤ N :=
            Nat.div_mul_le_self N _
          exact_mod_cast h1
        have hprod_eq : (N : ℝ) / (∏ i : Fin m, ((p i : ℝ) ^ 2)) =
            (N : ℝ) * (∏ i : Fin m, (1 : ℝ) / (p i : ℝ) ^ 2) := by
          rw [div_eq_mul_inv, ← prod_inv_distrib]
          congr 1
          apply prod_congr rfl
          intro i _
          ring
        linarith
      calc
        ∑ p ∈ InjW, ((Fiber j p).card : ℝ)
            ≤ ∑ p ∈ InjW, ((N : ℝ) * (∏ i : Fin m, (1 : ℝ) / (p i : ℝ) ^ 2) + 1) :=
              sum_le_sum hterm
        _ = (N : ℝ) * (∑ p ∈ InjW, ∏ i : Fin m, (1 : ℝ) / (p i : ℝ) ^ 2) + (InjW.card : ℝ) := by
              rw [sum_add_distrib, ← mul_sum, sum_const, nsmul_eq_mul, mul_one]
        _ ≤ (N : ℝ) * (∑ p ∈ Fintype.piFinset (fun _ : Fin m => W),
              ∏ i : Fin m, (1 : ℝ) / (p i : ℝ) ^ 2) +
              ((Fintype.piFinset (fun _ : Fin m => W)).card : ℝ) := by
              have h1 : (∑ p ∈ InjW, ∏ i : Fin m, (1 : ℝ) / (p i : ℝ) ^ 2) ≤
                  ∑ p ∈ Fintype.piFinset (fun _ : Fin m => W),
                    ∏ i : Fin m, (1 : ℝ) / (p i : ℝ) ^ 2 :=
                sum_le_sum_of_subset_of_nonneg
                  (filter_subset Function.Injective (Fintype.piFinset (fun _ : Fin m => W)))
                  (fun p _ _ => prod_nonneg fun i _ => by positivity)
              have h2 : (InjW.card : ℝ) ≤ ((Fintype.piFinset (fun _ : Fin m => W)).card : ℝ) :=
                Nat.cast_le.mpr (card_filter_le _ _)
              have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
              linarith
        _ = (N : ℝ) * (∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2) ^ m + (W.card : ℝ) ^ m := by
              have hsp := Finset.sum_pow' (s := W) (f := fun p : ℕ => (1 : ℝ) / (p : ℝ) ^ 2) (n := m)
              rw [← hsp, Fintype.card_piFinset_const, Nat.cast_pow]
        _ ≤ (N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m := by
              have h1 : (∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2) ^ m ≤ (1 / (P₀ : ℝ)) ^ m :=
                pow_le_pow_left₀ (sum_nonneg fun _ _ => by positivity) hW_inv m
              have h2 : (W.card : ℝ) ^ m ≤ (M : ℝ) ^ m :=
                pow_le_pow_left₀ (Nat.cast_nonneg W.card) (Nat.cast_le.mpr hW_card) m
              have h3 := mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg N)
              linarith
    rw [hsigma, Nat.cast_sum]
    calc
      ∑ j ∈ InjJ, ((∑ p ∈ InjW, (Fiber j p).card : ℕ) : ℝ)
          = ∑ j ∈ InjJ, ∑ p ∈ InjW, ((Fiber j p).card : ℝ) := by
            apply sum_congr rfl
            intro j _
            rw [Nat.cast_sum]
      _ ≤ ∑ _j ∈ InjJ, ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m) :=
            sum_le_sum hinner
      _ = (InjJ.card : ℝ) * ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m) := by
            rw [sum_const, nsmul_eq_mul]
      _ = (H.descFactorial m : ℝ) * ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m) := by
            rw [hInjJ_card]
  obtain ⟨hdesc_le, hc_pos⟩ := descFactorial_le_five_pow_mul H c m h4c h16m
  have hc_pos_r : (0 : ℝ) < (c.descFactorial m : ℝ) := Nat.cast_pos.mpr hc_pos
  have h1 : (smoothBad.card : ℝ) * (c.descFactorial m : ℝ) ≤ (RHS.card : ℝ) := by
    rw [← Nat.cast_mul]
    exact Nat.cast_le.mpr (hLHS_lb.trans hcount)
  have h2 : (H.descFactorial m : ℝ) ≤ (5 : ℝ) ^ m * (c.descFactorial m : ℝ) := by
    have h2' := Nat.cast_le (α := ℝ).mpr hdesc_le
    simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat] using h2'
  have hnn : (0 : ℝ) ≤ (N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m := by positivity
  have h3 : (smoothBad.card : ℝ) * (c.descFactorial m : ℝ) ≤
      ((5 : ℝ) ^ m * ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m)) *
        (c.descFactorial m : ℝ) := by
    calc
      (smoothBad.card : ℝ) * (c.descFactorial m : ℝ)
          ≤ (H.descFactorial m : ℝ) *
              ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m) := h1.trans hRHS_ub
      _ ≤ ((5 : ℝ) ^ m * (c.descFactorial m : ℝ)) *
              ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m) :=
            mul_le_mul_of_nonneg_right h2 hnn
      _ = ((5 : ℝ) ^ m * ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m + (M : ℝ) ^ m)) *
            (c.descFactorial m : ℝ) := by ring
  exact le_of_mul_le_mul_right h3 hc_pos_r

/-- Main polynomial-scale CRT double-counting sieve bound for k >= 2570 + m. -/
lemma sieve_bound_large_k (m k : ℕ) (hm : 2 ≤ m) (hk : 2570 + m ≤ k)
    (x : ℝ) (hx5 : 5 ≤ x) (hkx : 2 ^ ((m ^ 2 + m) * k) ≤ ⌊x⌋₊)
    (smoothBad : Finset ℕ)
    (hsb_sub : smoothBad ⊆ range (2 * ⌊x⌋₊ + 5))
    (hsb_prop : ∀ v ∈ smoothBad, ∀ j ∈ Ioo 0 (2 ^ k / 2),
      ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)) :
    ((2 : ℝ) ^ m) ^ k * (smoothBad.card : ℝ) ≤ (3 + (160 * (2 : ℝ) ^ m) ^ m) * x := by
  let N := 2 * ⌊x⌋₊ + 5
  let H := 2 ^ k / 2 - 1
  let P₀ := 20 * H
  let A := (2 ^ (k + 1)) ^ m
  let c := (H + 3) / 4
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
    have h4 : 2 ^ 2568 + 1 ≤ 2 ^ (k - 1) := by
      calc
        2 ^ 2568 + 1 ≤ 2 ^ 2568 + 2 ^ 2568 := Nat.add_le_add_left h3 _
        _ = 2 ^ 2569 := h2.symm
        _ ≤ 2 ^ (k - 1) := h1
    omega
  have hH_ge_16m : 16 * m ≤ H := by
    have h1 : m < 2 ^ m := Nat.lt_two_pow_self
    have h2 : 2 ^ (m + 5) ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    have h3 : 2 ^ (m + 5) = 32 * 2 ^ m := by rw [pow_add]; ring
    omega
  have h4c : H ≤ 4 * c := by omega
  have h4H_ge : 2 ^ k ≤ 4 * H := by
    have h1 : 2 ^ k = 2 * 2 ^ (k - 1) := by
      have : k = (k - 1) + 1 := by omega
      conv_lhs => rw [this, pow_succ]
      ring
    have h2 : 4 ≤ 2 ^ (k - 1) := by
      calc
        4 = 2 ^ 2 := by decide
        _ ≤ 2 ^ (k - 1) := Nat.pow_le_pow_right (by decide) (by omega)
    omega
  have hP₀_pos : 1 ≤ P₀ := by omega
  have hH_lt_P₀ : H < P₀ := by dsimp [P₀]; omega
  have hA2 : 2 ≤ A := by
    have h1 : 2 ≤ 2 ^ (k + 1) := Nat.le_self_pow (by omega) 2
    exact le_trans h1 (Nat.le_self_pow (by omega) (2 ^ (k + 1)))
  have hIoo_eq : Ioo 0 (2 ^ k / 2) = Icc 1 H := by
    ext j
    simp only [mem_Ioo, mem_Icc]
    have hpos : 1 ≤ 2 ^ k / 2 := by
      rw [hpow_half]
      exact Nat.one_le_pow _ _ (by decide)
    omega
  let W := (range (16 * A ^ 2)).filter
    (fun p => p.Prime ∧ P₀ < p ∧ p < A * (Nat.log 2 p + 1))
  have hW_prime : ∀ p ∈ W, p.Prime ∧ P₀ < p := by
    intro p hp
    have h := (mem_filter.mp hp).2
    exact ⟨h.1, h.2.1⟩
  have hW_card : W.card ≤ 32 * A := by
    have hsubW : W ⊆ (range (16 * A ^ 2)).filter
        (fun p => p.Prime ∧ p < A * (Nat.log 2 p + 1)) := by
      intro p hp
      have h := mem_filter.mp hp
      exact mem_filter.mpr ⟨h.1, h.2.1, h.2.2.2⟩
    exact (card_le_card hsubW).trans (smooth_prime_card_le A hA2)
  have hW_inv : ∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2 ≤ 1 / (P₀ : ℝ) := by
    have hsubW : W ⊆ Ioo P₀ (16 * A ^ 2) := by
      intro p hp
      have h := mem_filter.mp hp
      exact mem_Ioo.mpr ⟨h.2.2.1, mem_range.mp h.1⟩
    calc
      ∑ p ∈ W, (1 : ℝ) / (p : ℝ) ^ 2
          ≤ ∑ n ∈ Ioo P₀ (16 * A ^ 2), (1 : ℝ) / (n : ℝ) ^ 2 :=
            sum_le_sum_of_subset_of_nonneg hsubW (fun _ _ _ => by positivity)
      _ ≤ 1 / (P₀ : ℝ) := sum_inv_sq_Ioo_real_le P₀ (16 * A ^ 2) hP₀_pos
  have hSv_card : ∀ v ∈ smoothBad,
      c ≤ ((Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j)).card := by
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
    have hsubL : A_large ⊆ (Icc 1 H).filter (fun j => ∃ p ∈ W, p ^ 2 ∣ v + j) := by
      intro j hj
      have hjIcc : j ∈ Icc 1 H := (mem_filter.mp hj).1
      have hjNot : ¬ smallPred j := (mem_filter.mp hj).2
      have hjIoo : j ∈ Ioo 0 (2 ^ k / 2) := by rw [hIoo_eq]; exact hjIcc
      obtain ⟨p, hp, hdvd, hsmooth⟩ := hsb_prop v hv j hjIoo
      have hP₀_lt : P₀ < p := by
        by_contra hle
        exact hjNot ⟨p, hp, Nat.le_of_not_lt hle, hdvd⟩
      have hp_lt : p < 16 * A ^ 2 := smooth_lt_sixteen_sq (by omega) hp.one_le hsmooth
      exact mem_filter.mpr ⟨hjIcc, p, mem_filter.mpr ⟨mem_range.mpr hp_lt, hp, hP₀_lt, hsmooth⟩,
        hdvd⟩
    have hle := card_le_card hsubL
    omega
  have hsb_bound : (smoothBad.card : ℝ) ≤
      (5 : ℝ) ^ m * ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m + ((32 * A : ℕ) : ℝ) ^ m) :=
    double_count_crt_bound m N H P₀ (32 * A) c W smoothBad hP₀_pos hH_lt_P₀ h4c hH_ge_16m
      hW_prime hW_card hW_inv hsb_sub hSv_card
  -- Final assembly after multiplying by (2^m)^k
  have hmain : ((2 : ℝ) ^ m) ^ k * ((5 : ℝ) ^ m * ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m)) ≤ 3 * x := by
    have h5_le_P₀ : (5 : ℝ) * (2 : ℝ) ^ k ≤ (P₀ : ℝ) := by
      have : 5 * 2 ^ k ≤ P₀ := by
        dsimp [P₀]
        omega
      exact_mod_cast this
    have hP₀_pos_r : (0 : ℝ) < (P₀ : ℝ) := by exact_mod_cast hP₀_pos
    have hratio : ((2 : ℝ) ^ k * 5 / (P₀ : ℝ)) ≤ 1 := by
      rw [div_le_one hP₀_pos_r]
      linarith
    have hratio_m : ((2 : ℝ) ^ k * 5 / (P₀ : ℝ)) ^ m ≤ 1 := by
      calc
        ((2 : ℝ) ^ k * 5 / (P₀ : ℝ)) ^ m ≤ (1 : ℝ) ^ m :=
          pow_le_pow_left₀ (by positivity) hratio m
        _ = 1 := one_pow m
    have hN_le : (N : ℝ) ≤ 3 * x := by
      have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
      dsimp [N]
      push_cast
      linarith
    have halg : ((2 : ℝ) ^ m) ^ k * ((5 : ℝ) ^ m * ((N : ℝ) * (1 / (P₀ : ℝ)) ^ m)) =
        (N : ℝ) * ((2 : ℝ) ^ k * 5 / (P₀ : ℝ)) ^ m := by
      rw [← pow_mul, mul_comm m k, pow_mul, div_pow, div_pow, mul_pow, one_pow]
      ring
    rw [halg]
    calc
      (N : ℝ) * ((2 : ℝ) ^ k * 5 / (P₀ : ℝ)) ^ m ≤ (N : ℝ) * 1 :=
        mul_le_mul_of_nonneg_left hratio_m (by positivity)
      _ = (N : ℝ) := mul_one _
      _ ≤ 3 * x := hN_le
  have herr : ((2 : ℝ) ^ m) ^ k * ((5 : ℝ) ^ m * ((32 * A : ℕ) : ℝ) ^ m) ≤
      (160 * (2 : ℝ) ^ m) ^ m * x := by
    have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (by linarith)
    have hpow_le_x : (2 : ℝ) ^ ((m ^ 2 + m) * k) ≤ x := by
      have h1 : (2 : ℝ) ^ ((m ^ 2 + m) * k) ≤ (⌊x⌋₊ : ℝ) := by exact_mod_cast hkx
      linarith
    have hA_cast : ((32 * A : ℕ) : ℝ) = 32 * (2 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ k := by
      dsimp [A]
      push_cast
      rw [pow_succ, mul_pow, ← pow_mul, ← pow_mul, mul_comm k m]
      ring
    have halg : ((2 : ℝ) ^ m) ^ k * ((5 : ℝ) ^ m * ((32 * A : ℕ) : ℝ) ^ m) =
        (160 * (2 : ℝ) ^ m) ^ m * (2 : ℝ) ^ ((m ^ 2 + m) * k) := by
      rw [hA_cast, mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
      have hpow1 : (5 : ℝ) ^ m * ((32 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ m) = (160 * (2 : ℝ) ^ m) ^ m := by
        rw [mul_pow]
        have : (160 : ℝ) ^ m = (5 : ℝ) ^ m * (32 : ℝ) ^ m := by
          rw [← mul_pow]
          norm_num
        rw [this]
        ring
      have hpow2 : (2 : ℝ) ^ (m * k) * (2 : ℝ) ^ (m * k * m) = (2 : ℝ) ^ ((m ^ 2 + m) * k) := by
        rw [← pow_add]
        congr 1
        ring
      calc
        (2 : ℝ) ^ (m * k) * ((5 : ℝ) ^ m * ((32 : ℝ) ^ m * (2 : ℝ) ^ (m * m) * (2 : ℝ) ^ (m * k * m)))
            = ((5 : ℝ) ^ m * ((32 : ℝ) ^ m * ((2 : ℝ) ^ m) ^ m)) *
                ((2 : ℝ) ^ (m * k) * (2 : ℝ) ^ (m * k * m)) := by
              rw [← pow_mul]
              ring
        _ = (160 * (2 : ℝ) ^ m) ^ m * (2 : ℝ) ^ ((m ^ 2 + m) * k) := by rw [hpow1, hpow2]
    rw [halg]
    exact mul_le_mul_of_nonneg_left hpow_le_x (by positivity)
  have hcomb := mul_le_mul_of_nonneg_left hsb_bound (show (0 : ℝ) ≤ ((2 : ℝ) ^ m) ^ k by positivity)
  rw [mul_add, mul_add] at hcomb
  linarith

end OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H1

open Filter Finset Classical in
theorem OMA.solution : OMA.R_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1.H1 := by
  intro m hm
  let C : ℝ := max (3 * ((2 : ℝ) ^ m) ^ (2570 + m)) (3 + (160 * (2 : ℝ) ^ m) ^ m)
  refine ⟨C, by dsimp [C]; positivity, ?_⟩
  filter_upwards [eventually_ge_atTop (5 : ℝ)] with x hx5 k hkx
  dsimp only
  have hx0 : (0 : ℝ) ≤ x := by linarith
  have hgeneral : ∀ (S : Finset ℕ),
      S ⊆ range (2 * ⌊x⌋₊ + 5) →
      (∀ v ∈ S, ∀ j ∈ Ioo 0 (2 ^ k / 2),
        ∃ p : ℕ, p.Prime ∧ p ^ 2 ∣ v + j ∧ p < (2 ^ (k + 1)) ^ m * (Nat.log 2 p + 1)) →
      ((2 : ℝ) ^ m) ^ k * (S.card : ℝ) ≤ C * x := by
    intro S hS_sub hS_prop
    by_cases hk : k < 2570 + m
    · have hcard : (S.card : ℝ) ≤ 3 * x := by
        have h1 : S.card ≤ 2 * ⌊x⌋₊ + 5 := by
          calc
            S.card ≤ (range (2 * ⌊x⌋₊ + 5)).card := card_le_card hS_sub
            _ = 2 * ⌊x⌋₊ + 5 := card_range _
        have h2 : (S.card : ℝ) ≤ 2 * (⌊x⌋₊ : ℝ) + 5 := by exact_mod_cast h1
        have hfl : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le hx0
        linarith
      have hpow : ((2 : ℝ) ^ m) ^ k ≤ ((2 : ℝ) ^ m) ^ (2570 + m) :=
        pow_le_pow_right₀ (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (le_of_lt hk)
      calc
        ((2 : ℝ) ^ m) ^ k * (S.card : ℝ)
            ≤ ((2 : ℝ) ^ m) ^ (2570 + m) * (3 * x) :=
              mul_le_mul hpow hcard (by positivity) (by positivity)
        _ = (3 * ((2 : ℝ) ^ m) ^ (2570 + m)) * x := by ring
        _ ≤ C * x := mul_le_mul_of_nonneg_right (le_max_left _ _) hx0
    · have hk_ge : 2570 + m ≤ k := Nat.le_of_not_lt hk
      have hbd := OMA.P_Erdos145_erdos_145_R3_H2_R1_H3_R1_H3_R1_H3_R1_H1.sieve_bound_large_k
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
