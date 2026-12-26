import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib

-- Step ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point.R3.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1.H2: hypothesis H2 of reduction ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point.R3.H1.R1.H1.R1.H1.R1.H1.R1.H1.R1
-- Credit: @huurou
-- H2 := ∃ B : ℝ, 0 < B ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,     X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →     (1 / X) * ∫ x in X..(2 * X),       (countAvg h (weight X h) x - density X h) ^ 2 ≤       B * (logRatio h ^ 2 + scaleErr X)
-- Source: https://github.com/lefttosolve2/open-math-agents/blob/08651ab6f90f4636acc71f7b620aef6f1732fb7f/proofs/ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R2.H1.R1.H2.R1.H1.R1.H2.lean

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/main/proofs/ChowlaLiouvilleConjecture.chowla_liouville_conjecture.variants.averaged_two_point_uniform.R2.H1.R1.H2.R1.H1.R1.H3.lean
-- Credit: @bigdegenenergy
-- Credit: @siraustin
-- Credit: @longvvy

/-!
# Short-Interval Variance Estimate for the MRT Sifted Set (`H2`)

Proves the mean-square short-interval count estimate for the Matomäki–Radziwiłł–Tao
sifted set using 1D and 2D truncated Bonferroni sieves combined with CRT counting
and Mertens' estimates.
-/

open Finset Real MeasureTheory
open scoped ArithmeticFunction.omega ArithmeticFunction.vonMangoldt Classical

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

private def SieveBound : Prop :=
  ∃ C X₁ : ℝ, 0 < C ∧ ∀ X X₀ P₁ Q₁ : ℝ, X₁ ≤ X → Real.sqrt X ≤ X₀ → X₀ ≤ X → 10 < P₁ → P₁ < Q₁ →
    Q₁ ≤ Real.exp (Real.sqrt (Real.log X₀)) →
    let S : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤
        Real.exp (Real.sqrt (Real.log X₀)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j))}
    ∑ n ∈ Finset.Icc 1 ⌊X⌋₊, Sᶜ.indicator (fun _ => (1 : ℝ)) n ≤
      C * (Real.log P₁ / Real.log Q₁) * X

namespace SieveDev

/- ## Section 1: Mertens Estimates and 1D Bonferroni (adapted from H3) -/

private noncomputable def stirF (k : ℕ) : ℝ :=
  (k : ℝ) * log (k : ℝ) - (k : ℝ)

private lemma stirF_step_lower (k : ℕ) (hk : 1 ≤ k) :
    stirF k - stirF (k - 1) ≤ log (k : ℝ) := by
  rcases eq_or_lt_of_le hk with rfl | hk2
  · simp [stirF]
  · have hk1 : (1 : ℝ) ≤ (k - 1 : ℕ) := by exact_mod_cast (show 1 ≤ k - 1 by omega)
    have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
    have hkm1_pos : (0 : ℝ) < ((k - 1 : ℕ) : ℝ) := by positivity
    have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]
    have hlog : log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1 :=
      log_le_sub_one_of_pos (div_pos hk_pos hkm1_pos)
    have hmul : ((k - 1 : ℕ) : ℝ) * log ((k : ℝ) / ((k - 1 : ℕ) : ℝ)) ≤ 1 := by
      have h1 := mul_le_mul_of_nonneg_left hlog hkm1_pos.le
      have h2 : ((k - 1 : ℕ) : ℝ) * ((k : ℝ) / ((k - 1 : ℕ) : ℝ) - 1) = 1 := by
        field_simp [hkm1_pos.ne']
        linarith [hcast]
      linarith
    rw [log_div hk_pos.ne' hkm1_pos.ne'] at hmul
    unfold stirF
    rw [hcast] at hmul ⊢
    linarith

private lemma stirF_step_upper (k : ℕ) (hk : 1 ≤ k) :
    log (k : ℝ) ≤ stirF (k + 1) - stirF k := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hkp1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hlog : log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1 :=
    log_le_sub_one_of_pos (div_pos hk_pos hkp1_pos)
  have hmul : ((k + 1 : ℕ) : ℝ) * log ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ -1 := by
    have h1 := mul_le_mul_of_nonneg_left hlog hkp1_pos.le
    have h2 : ((k + 1 : ℕ) : ℝ) * ((k : ℝ) / ((k + 1 : ℕ) : ℝ) - 1) = -1 := by
      field_simp [hkp1_pos.ne']
      push_cast
      ring
    linarith
  rw [log_div hk_pos.ne' hkp1_pos.ne'] at hmul
  unfold stirF
  push_cast at hmul ⊢
  linarith

private lemma sum_log_bounds (N : ℕ) (hN : 1 ≤ N) :
    (N : ℝ) * log (N : ℝ) - (N : ℝ) ≤ ∑ n ∈ Icc 1 N, log (n : ℝ) ∧
    ∑ n ∈ Icc 1 N, log (n : ℝ) ≤ (N : ℝ) * log (N : ℝ) - (N : ℝ) + log (N : ℝ) + 2 := by
  have hlow : ∑ n ∈ Icc 1 N, (stirF n - stirF (n - 1)) ≤ ∑ n ∈ Icc 1 N, log (n : ℝ) :=
    sum_le_sum fun k hk => stirF_step_lower k (mem_Icc.mp hk).1
  have hhigh : ∑ n ∈ Icc 1 N, log (n : ℝ) ≤ ∑ n ∈ Icc 1 N, (stirF (n + 1) - stirF n) :=
    sum_le_sum fun k hk => stirF_step_upper k (mem_Icc.mp hk).1
  have htel1_all : ∀ M : ℕ, ∑ n ∈ Icc 1 M, (stirF n - stirF (n - 1)) = stirF M - stirF 0 := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih]
      simp only [Nat.add_sub_cancel]; ring
  have htel2_all : ∀ M : ℕ, ∑ n ∈ Icc 1 M, (stirF (n + 1) - stirF n) = stirF (M + 1) - stirF 1 := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      have hIcc : Icc 1 (m + 1) = insert (m + 1) (Icc 1 m) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [hIcc, sum_insert (by simp only [mem_Icc]; omega), ih]
      ring
  have htel1 := htel1_all N
  have htel2 := htel2_all N
  have hF0 : stirF 0 = 0 := by simp [stirF]
  have hF1 : stirF 1 = -1 := by simp [stirF]
  constructor
  · rw [htel1, hF0, sub_zero] at hlow
    exact hlow
  · rw [htel2, hF1] at hhigh
    have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
    have hlog_step : log ((N : ℝ) + 1) - log (N : ℝ) ≤ 1 / (N : ℝ) := by
      rw [← log_div (by positivity) hN_pos.ne']
      have := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < (N : ℝ) + 1) hN_pos)
      have hdiv : ((N : ℝ) + 1) / (N : ℝ) - 1 = 1 / (N : ℝ) := by field_simp [hN_pos.ne']; ring
      linarith
    have hN_mul : (N : ℝ) * (log ((N : ℝ) + 1) - log (N : ℝ)) ≤ 1 := by
      have := mul_le_mul_of_nonneg_left hlog_step hN_pos.le
      rwa [mul_one_div_cancel hN_pos.ne'] at this
    have h1N : (1 : ℝ) / (N : ℝ) ≤ 1 := by
      rw [div_le_one hN_pos]; exact_mod_cast hN
    unfold stirF at hhigh
    push_cast at hhigh
    nlinarith

private lemma sum_log_eq_sum_vonMangoldt_mul_div (N : ℕ) :
    ∑ n ∈ Icc 1 N, log (n : ℝ) = ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
  have h1 : ∑ n ∈ Icc 1 N, log (n : ℝ) =
      ∑ n ∈ Icc 1 N, ∑ d ∈ Icc 1 N, if d ∣ n then Λ d else 0 := by
    refine sum_congr rfl fun n hn => ?_
    have hn_pos : 0 < n := (mem_Icc.mp hn).1
    have hn_le : n ≤ N := (mem_Icc.mp hn).2
    rw [← ArithmeticFunction.vonMangoldt_sum, ← sum_filter]
    refine sum_congr ?_ fun _ _ => rfl
    ext d
    simp only [Nat.mem_divisors, mem_filter, mem_Icc]
    constructor
    · rintro ⟨hdn, -⟩
      exact ⟨⟨Nat.pos_of_dvd_of_pos hdn hn_pos, le_trans (Nat.le_of_dvd hn_pos hdn) hn_le⟩, hdn⟩
    · rintro ⟨-, hdn⟩
      exact ⟨hdn, hn_pos.ne'⟩
  rw [h1, sum_comm]
  refine sum_congr rfl fun d hd => ?_
  rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
  congr 1
  norm_cast
  have hd_pos : 0 < d := (mem_Icc.mp hd).1
  have hcard : ((Icc 1 N).filter (fun n => d ∣ n)).card = N / d := by
    have hbij : ((Icc 1 N).filter (fun n => d ∣ n)) = (Icc 1 (N / d)).image (fun k => d * k) := by
      ext n
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hn1, hnN⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0; push Not at hk0; interval_cases k; simp at hn1
        · exact (Nat.le_div_iff_mul_le hd_pos).mpr (by rw [mul_comm]; exact hnN)
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hd_pos hk1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hd_pos).mp hkdiv⟩,
          dvd_mul_right d k⟩
    rw [hbij, card_image_of_injective _ (mul_right_injective₀ hd_pos.ne'), Nat.card_Icc]
    exact Nat.add_sub_cancel (N / d) 1
  exact hcard

private lemma mertens_first_vonMangoldt (N : ℕ) (hN : 1 ≤ N) :
    |∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - log (N : ℝ)| ≤ 12 := by
  have hN_pos : (0 : ℝ) < (N : ℝ) := by positivity
  have hsum := sum_log_eq_sum_vonMangoldt_mul_div N
  have hbounds := sum_log_bounds N hN
  have hpsi : ∑ d ∈ Icc 1 N, Λ d ≤ (log 4 + 4) * (N : ℝ) := by
    have hEq : ∑ d ∈ Icc 1 N, Λ d = Chebyshev.psi (N : ℝ) := by
      rw [Chebyshev.psi, Nat.floor_natCast]
      refine sum_congr ?_ fun _ _ => rfl
      ext d; simp only [mem_Icc, mem_Ioc]; omega
    rw [hEq]
    exact Chebyshev.psi_le_const_mul_self hN_pos.le
  have hlog4 : log 4 ≤ 2 := by
    have h4 : (4 : ℝ) = (2 : ℝ) ^ 2 := by norm_num
    rw [h4, log_pow]
    push_cast
    have h2 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
      linarith
    linarith
  have hupper : ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) ≤
      (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by
    rw [mul_sum]
    refine sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := (mem_Icc.mp hd).1; positivity
    have hdiv_le : ((N / d : ℕ) : ℝ) ≤ (N : ℝ) / (d : ℝ) := by
      rw [le_div_iff₀ hd_pos]
      exact_mod_cast Nat.div_mul_le_self N d
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc Λ d * ((N / d : ℕ) : ℝ) ≤ Λ d * ((N : ℝ) / (d : ℝ)) :=
          mul_le_mul_of_nonneg_left hdiv_le hΛ
      _ = (N : ℝ) * (Λ d / (d : ℝ)) := by ring
  have hlower : (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - ∑ d ∈ Icc 1 N, Λ d ≤
      ∑ d ∈ Icc 1 N, Λ d * ((N / d : ℕ) : ℝ) := by
    rw [mul_sum, ← sum_sub_distrib]
    refine sum_le_sum fun d hd => ?_
    have hd_pos : (0 : ℝ) < (d : ℝ) := by
      have := (mem_Icc.mp hd).1; positivity
    have hdiv_ge : (N : ℝ) / (d : ℝ) - 1 ≤ ((N / d : ℕ) : ℝ) := by
      have h1 : N < (N / d + 1) * d := by
        have := Nat.div_add_mod N d
        have hmod : N % d < d := Nat.mod_lt N (mem_Icc.mp hd).1
        nlinarith
      have h2 : (N : ℝ) < (((N / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast h1
      have h3 : (N : ℝ) / (d : ℝ) < ((N / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr h2
      linarith
    have hΛ : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
    calc (N : ℝ) * (Λ d / (d : ℝ)) - Λ d = Λ d * ((N : ℝ) / (d : ℝ) - 1) := by ring
      _ ≤ Λ d * ((N / d : ℕ) : ℝ) := mul_le_mul_of_nonneg_left hdiv_ge hΛ
  have hlogN_le : log (N : ℝ) ≤ (N : ℝ) := by
    have := log_le_sub_one_of_pos hN_pos; linarith
  have h1 : (N : ℝ) * log (N : ℝ) - (N : ℝ) ≤ (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) := by
    linarith [hbounds.1, hsum, hupper]
  have h2 : (N : ℝ) * ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) ≤
      (N : ℝ) * log (N : ℝ) + 10 * (N : ℝ) := by
    have h2N : (2 : ℝ) ≤ 2 * (N : ℝ) := by
      have : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
      linarith
    nlinarith [hbounds.2, hsum, hlower, hpsi, hlog4, hlogN_le, h2N]
  rw [abs_le]
  constructor
  · have : (N : ℝ) * (-12) ≤ (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - log (N : ℝ)) := by
      nlinarith
    exact le_of_mul_le_mul_left this hN_pos
  · have : (N : ℝ) * (∑ d ∈ Icc 1 N, Λ d / (d : ℝ) - log (N : ℝ)) ≤ (N : ℝ) * 12 := by
      nlinarith
    exact le_of_mul_le_mul_left this hN_pos

private lemma sum_vonMangoldt_not_prime_div_le (N : ℕ) :
    ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤ 40 := by
  have hcov : (Icc 1 N).filter (fun d => ¬d.Prime) ⊆
      (range (N + 1)).biUnion fun k =>
        (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime) := by
    intro d hd
    simp only [mem_filter, mem_Icc] at hd
    simp only [mem_biUnion, mem_range, mem_filter, mem_Ico]
    refine ⟨Nat.log 2 d, ?_, ⟨Nat.pow_log_le_self 2 (by omega), Nat.lt_pow_succ_log_self (by norm_num) d⟩, hd.2⟩
    have hlt : Nat.log 2 d < d := Nat.log_lt_self 2 (by omega)
    omega
  have hdisj : Set.PairwiseDisjoint (range (N + 1) : Set ℕ) fun k =>
      (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [disjoint_left]
    intro d hda hdb
    simp only [mem_filter, mem_Ico] at hda hdb
    rcases lt_or_gt_of_ne hab with hlt | hlt
    · have : 2 ^ (a + 1) ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (b + 1) ≤ 2 ^ a := Nat.pow_le_pow_right (by norm_num) hlt
      omega
  have h1 : ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
      ∑ k ∈ range (N + 1),
        ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) := by
    rw [← sum_biUnion hdisj]
    exact sum_le_sum_of_subset_of_nonneg hcov fun d _ _ =>
      div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  have hstep : ∀ k : ℕ,
      ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
        2 * sqrt 2 * ((k + 1 : ℝ) * (sqrt 2)⁻¹ ^ k) := by
    intro k
    have hpow_pos : (0 : ℝ) < ((2 ^ k : ℕ) : ℝ) := by positivity
    have hle_div : ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
        (∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d) / ((2 ^ k : ℕ) : ℝ) := by
      rw [sum_div]
      refine sum_le_sum fun d hd => ?_
      have hd_ge : 2 ^ k ≤ d := (mem_Ico.mp (mem_filter.mp hd).1).1
      exact div_le_div_of_nonneg_left ArithmeticFunction.vonMangoldt_nonneg hpow_pos (by exact_mod_cast hd_ge)
    have hsub_psi : ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d ≤
        Chebyshev.psi ((2 ^ (k + 1) : ℕ) : ℝ) - Chebyshev.theta ((2 ^ (k + 1) : ℕ) : ℝ) := by
      rw [Chebyshev.psi_sub_theta_eq_sum_not_prime, Nat.floor_natCast]
      refine sum_le_sum_of_subset_of_nonneg ?_ fun _ _ _ => ArithmeticFunction.vonMangoldt_nonneg
      intro d hd
      simp only [mem_filter, mem_Ico, mem_Ioc] at hd ⊢
      have h2k : 0 < 2 ^ k := Nat.two_pow_pos k
      exact ⟨⟨by omega, le_of_lt hd.1.2⟩, hd.2⟩
    have hdiff := Chebyshev.psi_sub_theta_le (x := ((2 ^ (k + 1) : ℕ) : ℝ)) (by
      have : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast this)
    have hlog2 : log 2 ≤ 1 := by
      have := log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2); linarith
    have hsqrt_pow_aux : ∀ j : ℕ, sqrt ((2 : ℝ) ^ j) = (sqrt 2) ^ j := by
      intro j
      induction j with
      | zero => simp
      | succ m ih => rw [pow_succ, sqrt_mul (by positivity), ih, pow_succ]
    have hsqrt_pow : sqrt ((2 ^ (k + 1) : ℕ) : ℝ) = sqrt 2 * (sqrt 2) ^ k := by
      rw [Nat.cast_pow, Nat.cast_ofNat, pow_succ', sqrt_mul (by norm_num), hsqrt_pow_aux]
    have hpow2 : ((2 ^ k : ℕ) : ℝ) = (sqrt 2) ^ k * (sqrt 2) ^ k := by
      rw [← mul_pow, mul_self_sqrt (by norm_num)]; norm_cast
    have hlog_pow : log ((2 ^ (k + 1) : ℕ) : ℝ) ≤ (k + 1 : ℝ) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, log_pow]
      push_cast
      nlinarith
    have hnum : 2 * sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * log ((2 ^ (k + 1) : ℕ) : ℝ) ≤
        2 * sqrt 2 * (sqrt 2) ^ k * (k + 1 : ℝ) := by
      rw [hsqrt_pow]
      have hpos1 : 0 ≤ 2 * (sqrt 2 * (sqrt 2) ^ k) := by positivity
      nlinarith
    calc ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ)
        ≤ (2 * sqrt ((2 ^ (k + 1) : ℕ) : ℝ) * log ((2 ^ (k + 1) : ℕ) : ℝ)) /
            ((2 ^ k : ℕ) : ℝ) := by
          exact le_trans hle_div (div_le_div_of_nonneg_right (le_trans hsub_psi hdiff) hpow_pos.le)
      _ ≤ (2 * sqrt 2 * (sqrt 2) ^ k * (k + 1 : ℝ)) / ((2 ^ k : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right hnum hpow_pos.le
      _ = 2 * sqrt 2 * ((k + 1 : ℝ) * (sqrt 2)⁻¹ ^ k) := by
          rw [hpow2, inv_pow]
          have hs_ne : (sqrt 2) ^ k ≠ 0 := by positivity
          field_simp [hs_ne]
  set r : ℝ := (sqrt 2)⁻¹
  have hs2_gt : (7 : ℝ) / 5 < sqrt 2 := (lt_sqrt (by norm_num)).mpr (by norm_num)
  have hs2_lt : sqrt 2 < (3 : ℝ) / 2 := (sqrt_lt' (by norm_num)).mpr (by norm_num)
  have hr_pos : 0 < r := by positivity
  have hr_lt : r < 5 / 7 := by
    rw [show r = (sqrt 2)⁻¹ from rfl, inv_lt_comm₀ (by positivity) (by norm_num)]
    linarith
  have h1mr_ge : (2 : ℝ) / 7 < 1 - r := by linarith
  have h1mr_pos : 0 < 1 - r := by linarith
  have hident : ∀ M : ℕ, (1 - r) * ∑ k ∈ range M, ((k + 1 : ℝ) * r ^ k) =
      (∑ k ∈ range M, r ^ k) - (M : ℝ) * r ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, sum_range_succ, mul_add, ih]
      push_cast
      rw [pow_succ]
      ring
  have hgeom0 : ∀ M : ℕ, (1 - r) * ∑ k ∈ range M, r ^ k = 1 - r ^ M := by
    intro M
    induction M with
    | zero => simp
    | succ m ih =>
      rw [sum_range_succ, mul_add, ih, pow_succ]
      ring
  have hgeom : ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) ≤ 1 / (1 - r) ^ 2 := by
    rw [le_div_iff₀ (pow_pos h1mr_pos 2)]
    have hA : (1 - r) * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) ≤
        ∑ k ∈ range (N + 1), r ^ k := by
      rw [hident]
      have : (0 : ℝ) ≤ ((N + 1 : ℕ) : ℝ) * r ^ (N + 1) := by positivity
      linarith
    have hB : (1 - r) * ∑ k ∈ range (N + 1), r ^ k ≤ 1 := by
      rw [hgeom0]
      have : (0 : ℝ) ≤ r ^ (N + 1) := by positivity
      linarith
    have hmul := mul_le_mul_of_nonneg_left hA h1mr_pos.le
    calc (∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k)) * (1 - r) ^ 2
        = (1 - r) * ((1 - r) * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k)) := by ring
      _ ≤ (1 - r) * ∑ k ∈ range (N + 1), r ^ k := hmul
      _ ≤ 1 := hB
  have hsum_step : ∑ k ∈ range (N + 1),
      ∑ d ∈ (Ico (2 ^ k) (2 ^ (k + 1))).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) ≤
      2 * sqrt 2 * (1 / (1 - r) ^ 2) := by
    calc _ ≤ ∑ k ∈ range (N + 1), (2 * sqrt 2 * ((k + 1 : ℝ) * r ^ k)) :=
            sum_le_sum fun k _ => hstep k
      _ = 2 * sqrt 2 * ∑ k ∈ range (N + 1), ((k + 1 : ℝ) * r ^ k) := by
            rw [mul_sum]
      _ ≤ 2 * sqrt 2 * (1 / (1 - r) ^ 2) :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
  have hfinal : 2 * sqrt 2 * (1 / (1 - r) ^ 2) ≤ 40 := by
    have hsq : (4 : ℝ) / 49 ≤ (1 - r) ^ 2 := by nlinarith
    have hinv : 1 / (1 - r) ^ 2 ≤ 49 / 4 := by
      rw [div_le_iff₀ (pow_pos h1mr_pos 2)]
      nlinarith
    nlinarith
  exact le_trans (le_trans h1 hsum_step) hfinal

lemma mertens_first_nat (N : ℕ) (hN : 1 ≤ N) :
    |∑ p ∈ (Icc 1 N).filter Nat.Prime, log (p : ℝ) / (p : ℝ) - log (N : ℝ)| ≤ 52 := by
  have hsplit : ∑ d ∈ Icc 1 N, Λ d / (d : ℝ) =
      (∑ p ∈ (Icc 1 N).filter Nat.Prime, log (p : ℝ) / (p : ℝ)) +
      (∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ)) := by
    rw [← sum_filter_add_sum_filter_not (Icc 1 N) Nat.Prime (fun d => Λ d / (d : ℝ))]
    congr 1
    refine sum_congr rfl fun p hp => ?_
    rw [ArithmeticFunction.vonMangoldt_apply_prime (mem_filter.mp hp).2]
  have h1 := mertens_first_vonMangoldt N hN
  have h2 := sum_vonMangoldt_not_prime_div_le N
  have h3 : 0 ≤ ∑ d ∈ (Icc 1 N).filter (fun d => ¬d.Prime), Λ d / (d : ℝ) :=
    sum_nonneg fun d _ => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
  rw [hsplit] at h1
  rw [abs_le] at h1 ⊢
  constructor <;> linarith

lemma mertens_second_Ioc_nat {a b : ℕ} (ha : 2 ≤ a) (hab : a ≤ b) :
    |∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) -
      log (log (b : ℝ) / log (a : ℝ))| ≤ 160 / log (a : ℝ) := by
  have ha_pos : (0 : ℝ) < (a : ℝ) := by positivity
  have hloga_pos : 0 < log (a : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < a))
  rcases eq_or_lt_of_le hab with rfl | hlt
  · simp [div_self hloga_pos.ne']
    positivity
  let A : ℕ → ℝ := fun n => ∑ p ∈ (Icc 1 n).filter Nat.Prime, log (p : ℝ) / (p : ℝ)
  let R : ℕ → ℝ := fun n => A n - log (n : ℝ)
  have hR : ∀ n : ℕ, 1 ≤ n → |R n| ≤ 52 := fun n hn => mertens_first_nat n hn
  have hdiff : ∀ n : ℕ, 2 ≤ n →
      (if n.Prime then (1 : ℝ) / (n : ℝ) else 0) = (A n - A (n - 1)) / log (n : ℝ) := by
    intro n hn
    have hlogn_ne : log (n : ℝ) ≠ 0 := (log_pos (by exact_mod_cast (by omega : 1 < n))).ne'
    have hIcc : Icc 1 n = insert n (Icc 1 (n - 1)) := by
      ext k; simp only [mem_Icc, mem_insert]; omega
    have hnotmem : n ∉ Icc 1 (n - 1) := by simp only [mem_Icc]; omega
    have hAdiff : A n - A (n - 1) = if n.Prime then log (n : ℝ) / (n : ℝ) else 0 := by
      simp only [A, hIcc]
      by_cases hp : n.Prime
      · rw [filter_insert, if_pos hp, sum_insert]
        · simp [hp]
        · intro h; exact hnotmem (mem_filter.mp h).1
      · rw [filter_insert, if_neg hp]
        simp [hp]
    rw [hAdiff]
    split_ifs with hp
    · field_simp [hlogn_ne]
    · simp
  have hsum_eq : ∑ p ∈ (Ioc a b).filter Nat.Prime, (1 : ℝ) / (p : ℝ) =
      ∑ n ∈ Icc (a + 1) b, (A n - A (n - 1)) / log (n : ℝ) := by
    rw [sum_filter]
    have hIoc : Ioc a b = Icc (a + 1) b := by ext k; simp only [mem_Ioc, mem_Icc]; omega
    rw [hIoc]
    refine sum_congr rfl fun n hn => ?_
    exact hdiff n (by have := (mem_Icc.mp hn).1; omega)
  have habel_all : ∀ m : ℕ,
      ∑ n ∈ Icc (a + 1) (a + 1 + m), (A n - A (n - 1)) / log (n : ℝ) =
      A (a + 1 + m) / log ((a + 1 + m : ℕ) : ℝ) - A a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (a + m), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      simp only [add_zero, Icc_self, sum_singleton, Nat.add_sub_cancel]
      have hIcc_empty : Icc (a + 1) a = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [hIcc_empty, sum_empty, add_zero]
      ring
    | succ m ih =>
      have h1 : Icc (a + 1) (a + 1 + (m + 1)) = insert (a + 1 + (m + 1)) (Icc (a + 1) (a + 1 + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h1, sum_insert (by simp only [mem_Icc]; omega), ih]
      rw [h2, sum_insert (by simp only [mem_Icc]; omega)]
      have hsub1 : a + 1 + (m + 1) - 1 = a + 1 + m := by omega
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hsub1, hadd1]
      ring
  have habel : ∑ n ∈ Icc (a + 1) b, (A n - A (n - 1)) / log (n : ℝ) =
      A b / log (b : ℝ) - A a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
    have hm := habel_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  have hA_eq : ∀ n, A n = log (n : ℝ) + R n := fun n => by simp [R]
  have hlogb_pos : 0 < log (b : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < b))
  have hlogap1_pos : 0 < log ((a + 1 : ℕ) : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < a + 1))
  have hstep_pos : ∀ n ∈ Icc (a + 1) (b - 1),
      0 ≤ 1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (mem_Icc.mp hn).1; omega
    have hln : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hle : log (n : ℝ) ≤ log ((n + 1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ n + 1))
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hln hle)
  have htel_inv_all : ∀ m : ℕ, ∑ n ∈ Icc (a + 1) (a + m),
      (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
      1 / log ((a + 1 : ℕ) : ℝ) - 1 / log ((a + 1 + m : ℕ) : ℝ) := by
    intro m
    induction m with
    | zero =>
      have : Icc (a + 1) (a + 0) = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ m ih =>
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, sum_insert (by simp only [mem_Icc]; omega), ih]
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hadd1]; ring
  have htel_inv : ∑ n ∈ Icc (a + 1) (b - 1),
      (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
      1 / log ((a + 1 : ℕ) : ℝ) - 1 / log (b : ℝ) := by
    have hm := htel_inv_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  have htel_ll_all : ∀ m : ℕ, ∑ n ∈ Icc (a + 1) (a + m),
      (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ))) =
      log (log ((a + 1 + m : ℕ) : ℝ)) - log (log ((a + 1 : ℕ) : ℝ)) := by
    intro m
    induction m with
    | zero =>
      have : Icc (a + 1) (a + 0) = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [this, sum_empty]; simp
    | succ m ih =>
      have h2 : Icc (a + 1) (a + (m + 1)) = insert (a + 1 + m) (Icc (a + 1) (a + m)) := by
        ext k; simp only [mem_Icc, mem_insert]; omega
      rw [h2, sum_insert (by simp only [mem_Icc]; omega), ih]
      have hadd1 : a + 1 + m + 1 = a + 1 + (m + 1) := by omega
      rw [hadd1]; ring
  have htel_ll : ∑ n ∈ Icc (a + 1) (b - 1),
      (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ))) =
      log (log (b : ℝ)) - log (log ((a + 1 : ℕ) : ℝ)) := by
    have hm := htel_ll_all (b - (a + 1))
    have hbm : a + 1 + (b - (a + 1)) = b := by omega
    have hbm1 : a + (b - (a + 1)) = b - 1 := by omega
    rwa [hbm, hbm1] at hm
  have hterm_cmp : ∀ n ∈ Icc (a + 1) (b - 1),
      |log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
        (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))| ≤
      1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) := by
    intro n hn
    have hn2 : 2 ≤ n := by have := (mem_Icc.mp hn).1; omega
    have hln_pos : 0 < log (n : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n))
    have hln1_pos : 0 < log ((n + 1 : ℕ) : ℝ) := log_pos (by exact_mod_cast (by omega : 1 < n + 1))
    have hln_le : log (n : ℝ) ≤ log ((n + 1 : ℕ) : ℝ) :=
      log_le_log (by positivity) (by exact_mod_cast (by omega : n ≤ n + 1))
    have hlow : 1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ) ≤
        log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)) := by
      rw [← log_div hln1_pos.ne' hln_pos.ne']
      have h1 := log_le_sub_one_of_pos (div_pos hln_pos hln1_pos)
      rw [log_div hln_pos.ne' hln1_pos.ne'] at h1
      rw [log_div hln1_pos.ne' hln_pos.ne']
      linarith
    have hhigh : log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)) ≤
        log ((n + 1 : ℕ) : ℝ) / log (n : ℝ) - 1 := by
      rw [← log_div hln1_pos.ne' hln_pos.ne']
      exact log_le_sub_one_of_pos (div_pos hln1_pos hln_pos)
    have hLHS : log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
        1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ) := by
      field_simp [hln_pos.ne', hln1_pos.ne']
    have hgap_log : log ((n + 1 : ℕ) : ℝ) - log (n : ℝ) ≤ 1 := by
      rw [← log_div (by positivity : ((n + 1 : ℕ) : ℝ) ≠ 0) (by positivity : (n : ℝ) ≠ 0)]
      have h1 := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((n + 1 : ℕ) : ℝ)) (by positivity : (0 : ℝ) < (n : ℝ)))
      have h2 : ((n + 1 : ℕ) : ℝ) / (n : ℝ) - 1 ≤ 1 := by
        rw [sub_le_iff_le_add, div_le_iff₀ (by positivity : (0 : ℝ) < (n : ℝ))]
        push_cast; linarith [show (2 : ℝ) ≤ (n : ℝ) by exact_mod_cast hn2]
      linarith
    have hdiff_bound : (log ((n + 1 : ℕ) : ℝ) / log (n : ℝ) - 1) -
        (1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ)) ≤
        1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) := by
      have hid : (log ((n + 1 : ℕ) : ℝ) / log (n : ℝ) - 1) -
          (1 - log (n : ℝ) / log ((n + 1 : ℕ) : ℝ)) =
          (log ((n + 1 : ℕ) : ℝ) - log (n : ℝ)) *
            (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
        field_simp [hln_pos.ne', hln1_pos.ne']
      rw [hid]
      have hnonneg : 0 ≤ 1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ) :=
        sub_nonneg.mpr (one_div_le_one_div_of_le hln_pos hln_le)
      nlinarith
    rw [hLHS, abs_le]
    constructor <;> linarith
  have hlog_step_a : log ((a + 1 : ℕ) : ℝ) - log (a : ℝ) ≤ 1 := by
    rw [← log_div (by positivity : ((a + 1 : ℕ) : ℝ) ≠ 0) ha_pos.ne']
    have h1 := log_le_sub_one_of_pos (div_pos (by positivity : (0 : ℝ) < ((a + 1 : ℕ) : ℝ)) ha_pos)
    have h2 : ((a + 1 : ℕ) : ℝ) / (a : ℝ) - 1 ≤ 1 := by
      rw [sub_le_iff_le_add, div_le_iff₀ ha_pos]
      push_cast; linarith [show (2 : ℝ) ≤ (a : ℝ) by exact_mod_cast ha]
    linarith
  have hll_a : 0 ≤ log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)) ∧
      log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)) ≤ 1 / log (a : ℝ) := by
    have hle : log (a : ℝ) ≤ log ((a + 1 : ℕ) : ℝ) :=
      log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1))
    constructor
    · exact sub_nonneg.mpr (log_le_log hloga_pos hle)
    · rw [← log_div hlogap1_pos.ne' hloga_pos.ne']
      have h1 := log_le_sub_one_of_pos (div_pos hlogap1_pos hloga_pos)
      have h2 : log ((a + 1 : ℕ) : ℝ) / log (a : ℝ) - 1 =
          (log ((a + 1 : ℕ) : ℝ) - log (a : ℝ)) / log (a : ℝ) := by
        field_simp [hloga_pos.ne']
      rw [h2] at h1
      exact le_trans h1 (div_le_div_of_nonneg_right hlog_step_a hloga_pos.le)
  have hbd_a : 0 ≤ 1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) ∧
      1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) ≤ 1 / log (a : ℝ) := by
    have hle : log (a : ℝ) ≤ log ((a + 1 : ℕ) : ℝ) :=
      log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1))
    constructor
    · rw [sub_nonneg, div_le_one hlogap1_pos]; exact hle
    · have h1 : 1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) =
          (log ((a + 1 : ℕ) : ℝ) - log (a : ℝ)) / log ((a + 1 : ℕ) : ℝ) := by
        field_simp [hlogap1_pos.ne']
      rw [h1]
      calc (log ((a + 1 : ℕ) : ℝ) - log (a : ℝ)) / log ((a + 1 : ℕ) : ℝ)
          ≤ 1 / log ((a + 1 : ℕ) : ℝ) := div_le_div_of_nonneg_right hlog_step_a hlogap1_pos.le
        _ ≤ 1 / log (a : ℝ) := one_div_le_one_div_of_le hloga_pos hle
  have hlog_div : log (log (b : ℝ) / log (a : ℝ)) =
      log (log (b : ℝ)) - log (log (a : ℝ)) :=
    log_div hlogb_pos.ne' hloga_pos.ne'
  rw [hsum_eq, habel, hlog_div]
  have hdecomp :
      A b / log (b : ℝ) - A a / log ((a + 1 : ℕ) : ℝ) +
        (∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) -
        (log (log (b : ℝ)) - log (log (a : ℝ))) =
      (R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ) +
        ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) +
      ((1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
        (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)))) +
      ∑ n ∈ Icc (a + 1) (b - 1),
        (log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
          (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))) := by
    have hsplit_sum : ∑ n ∈ Icc (a + 1) (b - 1), A n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) =
        (∑ n ∈ Icc (a + 1) (b - 1), log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) +
        (∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun n _ => ?_
      rw [hA_eq n]; ring
    rw [hsplit_sum, sum_sub_distrib, htel_ll, hA_eq b, hA_eq a]
    have hbb : (log (b : ℝ) + R b) / log (b : ℝ) = 1 + R b / log (b : ℝ) := by
      field_simp [hlogb_pos.ne']
    have haa : (log (a : ℝ) + R a) / log ((a + 1 : ℕ) : ℝ) =
        log (a : ℝ) / log ((a + 1 : ℕ) : ℝ) + R a / log ((a + 1 : ℕ) : ℝ) := by
      ring
    rw [hbb, haa]; ring
  rw [hdecomp]
  have hinv_le : 1 / log (b : ℝ) ≤ 1 / log (a : ℝ) :=
    one_div_le_one_div_of_le hloga_pos (log_le_log ha_pos (by exact_mod_cast hab))
  have hinv_ap1_le : 1 / log ((a + 1 : ℕ) : ℝ) ≤ 1 / log (a : ℝ) :=
    one_div_le_one_div_of_le hloga_pos (log_le_log ha_pos (by exact_mod_cast (by omega : a ≤ a + 1)))
  have hR_sum : |∑ n ∈ Icc (a + 1) (b - 1),
      R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))| ≤
      52 / log (a : ℝ) := by
    calc _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              |R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              52 * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) := by
            refine sum_le_sum fun n hn => ?_
            rw [abs_mul, abs_of_nonneg (hstep_pos n hn)]
            exact mul_le_mul_of_nonneg_right (hR n (by have := (mem_Icc.mp hn).1; omega)) (hstep_pos n hn)
      _ = 52 * (1 / log ((a + 1 : ℕ) : ℝ) - 1 / log (b : ℝ)) := by
            rw [← mul_sum, htel_inv]
      _ ≤ 52 / log (a : ℝ) := by
            have : 0 ≤ 1 / log (b : ℝ) := by positivity
            linarith [show 52 * (1 / log ((a + 1 : ℕ) : ℝ)) ≤ 52 * (1 / log (a : ℝ)) by linarith,
                      show 52 * (1 / log (a : ℝ)) = 52 / log (a : ℝ) by ring]
  have hmain_sum : |∑ n ∈ Icc (a + 1) (b - 1),
      (log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
        (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ))))| ≤
      1 / log (a : ℝ) := by
    calc _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              |log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
                (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ Icc (a + 1) (b - 1),
              (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) :=
            sum_le_sum hterm_cmp
      _ = 1 / log ((a + 1 : ℕ) : ℝ) - 1 / log (b : ℝ) := htel_inv
      _ ≤ 1 / log (a : ℝ) := by
            have : 0 ≤ 1 / log (b : ℝ) := by positivity
            linarith
  have hRb : |R b / log (b : ℝ)| ≤ 52 / log (a : ℝ) := by
    rw [abs_div, abs_of_pos hlogb_pos]
    calc |R b| / log (b : ℝ) ≤ 52 / log (b : ℝ) :=
          div_le_div_of_nonneg_right (hR b (by omega)) hlogb_pos.le
      _ ≤ 52 / log (a : ℝ) := by
          have : 52 / log (b : ℝ) = 52 * (1 / log (b : ℝ)) := by ring
          have : 52 / log (a : ℝ) = 52 * (1 / log (a : ℝ)) := by ring
          linarith
  have hRa : |R a / log ((a + 1 : ℕ) : ℝ)| ≤ 52 / log (a : ℝ) := by
    rw [abs_div, abs_of_pos hlogap1_pos]
    calc |R a| / log ((a + 1 : ℕ) : ℝ) ≤ 52 / log ((a + 1 : ℕ) : ℝ) :=
          div_le_div_of_nonneg_right (hR a (by omega)) hlogap1_pos.le
      _ ≤ 52 / log (a : ℝ) := by
          have : 52 / log ((a + 1 : ℕ) : ℝ) = 52 * (1 / log ((a + 1 : ℕ) : ℝ)) := by ring
          have : 52 / log (a : ℝ) = 52 * (1 / log (a : ℝ)) := by ring
          linarith
  have hmid : |(1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
      (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)))| ≤ 1 / log (a : ℝ) := by
    rw [abs_le]; constructor <;> linarith [hbd_a.1, hbd_a.2, hll_a.1, hll_a.2]
  have htri1 := abs_add_le
    ((R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ))) +
    ((1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
      (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ)))))
    (∑ n ∈ Icc (a + 1) (b - 1),
      (log (n : ℝ) * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)) -
        (log (log ((n + 1 : ℕ) : ℝ)) - log (log (n : ℝ)))))
  have htri2 := abs_add_le
    (R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ) +
      ∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)))
    ((1 - log (a : ℝ) / log ((a + 1 : ℕ) : ℝ)) -
      (log (log ((a + 1 : ℕ) : ℝ)) - log (log (a : ℝ))))
  have htri3 := abs_add_le
    (R b / log (b : ℝ) - R a / log ((a + 1 : ℕ) : ℝ))
    (∑ n ∈ Icc (a + 1) (b - 1), R n * (1 / log (n : ℝ) - 1 / log ((n + 1 : ℕ) : ℝ)))
  have htri4 := abs_sub (R b / log (b : ℝ)) (R a / log ((a + 1 : ℕ) : ℝ))
  have h160 : 52 / log (a : ℝ) + 52 / log (a : ℝ) + 52 / log (a : ℝ) +
      1 / log (a : ℝ) + 1 / log (a : ℝ) ≤ 160 / log (a : ℝ) := by
    have : 0 ≤ (log (a : ℝ))⁻¹ := by positivity
    ring_nf; linarith
  linarith

private lemma alt_sum_choose (r m : ℕ) (hr : 1 ≤ r) :
    ∑ k ∈ range (m + 1), ((-1 : ℝ) ^ k * (Nat.choose r k : ℝ)) =
      (-1 : ℝ) ^ m * (Nat.choose (r - 1) m : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ, ih]
    have hpascal : Nat.choose r (m + 1) = Nat.choose (r - 1) m + Nat.choose (r - 1) (m + 1) := by
      have : r = (r - 1) + 1 := by omega
      conv_lhs => rw [this]
      rw [Nat.choose_succ_succ, add_comm]
    rw [hpascal, Nat.cast_add, pow_succ]
    ring

lemma bonferroni_indicator (r d₀ : ℕ) :
    ∑ k ∈ range (2 * d₀ + 2), ((-1 : ℝ) ^ k * (Nat.choose r k : ℝ)) ≤
      (if r = 0 then (1 : ℝ) else 0) ∧
    (if r = 0 then (1 : ℝ) else 0) ≤
      ∑ k ∈ range (2 * d₀ + 1), ((-1 : ℝ) ^ k * (Nat.choose r k : ℝ)) := by
  rcases eq_or_ne r 0 with rfl | hr0
  · constructor
    · rw [sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      · simp
    · rw [sum_eq_single 0]
      · simp
      · intro k _ hk; simp [Nat.choose_eq_zero_of_lt (Nat.pos_of_ne_zero hk)]
      · simp
  · have hr1 : 1 ≤ r := Nat.pos_of_ne_zero hr0
    simp only [if_neg hr0]
    constructor
    · rw [alt_sum_choose r (2 * d₀ + 1) hr1]
      have hpow : (-1 : ℝ) ^ (2 * d₀ + 1) = -1 := by
        rw [pow_succ, pow_mul]; norm_num
      rw [hpow]
      have : (0 : ℝ) ≤ (Nat.choose (r - 1) (2 * d₀ + 1) : ℝ) := Nat.cast_nonneg _
      linarith
    · rw [alt_sum_choose r (2 * d₀) hr1]
      have hpow : (-1 : ℝ) ^ (2 * d₀) = 1 := by rw [pow_mul]; norm_num
      rw [hpow, one_mul]
      exact Nat.cast_nonneg _

lemma sum_powersetCard_prod_le {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (k : ℕ) :
    ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x) ≤ (∑ x ∈ S, f x) ^ k / (Nat.factorial k : ℝ) := by
  rw [le_div_iff₀ (by positivity : (0 : ℝ) < (Nat.factorial k : ℝ))]
  induction k with
  | zero => simp
  | succ k ih =>
    have hstep : ((k + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x) ≤
        (∑ x ∈ S, f x) * ∑ B ∈ S.powersetCard k, (∏ x ∈ B, f x) := by
      have h1 : ((k + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x) =
          ∑ A ∈ S.powersetCard (k + 1), ∑ x ∈ A, f x * ∏ y ∈ A.erase x, f y := by
        rw [mul_sum]
        refine sum_congr rfl fun A hA => ?_
        have hcard : A.card = k + 1 := (mem_powersetCard.mp hA).2
        have hterm : ∀ x ∈ A, f x * ∏ y ∈ A.erase x, f y = ∏ y ∈ A, f y := fun x hx =>
          mul_prod_erase A f hx
        rw [sum_congr rfl hterm, sum_const, hcard, nsmul_eq_mul]
      rw [h1, sum_mul]
      have h2 : ∑ A ∈ S.powersetCard (k + 1), ∑ x ∈ A, f x * ∏ y ∈ A.erase x, f y =
          ∑ x ∈ S, f x * ∑ B ∈ (S.erase x).powersetCard k, (∏ y ∈ B, f y) := by
        trans ∑ p ∈ (S.powersetCard (k + 1)).sigma (fun A => A), f p.2 * ∏ y ∈ p.1.erase p.2, f y
        · rw [sum_sigma]
        trans ∑ p ∈ S.sigma (fun x => (S.erase x).powersetCard k), f p.1 * ∏ y ∈ p.2, f y
        · refine sum_nbij (fun p => ⟨p.2, p.1.erase p.2⟩) ?_ ?_ ?_ ?_
          · intro ⟨A, x⟩ hp
            simp only [mem_sigma, mem_powersetCard] at hp ⊢
            refine ⟨hp.1.1 hp.2, ?_, ?_⟩
            · intro y hy
              rw [mem_erase] at hy ⊢
              exact ⟨hy.1, hp.1.1 hy.2⟩
            · rw [card_erase_of_mem hp.2, hp.1.2]; omega
          · intro ⟨A₁, x₁⟩ hp₁ ⟨A₂, x₂⟩ hp₂ heq
            simp only [mem_coe, mem_sigma, mem_powersetCard] at hp₁ hp₂
            simp only [Sigma.mk.inj_iff] at heq
            obtain ⟨rfl, hB⟩ := heq
            have hB' : A₁.erase x₁ = A₂.erase x₁ := eq_of_heq hB
            have hA : A₁ = A₂ := by
              rw [← insert_erase hp₁.2, hB', insert_erase hp₂.2]
            subst hA; rfl
          · intro ⟨x, B⟩ hp
            simp only [mem_coe, mem_sigma, mem_powersetCard] at hp
            have hxB : x ∉ B := fun hx => (mem_erase.mp (hp.2.1 hx)).1 rfl
            refine ⟨⟨insert x B, x⟩, ?_, ?_⟩
            · simp only [mem_coe, mem_sigma, mem_powersetCard, mem_insert, true_or, and_true]
              refine ⟨?_, ?_⟩
              · intro y hy
                rcases mem_insert.mp hy with rfl | hyB
                · exact hp.1
                · exact (mem_erase.mp (hp.2.1 hyB)).2
              · rw [card_insert_of_notMem hxB, hp.2.2]
            · simp [erase_insert hxB]
          · intro ⟨A, x⟩ _; rfl
        · rw [sum_sigma]
          refine sum_congr rfl fun x _ => ?_
          rw [mul_sum]
      rw [h2]
      refine sum_le_sum fun x hx => ?_
      refine mul_le_mul_of_nonneg_left ?_ (hf x hx)
      refine sum_le_sum_of_subset_of_nonneg ?_ fun B hB _ =>
        prod_nonneg fun y hy => hf y ((mem_powersetCard.mp hB).1 hy)
      intro B hB
      simp only [mem_powersetCard] at hB ⊢
      exact ⟨Subset.trans hB.1 (erase_subset x S), hB.2⟩
    have hfac : (Nat.factorial (k + 1) : ℝ) = ((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ) := by
      rw [Nat.factorial_succ, Nat.cast_mul]
    rw [hfac, pow_succ']
    calc (∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x)) * (((k + 1 : ℕ) : ℝ) * (Nat.factorial k : ℝ))
        = (Nat.factorial k : ℝ) * (((k + 1 : ℕ) : ℝ) * ∑ A ∈ S.powersetCard (k + 1), (∏ x ∈ A, f x)) := by ring
      _ ≤ (Nat.factorial k : ℝ) * ((∑ x ∈ S, f x) * ∑ B ∈ S.powersetCard k, (∏ x ∈ B, f x)) :=
            mul_le_mul_of_nonneg_left hstep (Nat.cast_nonneg _)
      _ = (∑ x ∈ S, f x) * ((∑ B ∈ S.powersetCard k, (∏ x ∈ B, f x)) * (Nat.factorial k : ℝ)) := by ring
      _ ≤ (∑ x ∈ S, f x) * (∑ x ∈ S, f x) ^ k :=
            mul_le_mul_of_nonneg_left ih (sum_nonneg hf)

lemma prod_one_sub_eq_sum_powersetCard {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ) :
    ∏ x ∈ S, (1 - f x) =
      ∑ k ∈ range (S.card + 1), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x) := by
  have h1 : ∏ x ∈ S, (1 - f x) = ∑ A ∈ S.powerset, (-1 : ℝ) ^ A.card * (∏ x ∈ A, f x) := by
    have hsub : ∀ x, (1 - f x) = (-f x) + 1 := fun x => by ring
    simp_rw [hsub, prod_add]
    refine sum_congr rfl fun A _ => ?_
    simp only [prod_const_one, mul_one, prod_neg]
  rw [h1]
  have hbi : S.powerset = (range (S.card + 1)).biUnion (fun k => S.powersetCard k) := by
    ext A
    simp only [mem_powerset, mem_biUnion, mem_range, mem_powersetCard]
    constructor
    · intro hA
      exact ⟨A.card, Nat.lt_succ_of_le (card_le_card hA), hA, rfl⟩
    · rintro ⟨_, _, hA, _⟩; exact hA
  have hdisj : Set.PairwiseDisjoint (range (S.card + 1) : Set ℕ) (fun k => S.powersetCard k) := by
    intro a _ b _ hab
    change Disjoint _ _
    rw [disjoint_left]
    intro A hAa hAb
    exact hab ((mem_powersetCard.mp hAa).2.symm.trans (mem_powersetCard.mp hAb).2)
  rw [hbi, sum_biUnion hdisj]
  refine sum_congr rfl fun k _ => ?_
  rw [mul_sum]
  refine sum_congr rfl fun A hA => ?_
  rw [(mem_powersetCard.mp hA).2]

lemma trunc_prod_tail_err {α : Type*} [DecidableEq α] (S : Finset α) (f : α → ℝ)
    (hf : ∀ x ∈ S, 0 ≤ f x) (K : ℕ) :
    |(∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x)) -
      ∏ x ∈ S, (1 - f x)| ≤
      ∑ k ∈ Icc K S.card, (∑ x ∈ S, f x) ^ k / (Nat.factorial k : ℝ) := by
  rw [prod_one_sub_eq_sum_powersetCard]
  have hzero : ∀ k, S.card < k →
      (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x) = 0 := by
    intro k hk
    rw [powersetCard_eq_empty.mpr hk, sum_empty, mul_zero]
  have hdiff_eq :
      (∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x)) -
      (∑ k ∈ range (S.card + 1), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x)) =
      - ∑ k ∈ Icc K S.card, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x) := by
    by_cases hKS : K ≤ S.card + 1
    · have hsplit : range (S.card + 1) = range K ∪ Icc K S.card := by
        ext k; simp only [mem_range, mem_union, mem_Icc]; omega
      have hd : Disjoint (range K) (Icc K S.card) := by
        rw [disjoint_left]; intro k hk1 hk2
        simp only [mem_range, mem_Icc] at hk1 hk2; omega
      rw [hsplit, sum_union hd]; ring
    · push Not at hKS
      have hIcc : Icc K S.card = ∅ := by ext k; simp only [mem_Icc, notMem_empty, iff_false]; omega
      rw [hIcc, sum_empty, neg_zero]
      have hsplit : range K = range (S.card + 1) ∪ Icc (S.card + 1) (K - 1) := by
        ext k; simp only [mem_range, mem_union, mem_Icc]; omega
      have hd : Disjoint (range (S.card + 1)) (Icc (S.card + 1) (K - 1)) := by
        rw [disjoint_left]; intro k hk1 hk2
        simp only [mem_range, mem_Icc] at hk1 hk2; omega
      rw [hsplit, sum_union hd]
      have hsum0 : ∑ k ∈ Icc (S.card + 1) (K - 1),
          (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x) = 0 :=
        sum_eq_zero fun k hk => hzero k (by have := (mem_Icc.mp hk).1; omega)
      rw [hsum0, add_zero, sub_self]
  rw [hdiff_eq, abs_neg]
  calc _ ≤ ∑ k ∈ Icc K S.card,
            |(-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ x ∈ A, f x)| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Icc K S.card, (∑ x ∈ S, f x) ^ k / (Nat.factorial k : ℝ) := by
          refine sum_le_sum fun k _ => ?_
          rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
              abs_of_nonneg (sum_nonneg fun A hA =>
                prod_nonneg fun x hx => hf x ((mem_powersetCard.mp hA).1 hx))]
          exact sum_powersetCard_prod_le S f hf k

lemma prod_primes_dvd_iff (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime) (m : ℕ) :
    (∏ p ∈ A, p) ∣ m ↔ ∀ p ∈ A, p ∣ m := by
  induction A using Finset.induction_on with
  | empty => simp
  | insert a B ha ih =>
    rw [prod_insert ha]
    have haP : a.Prime := hA a (mem_insert_self a B)
    have hBp : ∀ p ∈ B, p.Prime := fun p hp => hA p (mem_insert_of_mem hp)
    have hcop : Nat.Coprime a (∏ p ∈ B, p) := by
      refine Nat.Coprime.prod_right fun p hp => ?_
      have hne : a ≠ p := fun h => ha (h ▸ hp)
      exact (Nat.coprime_primes haP (hBp p hp)).mpr hne
    constructor
    · intro h p hp
      rcases mem_insert.mp hp with rfl | hpB
      · exact dvd_trans (dvd_mul_right p _) h
      · exact (ih hBp).mp (dvd_trans (dvd_mul_left _ a) h) p hpB
    · intro hall
      exact hcop.mul_dvd_of_dvd_of_dvd (hall a (mem_insert_self a B))
        ((ih hBp).mpr fun p hp => hall p (mem_insert_of_mem hp))

lemma coprime_count_bonferroni (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) (M d₀ : ℕ) :
    let Lsum : ℝ := ∑ p ∈ S, (1 : ℝ) / (p : ℝ)
    |(((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) -
      (M : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))| ≤
    (M : ℝ) * (∑ k ∈ Icc (2 * d₀ + 1) S.card, Lsum ^ k / (Nat.factorial k : ℝ)) +
      ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k := by
  intro Lsum
  have hdvd_count : ∀ A ∈ S.powerset,
      (((Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m)).card : ℝ) = ((M / ∏ p ∈ A, p : ℕ) : ℝ) := by
    intro A hA
    have hAp : ∀ p ∈ A, p.Prime := fun p hp => hS p (mem_powerset.mp hA hp)
    have hprod_pos : 0 < ∏ p ∈ A, p := prod_pos fun p hp => (hAp p hp).pos
    have hfilt : (Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m) =
        (Icc 1 (M / ∏ p ∈ A, p)).image (fun k => (∏ p ∈ A, p) * k) := by
      ext m
      simp only [mem_filter, mem_Icc, mem_image]
      constructor
      · rintro ⟨⟨hm1, hmM⟩, hall⟩
        have hdvd : (∏ p ∈ A, p) ∣ m := (prod_primes_dvd_iff A hAp m).mpr hall
        obtain ⟨k, rfl⟩ := hdvd
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0; push Not at hk0; interval_cases k; simp at hm1
        · exact (Nat.le_div_iff_mul_le hprod_pos).mpr (by rw [mul_comm]; exact hmM)
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        refine ⟨⟨Nat.mul_pos hprod_pos hk1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hprod_pos).mp hkdiv⟩, ?_⟩
        exact (prod_primes_dvd_iff A hAp _).mp (dvd_mul_right _ k)
    rw [hfilt, card_image_of_injective _ (mul_right_injective₀ hprod_pos.ne'), Nat.card_Icc,
        Nat.add_sub_cancel]
  have hbonf_sum : ∀ K : ℕ,
      ∑ m ∈ Icc 1 M, ∑ k ∈ range K, ((-1 : ℝ) ^ k * (Nat.choose (S.filter (· ∣ m)).card k : ℝ)) =
      ∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) := by
    intro K
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum]
    congr 1
    have hch : ∀ m ∈ Icc 1 M, (Nat.choose (S.filter (· ∣ m)).card k : ℝ) =
        ∑ A ∈ S.powersetCard k, if ∀ p ∈ A, p ∣ m then (1 : ℝ) else 0 := by
      intro m _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← card_powersetCard]
      congr 1
      ext A
      simp only [mem_powersetCard, mem_filter, subset_iff]
      constructor
      · rintro ⟨hA, hcard⟩
        exact ⟨⟨fun p hp => (hA hp).1, hcard⟩, fun p hp => (hA hp).2⟩
      · rintro ⟨⟨hA, hcard⟩, hall⟩
        exact ⟨fun p hp => ⟨hA hp, hall p hp⟩, hcard⟩
    rw [sum_congr rfl hch, sum_comm]
    refine sum_congr rfl fun A hA => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    exact hdvd_count A (mem_powerset.mpr (mem_powersetCard.mp hA).1)
  have hfloor_err : ∀ K : ℕ, K ≤ 2 * d₀ + 2 →
      |(∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ)) -
        (M : ℝ) * ∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))| ≤
      ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k := by
    intro K hK
    rw [mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ k ∈ range K,
              |(-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) -
                (M : ℝ) * ((-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ)))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ k ∈ range K, (S.card : ℝ) ^ k := by
            refine sum_le_sum fun k _ => ?_
            have hfac : (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) -
                (M : ℝ) * ((-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) =
                (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k,
                  (((M / ∏ p ∈ A, p : ℕ) : ℝ) - (M : ℝ) * (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) := by
              rw [sum_sub_distrib, ← mul_sum]; ring
            rw [hfac, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            calc _ ≤ ∑ A ∈ S.powersetCard k,
                      |((M / ∏ p ∈ A, p : ℕ) : ℝ) - (M : ℝ) * (∏ p ∈ A, (1 : ℝ) / (p : ℝ))| :=
                    abs_sum_le_sum_abs _ _
              _ ≤ ∑ _A ∈ S.powersetCard k, (1 : ℝ) := by
                    refine sum_le_sum fun A hA => ?_
                    have hprod_pos : 0 < ∏ p ∈ A, p :=
                      prod_pos fun p hp => (hS p ((mem_powersetCard.mp hA).1 hp)).pos
                    have hprod_eq : (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) = 1 / ((∏ p ∈ A, p : ℕ) : ℝ) := by
                      rw [prod_div_distrib, prod_const_one, Nat.cast_prod]
                    rw [hprod_eq, mul_one_div, abs_le]
                    have hposR : (0 : ℝ) < ((∏ p ∈ A, p : ℕ) : ℝ) := by exact_mod_cast hprod_pos
                    constructor
                    · have h1 : M < (M / ∏ p ∈ A, p + 1) * (∏ p ∈ A, p) := by
                        have := Nat.div_add_mod M (∏ p ∈ A, p)
                        have := Nat.mod_lt M hprod_pos
                        nlinarith
                      have h2 : (M : ℝ) < (((M / ∏ p ∈ A, p : ℕ) : ℝ) + 1) * ((∏ p ∈ A, p : ℕ) : ℝ) := by
                        exact_mod_cast h1
                      have h3 : (M : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ) < ((M / ∏ p ∈ A, p : ℕ) : ℝ) + 1 :=
                        (div_lt_iff₀ hposR).mpr h2
                      linarith
                    · have h1 : ((M / ∏ p ∈ A, p : ℕ) : ℝ) ≤ (M : ℝ) / ((∏ p ∈ A, p : ℕ) : ℝ) := by
                        rw [le_div_iff₀ hposR]
                        exact_mod_cast Nat.div_mul_le_self M (∏ p ∈ A, p)
                      linarith
              _ = ((S.powersetCard k).card : ℝ) := by simp
              _ ≤ (S.card : ℝ) ^ k := by
                    rw [card_powersetCard]
                    have hfac1 : (1 : ℝ) ≤ (Nat.factorial k : ℝ) := by exact_mod_cast Nat.factorial_pos k
                    exact le_trans (Nat.choose_le_pow_div k S.card) (div_le_self (by positivity) hfac1)
      _ ≤ ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k :=
            sum_le_sum_of_subset_of_nonneg (range_mono hK) fun _ _ _ => by positivity
  have htail_err : ∀ K : ℕ, 2 * d₀ + 1 ≤ K →
      |(∑ k ∈ range K, (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))) -
        ∏ p ∈ S, (1 - (1 : ℝ) / (p : ℝ))| ≤
      ∑ k ∈ Icc (2 * d₀ + 1) S.card, Lsum ^ k / (Nat.factorial k : ℝ) := by
    intro K hK
    refine (trunc_prod_tail_err S (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) K).trans ?_
    refine sum_le_sum_of_subset_of_nonneg ?_ fun k _ _ => ?_
    · intro k hk; simp only [mem_Icc] at hk ⊢; omega
    · have : 0 ≤ Lsum := sum_nonneg fun _ _ => by positivity
      positivity
  have hcount_eq : (((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) =
      ∑ m ∈ Icc 1 M, if (S.filter (· ∣ m)).card = 0 then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1
    ext m
    simp only [mem_filter, card_eq_zero, filter_eq_empty_iff]
  have hlow_bonf : ∑ k ∈ range (2 * d₀ + 2), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) ≤
      (((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) := by
    rw [hcount_eq, ← hbonf_sum]
    exact sum_le_sum fun m _ => (bonferroni_indicator (S.filter (· ∣ m)).card d₀).1
  have hhigh_bonf : (((Icc 1 M).filter (fun m => ∀ p ∈ S, ¬p ∣ m)).card : ℝ) ≤
      ∑ k ∈ range (2 * d₀ + 1), (-1 : ℝ) ^ k * ∑ A ∈ S.powersetCard k, ((M / ∏ p ∈ A, p : ℕ) : ℝ) := by
    rw [hcount_eq, ← hbonf_sum]
    exact sum_le_sum fun m _ => (bonferroni_indicator (S.filter (· ∣ m)).card d₀).2
  have hf1 := hfloor_err (2 * d₀ + 2) le_rfl
  have hf2 := hfloor_err (2 * d₀ + 1) (by omega)
  have ht1 := htail_err (2 * d₀ + 2) (by omega)
  have ht2 := htail_err (2 * d₀ + 1) le_rfl
  rw [abs_le] at hf1 hf2 ht1 ht2 ⊢
  have hMnn : (0 : ℝ) ≤ (M : ℝ) := Nat.cast_nonneg M
  constructor
  · have hm1 := mul_le_mul_of_nonneg_left ht1.1 hMnn
    linarith [hlow_bonf, hf1.1, hm1]
  · have hm2 := mul_le_mul_of_nonneg_left ht2.2 hMnn
    linarith [hhigh_bonf, hf2.2, hm2]

lemma tail_term (L : ℝ) (hL : 0 ≤ L) (k : ℕ) (hk : 2 * Real.exp 1 * L ≤ k) (hk1 : 1 ≤ k) :
    L ^ k / (Nat.factorial k : ℝ) ≤ (1 / 2) ^ k := by
  have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
  have hfac : (k : ℝ) ^ k / (Nat.factorial k : ℝ) ≤ Real.exp k := Real.pow_div_factorial_le_exp (x := (k : ℝ)) hkpos.le k
  have hfpos : (0 : ℝ) < Nat.factorial k := by exact_mod_cast Nat.factorial_pos k
  have h1 : L ^ k / (Nat.factorial k : ℝ) ≤ L ^ k * Real.exp k / (k : ℝ) ^ k := by
    rw [div_le_div_iff₀ hfpos (by positivity)]
    rw [div_le_iff₀ hfpos] at hfac
    calc L ^ k * (k : ℝ) ^ k ≤ L ^ k * (Real.exp k * Nat.factorial k) := by gcongr
      _ = L ^ k * Real.exp k * Nat.factorial k := by ring
  refine h1.trans ?_
  have hek : Real.exp (k : ℝ) = Real.exp 1 ^ k := by
    rw [← Real.exp_nat_mul, mul_one]
  rw [hek, ← mul_pow, ← div_pow]
  apply pow_le_pow_left₀ (by positivity)
  rw [div_le_iff₀ hkpos]
  linarith

lemma tail_bound (L : ℝ) (hL : 0 ≤ L) (s n : ℕ) (hs : 2 * Real.exp 1 * L ≤ s) (hs1 : 1 ≤ s) :
    ∑ k ∈ Finset.Icc s n, L ^ k / (Nat.factorial k : ℝ) ≤ 2 * (1 / 2) ^ s := by
  calc ∑ k ∈ Finset.Icc s n, L ^ k / (Nat.factorial k : ℝ) ≤ ∑ k ∈ Finset.Icc s n, ((1 : ℝ) / 2) ^ k := by
        refine Finset.sum_le_sum fun k hk => ?_
        rw [Finset.mem_Icc] at hk
        exact tail_term L hL k (le_trans hs (by exact_mod_cast hk.1)) (le_trans hs1 hk.1)
    _ ≤ 2 * (1 / 2) ^ s := by
        rcases le_or_gt s n with hsn | hsn
        · have e : ∑ k ∈ Finset.Icc s n, ((1 : ℝ) / 2) ^ k =
              (1 / 2) ^ s * ∑ i ∈ Finset.range (n + 1 - s), ((1 : ℝ) / 2) ^ i := by
            have hIcc : Finset.Icc s n = Finset.Ico s (n + 1) := by
              ext x; simp only [Finset.mem_Icc, Finset.mem_Ico]; omega
            rw [Finset.mul_sum, hIcc, Finset.sum_Ico_eq_sum_range]
            refine Finset.sum_congr rfl fun i _ => by rw [pow_add]
          rw [e, mul_comm 2]
          gcongr
          rw [geom_sum_eq (by norm_num)]
          have : (0 : ℝ) ≤ (1 / 2) ^ (n + 1 - s) := by positivity
          rw [div_le_iff_of_neg (by norm_num)]
          linarith
        · rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]; positivity

lemma prod_bound_exp (P Q : ℝ) (hP : 10 < P) (hPQ : P ^ 2 < Q) :
    let S := (Icc 1 ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ))
    Real.exp (-(∑ p ∈ S, (1 : ℝ) / p)) ≤ 4 * Real.exp 80 * (Real.log P / Real.log Q) ∧
      ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ 4 * Real.exp 80 * (Real.log P / Real.log Q) ∧
      ∑ p ∈ S, (1 : ℝ) / p ≤ Real.log (Real.log Q) + 81 := by
  set S := (Icc 1 ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ)) with hS
  set a := ⌈P⌉₊ with ha
  set b := ⌊Q⌋₊ with hb
  have hP0 : 0 < P := by linarith
  have hQ100 : 100 < Q := by nlinarith
  have ha1 : P ≤ a := Nat.le_ceil P
  have ha2 : (a : ℝ) < P + 1 := Nat.ceil_lt_add_one hP0.le
  have hb1 : (b : ℝ) ≤ Q := Nat.floor_le (by linarith)
  have hb2 : Q - 1 < b := Nat.sub_one_lt_floor Q
  have ha10 : (10 : ℝ) < a := lt_of_lt_of_le hP ha1
  have hab : a ≤ b := by
    have : (a : ℝ) ≤ b := by nlinarith
    exact_mod_cast this
  have ha2' : 2 ≤ a := by exact_mod_cast (show (2 : ℝ) ≤ a by linarith)
  have hmert := mertens_second_Ioc_nat ha2' hab
  have hla : 2 ≤ Real.log (a : ℝ) := by
    rw [← Real.log_exp 2]
    exact Real.log_le_log (Real.exp_pos 2) (by
      have := Real.exp_one_lt_d9
      have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
      nlinarith [Real.exp_pos 1])
  have h160 : 160 / Real.log (a : ℝ) ≤ 80 := by rw [div_le_iff₀ (by linarith)]; linarith
  set T := (Ioc a b).filter Nat.Prime with hT
  have hTS : T ⊆ S := by
    intro p hp
    simp only [hT, hS, Finset.mem_filter, Finset.mem_Ioc, Finset.mem_Icc] at hp ⊢
    refine ⟨⟨by omega, hp.1.2⟩, hp.2, ?_⟩
    have : (a : ℝ) < p := by exact_mod_cast hp.1.1
    linarith
  have hnn : ∀ p ∈ S, (0 : ℝ) ≤ 1 / p := fun p _ => by positivity
  have hLT : ∑ p ∈ T, (1 : ℝ) / p ≤ ∑ p ∈ S, (1 : ℝ) / p :=
    Finset.sum_le_sum_of_subset_of_nonneg hTS (fun p hp _ => hnn p hp)
  rw [abs_le] at hmert
  have hlb : (b : ℝ) ≥ Real.sqrt Q := by
    have hsq : Real.sqrt Q * Real.sqrt Q = Q := Real.mul_self_sqrt (by linarith)
    have hs10 : 10 ≤ Real.sqrt Q := by
      rw [show (10 : ℝ) = Real.sqrt 100 by
        rw [show (100 : ℝ) = 10 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]]
      exact Real.sqrt_le_sqrt hQ100.le
    nlinarith
  have hlogb : Real.log Q / 2 ≤ Real.log (b : ℝ) := by
    have : Real.log (Real.sqrt Q) = Real.log Q / 2 := Real.log_sqrt (by linarith)
    rw [← this]; exact Real.log_le_log (Real.sqrt_pos.2 (by linarith)) hlb
  have hloga : Real.log (a : ℝ) ≤ 2 * Real.log P := by
    have h1 : (a : ℝ) ≤ P ^ 2 := by nlinarith
    have : Real.log (P ^ 2) = 2 * Real.log P := by rw [Real.log_pow]; norm_num
    rw [← this]; exact Real.log_le_log (by linarith) h1
  have hlP : 0 < Real.log P := Real.log_pos (by linarith)
  have hlQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hlbpos : 0 < Real.log (b : ℝ) := by linarith
  have hlapos : 0 < Real.log (a : ℝ) := by linarith
  have hexp_bound : Real.exp (-(∑ p ∈ S, (1 : ℝ) / p)) ≤ 4 * Real.exp 80 * (Real.log P / Real.log Q) := by
    have hL : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) - 80 ≤ ∑ p ∈ S, (1 : ℝ) / p := by linarith
    have h1 : Real.exp (-(∑ p ∈ S, (1 : ℝ) / p)) ≤
        Real.exp (80 - Real.log (Real.log (b : ℝ) / Real.log (a : ℝ))) :=
      Real.exp_le_exp.2 (by linarith)
    refine h1.trans ?_
    rw [Real.exp_sub, Real.exp_log (by positivity), div_div_eq_mul_div, mul_div_assoc]
    have h2 : Real.log (a : ℝ) / Real.log (b : ℝ) ≤ 4 * (Real.log P / Real.log Q) := by
      rw [div_le_iff₀ hlbpos]
      calc Real.log (a : ℝ) ≤ 2 * Real.log P := hloga
        _ = 4 * (Real.log P / Real.log Q) * (Real.log Q / 2) := by field_simp; ring
        _ ≤ 4 * (Real.log P / Real.log Q) * Real.log (b : ℝ) := by gcongr
    calc Real.exp 80 * (Real.log (a : ℝ) / Real.log (b : ℝ)) ≤ Real.exp 80 * (4 * (Real.log P / Real.log Q)) := by
          gcongr
      _ = 4 * Real.exp 80 * (Real.log P / Real.log Q) := by ring
  refine ⟨hexp_bound, ?_, ?_⟩
  · have hprod : ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ ∏ p ∈ S, Real.exp (-(1 / (p : ℝ))) := by
      apply Finset.prod_le_prod
      · intro p hp
        have hp2 : 2 ≤ p := (Finset.mem_filter.1 hp).2.1.two_le
        have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
        linarith
      · intro p _
        have := Real.add_one_le_exp (-(1 / (p : ℝ)))
        linarith
    rw [← Real.exp_sum, Finset.sum_neg_distrib] at hprod
    exact hprod.trans hexp_bound
  · have hSdiff : ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ p ∈ T, (1 : ℝ) / p + 1 := by
      have hsub : S ⊆ insert a T := by
        intro p hp
        simp only [hS, hT, Finset.mem_filter, Finset.mem_Icc, Finset.mem_insert, Finset.mem_Ioc] at hp ⊢
        by_cases hpa : p = a
        · exact Or.inl hpa
        · right
          refine ⟨⟨?_, hp.1.2⟩, hp.2.1⟩
          have h1 : P ≤ (p : ℝ) := hp.2.2
          have h2 : a ≤ p := Nat.ceil_le.2 h1
          omega
      calc ∑ p ∈ S, (1 : ℝ) / p ≤ ∑ p ∈ insert a T, (1 : ℝ) / p :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => by positivity)
        _ ≤ (1 : ℝ) / a + ∑ p ∈ T, (1 : ℝ) / p := by
            by_cases haT : a ∈ T
            · rw [Finset.insert_eq_of_mem haT]
              have : (0 : ℝ) ≤ 1 / a := by positivity
              linarith
            · rw [Finset.sum_insert haT]
        _ ≤ ∑ p ∈ T, (1 : ℝ) / p + 1 := by
            have : (1 : ℝ) / a ≤ 1 := by rw [div_le_one (by linarith)]; linarith
            linarith
    have h1 : Real.log (Real.log (b : ℝ) / Real.log (a : ℝ)) ≤ Real.log (Real.log Q) := by
      rw [Real.log_div hlbpos.ne' hlapos.ne']
      have h2 : Real.log (Real.log (b : ℝ)) ≤ Real.log (Real.log Q) :=
        Real.log_le_log hlbpos (Real.log_le_log (by linarith) hb1)
      have h3 : 0 ≤ Real.log (Real.log (a : ℝ)) := Real.log_nonneg (by linarith)
      linarith
    linarith

lemma interval_count (X P Q : ℝ) (hX : 0 ≤ X) (hP : 10 < P) (hPQ : P ^ 2 < Q) (d₀ : ℕ)
    (hd : 2 * Real.exp 1 * (Real.log (Real.log Q) + 81) ≤ 2 * d₀ + 1) :
    (((Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)).card : ℝ) ≤
      X * (4 * Real.exp 80 * (Real.log P / Real.log Q)) + X * (2 * (1 / 2) ^ (2 * d₀ + 1)) +
        (2 * d₀ + 2) * (Q + 1) ^ (2 * d₀ + 1) := by
  set S := (Icc 1 ⌊Q⌋₊).filter (fun p : ℕ => p.Prime ∧ P ≤ (p : ℝ)) with hS
  have hSp : ∀ p ∈ S, p.Prime := fun p hp => (Finset.mem_filter.1 hp).2.1
  have hQ0 : 0 < Q := by nlinarith
  have hfeq : (Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q) =
      (Icc 1 ⌊X⌋₊).filter (fun m => ∀ p ∈ S, ¬p ∣ m) := by
    apply Finset.filter_congr
    intro n _
    constructor
    · intro h p hp hpn
      simp only [hS, Finset.mem_filter, Finset.mem_Icc] at hp
      exact h ⟨p, hp.2.1, hpn, hp.2.2, le_trans (by exact_mod_cast hp.1.2) (Nat.floor_le hQ0.le)⟩
    · rintro h ⟨p, hp, hpn, h1, h2⟩
      refine h p ?_ hpn
      simp only [hS, Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hp.one_lt.le, Nat.le_floor h2⟩, hp, h1⟩
  rw [hfeq]
  have hb := coprime_count_bonferroni S hSp ⌊X⌋₊ d₀
  simp only at hb
  rw [abs_le] at hb
  obtain ⟨_, hprod, hsum⟩ := prod_bound_exp P Q hP hPQ
  rw [← hS] at hprod hsum
  have hM : (⌊X⌋₊ : ℝ) ≤ X := Nat.floor_le hX
  have hprod0 : 0 ≤ ∏ p ∈ S, (1 - (1 : ℝ) / p) := by
    apply Finset.prod_nonneg
    intro p hp
    have hp2 := (hSp p hp).two_le
    have : (1 : ℝ) / p ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ p)
    linarith
  have hL0 : 0 ≤ ∑ p ∈ S, (1 : ℝ) / p := Finset.sum_nonneg fun p _ => by positivity
  have htail := tail_bound (∑ p ∈ S, (1 : ℝ) / p) hL0 (2 * d₀ + 1) S.card (by
    have : 2 * Real.exp 1 * (∑ p ∈ S, (1 : ℝ) / p) ≤ 2 * Real.exp 1 * (Real.log (Real.log Q) + 81) := by
      gcongr
    push_cast; linarith) (by omega)
  have htail0 : 0 ≤ ∑ k ∈ Icc (2 * d₀ + 1) S.card, (∑ p ∈ S, (1 : ℝ) / p) ^ k / (Nat.factorial k : ℝ) :=
    Finset.sum_nonneg fun k _ => by positivity
  have hcardS : (S.card : ℝ) ≤ Q := by
    have h1 : S.card ≤ ⌊Q⌋₊ := by
      calc S.card ≤ (Icc 1 ⌊Q⌋₊).card := Finset.card_filter_le _ _
        _ = ⌊Q⌋₊ := by simp
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le hQ0.le)
  have hpow : ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k ≤ (2 * d₀ + 2) * (Q + 1) ^ (2 * d₀ + 1) := by
    calc ∑ k ∈ range (2 * d₀ + 2), (S.card : ℝ) ^ k ≤ ∑ k ∈ range (2 * d₀ + 2), (Q + 1) ^ (2 * d₀ + 1) := by
          refine Finset.sum_le_sum fun k hk => ?_
          rw [Finset.mem_range] at hk
          calc (S.card : ℝ) ^ k ≤ (Q + 1) ^ k := by gcongr; linarith
            _ ≤ (Q + 1) ^ (2 * d₀ + 1) := pow_le_pow_right₀ (by linarith) (by omega)
      _ = (2 * d₀ + 2) * (Q + 1) ^ (2 * d₀ + 1) := by
          rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; push_cast; ring
  have h1 : (⌊X⌋₊ : ℝ) * ∏ p ∈ S, (1 - (1 : ℝ) / p) ≤ X * (4 * Real.exp 80 * (Real.log P / Real.log Q)) :=
    mul_le_mul hM hprod hprod0 hX
  have h2 : (⌊X⌋₊ : ℝ) * ∑ k ∈ Icc (2 * d₀ + 1) S.card,
      (∑ p ∈ S, (1 : ℝ) / p) ^ k / (Nat.factorial k : ℝ) ≤ X * (2 * (1 / 2) ^ (2 * d₀ + 1)) :=
    mul_le_mul hM htail htail0 hX
  linarith [hb.2]

lemma eventually_log_pow_le_sqrt (k : ℕ) (δ : ℝ) (hδ : 0 < δ) :
    ∀ᶠ x : ℝ in Filter.atTop, Real.log x ^ k ≤ δ * Real.sqrt x := by
  have h := (isLittleO_log_rpow_rpow_atTop (k : ℝ) (by norm_num : (0 : ℝ) < 1 / 2)).bound hδ
  filter_upwards [h, Filter.eventually_ge_atTop (1 : ℝ)] with x hx hx1
  have hlog : 0 ≤ Real.log x := Real.log_nonneg hx1
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), Real.rpow_natCast] at hx
  rw [Real.sqrt_eq_rpow]
  exact hx

lemma poly_ineq_pair (r : ℝ) (hr : 1000 ≤ r) : (24 * r + 1960) * (r ^ 2 + 2) ≤ r ^ 4 - 3 * r := by
  nlinarith [sq_nonneg (r - 1000),
    mul_nonneg (by linarith : (0 : ℝ) ≤ r - 1000) (by linarith : (0 : ℝ) ≤ r),
    mul_nonneg (mul_nonneg (by linarith : (0 : ℝ) ≤ r - 1000) (by linarith : (0 : ℝ) ≤ r))
      (by linarith : (0 : ℝ) ≤ r)]

lemma eventually_X_all : ∃ X₁ : ℝ, ∀ X : ℝ, X₁ ≤ X →
    2 ≤ Real.log X ∧
    let D := ⌈2 * Real.exp 1 * (Real.log (Real.log X) + 81)⌉₊
    ((2 * (D : ℝ) + 2) ^ 2) * (Real.exp (Real.sqrt (Real.log X)) + 1) ^ (4 * D + 1) ≤
      X / Real.log X ^ 3 ∧
    2 * (1 / 2 : ℝ) ^ (2 * D + 1) ≤ 1 / Real.log X ^ 2 ∧
    Real.exp (Real.sqrt (Real.log X)) ≤ X / Real.log X := by
  have e1 : ∀ᶠ X : ℝ in Filter.atTop, (10 : ℝ) ^ 12 ≤ Real.log X :=
    Real.tendsto_log_atTop.eventually (Filter.eventually_ge_atTop _)
  have e2 : ∀ᶠ X : ℝ in Filter.atTop, Real.log (Real.log X) ^ 2 ≤ 1 * Real.sqrt (Real.log X) :=
    Real.tendsto_log_atTop.eventually (eventually_log_pow_le_sqrt 2 1 one_pos)
  obtain ⟨X₁, hX₁⟩ := Filter.eventually_atTop.1 (e1.and e2)
  refine ⟨max X₁ 1, fun X hX => ?_⟩
  obtain ⟨a1, a2⟩ := hX₁ X (le_trans (le_max_left _ _) hX)
  set x := Real.log X with hx
  set y := Real.log x with hy
  have hx2 : 2 ≤ x := by linarith
  have hX0 : 0 < X := by linarith [le_max_right X₁ 1, hX]
  set D := ⌈2 * Real.exp 1 * (y + 81)⌉₊ with hD
  have hy0 : 0 ≤ y := Real.log_nonneg (by linarith)
  have he3 : Real.exp 1 ≤ 3 := by have := Real.exp_one_lt_d9; linarith
  have he2 : 2 ≤ Real.exp 1 := by have := Real.add_one_le_exp (1 : ℝ); linarith
  have hDle : (D : ℝ) ≤ 6 * y + 487 := by
    have := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ 2 * Real.exp 1 * (y + 81))
    nlinarith
  have hDge : 2 * Real.exp 1 * (y + 81) ≤ D := Nat.le_ceil _
  set sx := Real.sqrt x with hsx
  set r := Real.sqrt sx with hr
  have hsx0 : 0 ≤ sx := Real.sqrt_nonneg _
  have hsx2 : sx * sx = x := Real.mul_self_sqrt (by linarith)
  have hr2 : r * r = sx := Real.mul_self_sqrt hsx0
  have hr0 : 0 ≤ r := Real.sqrt_nonneg _
  have hr1000 : 1000 ≤ r := by
    by_contra hc; push Not at hc
    have h1 : sx < 1000 ^ 2 := by nlinarith
    have h2 : x < (1000 ^ 2) ^ 2 := by nlinarith
    norm_num at h2; linarith
  have hyr : y ≤ r := by
    have h1 : y ^ 2 ≤ sx := by linarith
    nlinarith
  have hx4 : x = r ^ 4 := by rw [← hsx2, ← hr2]; ring
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · set E := Real.exp sx with hE
    have hE1 : 1 ≤ E := Real.one_le_exp hsx0
    have h1 : (2 * (D : ℝ) + 2) ^ 2 ≤ Real.exp (4 * (D : ℝ) + 4) := by
      have h1a : 2 * (D : ℝ) + 2 ≤ Real.exp (2 * (D : ℝ) + 2) := by
        have := Real.add_one_le_exp (2 * (D : ℝ) + 2); linarith
      calc (2 * (D : ℝ) + 2) ^ 2 ≤ Real.exp (2 * (D : ℝ) + 2) ^ 2 :=
            pow_le_pow_left₀ (by positivity) h1a 2
        _ = Real.exp (4 * (D : ℝ) + 4) := by
            rw [sq, ← Real.exp_add]; congr 1; ring
    have h2 : (E + 1) ^ (4 * D + 1) ≤ Real.exp ((4 * (D : ℝ) + 1) * (sx + 1)) := by
      have hE2 : E + 1 ≤ Real.exp (sx + 1) := by
        rw [Real.exp_add]; nlinarith
      calc (E + 1) ^ (4 * D + 1) ≤ Real.exp (sx + 1) ^ (4 * D + 1) := by gcongr
        _ = Real.exp ((4 * (D : ℝ) + 1) * (sx + 1)) := by
            rw [← Real.exp_nat_mul]; push_cast; ring_nf
    have h3 : ((2 * (D : ℝ) + 2) ^ 2) * (E + 1) ^ (4 * D + 1) ≤
        Real.exp ((4 * (D : ℝ) + 4) * (sx + 2)) := by
      calc ((2 * (D : ℝ) + 2) ^ 2) * (E + 1) ^ (4 * D + 1)
          ≤ Real.exp (4 * (D : ℝ) + 4) * Real.exp ((4 * (D : ℝ) + 1) * (sx + 1)) :=
            mul_le_mul h1 h2 (by positivity) (by positivity)
        _ = Real.exp ((4 * (D : ℝ) + 4) + (4 * (D : ℝ) + 1) * (sx + 1)) := (Real.exp_add _ _).symm
        _ ≤ Real.exp ((4 * (D : ℝ) + 4) * (sx + 2)) := by
            apply Real.exp_le_exp.2; nlinarith
    have h4 : (4 * (D : ℝ) + 4) * (sx + 2) ≤ x - 3 * y := by
      have hp := poly_ineq_pair r hr1000
      have h4a : (4 * (D : ℝ) + 4) * (sx + 2) ≤ (24 * r + 1960) * (r ^ 2 + 2) := by
        have : 4 * (D : ℝ) + 4 ≤ 24 * r + 1960 := by linarith
        have hs : sx + 2 = r ^ 2 + 2 := by rw [← hr2]; ring
        rw [hs]; gcongr
      linarith
    have h5 : X / x ^ 3 = Real.exp (x - 3 * y) := by
      rw [Real.exp_sub, hx, Real.exp_log hX0, show (3 : ℝ) * y = ((3 : ℕ) : ℝ) * y by norm_num,
        Real.exp_nat_mul, hy, Real.exp_log (by linarith)]
    rw [h5]
    exact h3.trans (Real.exp_le_exp.2 h4)
  · have hl2 : (0.69 : ℝ) ≤ Real.log 2 := by
      have := Real.log_two_gt_d9; linarith
    have hl2' : Real.log 2 ≤ 1 := by
      have := Real.log_two_lt_d9; linarith
    have hn : (8 : ℝ) * (y + 81) ≤ ((2 * D + 1 : ℕ) : ℝ) := by push_cast; nlinarith
    have h2n : (2 : ℝ) ^ (2 * D + 1) = Real.exp (((2 * D + 1 : ℕ) : ℝ) * Real.log 2) := by
      rw [Real.exp_nat_mul, Real.exp_log (by norm_num)]
    have hbig : 2 * y + Real.log 2 ≤ ((2 * D + 1 : ℕ) : ℝ) * Real.log 2 := by nlinarith
    have h2x : 2 * x ^ 2 ≤ (2 : ℝ) ^ (2 * D + 1) := by
      rw [h2n]
      calc 2 * x ^ 2 = Real.exp (2 * y + Real.log 2) := by
            rw [Real.exp_add, show (2 : ℝ) * y = ((2 : ℕ) : ℝ) * y by norm_num,
              Real.exp_nat_mul, hy, Real.exp_log (by linarith), Real.exp_log (by norm_num)]; ring
        _ ≤ _ := Real.exp_le_exp.2 hbig
    rw [one_div_pow, ← div_eq_mul_one_div, div_le_div_iff₀ (by positivity) (by positivity)]
    linarith
  · have h5 : X / x = Real.exp (x - y) := by
      rw [Real.exp_sub, hx, Real.exp_log hX0, hy, Real.exp_log (by linarith)]
    rw [h5]
    apply Real.exp_le_exp.2
    have hpoly : r ^ 2 ≤ r ^ 4 - r := by
      nlinarith [sq_nonneg (r - 1000),
        mul_nonneg (by linarith : (0 : ℝ) ≤ r - 1000) (by linarith : (0 : ℝ) ≤ r)]
    linarith

lemma interval_sieve : ∃ X₁ : ℝ, ∀ X P Q : ℝ, X₁ ≤ X → 10 < P → P < Q →
    Q ≤ Real.exp (Real.sqrt (Real.log X)) →
    (((Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)).card : ℝ) ≤
      (4 * Real.exp 80 + 4) * (Real.log P / Real.log Q) * X := by
  obtain ⟨X₁, hX₁⟩ := eventually_X_all
  refine ⟨max X₁ 1, fun X P Q hX hP hPQ hQ => ?_⟩
  obtain ⟨b1, b2, b3, _⟩ := hX₁ X (le_trans (le_max_left _ _) hX)
  have hX0 : 0 < X := by linarith [le_max_right X₁ 1]
  have hlP : 1 ≤ Real.log P := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hlQ : 0 < Real.log Q := Real.log_pos (by linarith)
  have hρ0 : 0 ≤ Real.log P / Real.log Q := by positivity
  have hcard : (((Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)).card : ℝ) ≤ X := by
    have h1 := Finset.card_filter_le (Icc 1 ⌊X⌋₊) (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P ≤ (p : ℝ) ∧ (p : ℝ) ≤ Q)
    rw [Nat.card_Icc, Nat.add_sub_cancel] at h1
    exact le_trans (by exact_mod_cast h1) (Nat.floor_le hX0.le)
  have hC : (2 : ℝ) ≤ 4 * Real.exp 80 + 4 := by have := Real.exp_pos 80; linarith
  rcases le_or_gt Q (P ^ 2) with hsmall | hbig
  · have h1 : Real.log Q ≤ 2 * Real.log P := by
      have : Real.log (P ^ 2) = 2 * Real.log P := by rw [Real.log_pow]; norm_num
      rw [← this]; exact Real.log_le_log (by linarith) hsmall
    have h2 : 1 / 2 ≤ Real.log P / Real.log Q := by
      rw [le_div_iff₀ hlQ]; linarith
    calc _ ≤ X := hcard
      _ = 2 * (1 / 2) * X := by ring
      _ ≤ (4 * Real.exp 80 + 4) * (Real.log P / Real.log Q) * X := by gcongr
  · set D := ⌈2 * Real.exp 1 * (Real.log (Real.log X) + 81)⌉₊ with hD
    have hlQx : Real.log Q ≤ Real.log X := by
      have h1 : Real.log Q ≤ Real.sqrt (Real.log X) := by
        rw [← Real.log_exp (Real.sqrt (Real.log X))]; exact Real.log_le_log (by linarith) hQ
      have h2 : Real.sqrt (Real.log X) ≤ Real.log X := by
        have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ Real.log X by linarith)
        have hs1 : 1 ≤ Real.sqrt (Real.log X) := by
          rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
        nlinarith
      linarith
    have hd : 2 * Real.exp 1 * (Real.log (Real.log Q) + 81) ≤ 2 * D + 1 := by
      have h1 : Real.log (Real.log Q) ≤ Real.log (Real.log X) := Real.log_le_log hlQ hlQx
      have h2 : 2 * Real.exp 1 * (Real.log (Real.log X) + 81) ≤ D := Nat.le_ceil _
      have h3 : 2 * Real.exp 1 * (Real.log (Real.log Q) + 81) ≤ 2 * Real.exp 1 * (Real.log (Real.log X) + 81) := by
        gcongr
      have : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      linarith
    have hic := interval_count X P Q hX0.le hP hbig D hd
    have hinvx : 1 / Real.log X ≤ Real.log P / Real.log Q := by
      rw [div_le_div_iff₀ (by linarith) hlQ]; nlinarith
    have hinvx2 : 1 / Real.log X ^ 2 ≤ 1 / Real.log X := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have hinvx3 : 1 / Real.log X ^ 3 ≤ 1 / Real.log X := by
      rw [div_le_div_iff₀ (by positivity) (by linarith)]; nlinarith
    have hterm2 : X * (2 * (1 / 2) ^ (2 * D + 1)) ≤ X * (Real.log P / Real.log Q) := by
      gcongr; exact (b3.trans hinvx2).trans hinvx
    have hterm3 : (2 * (D : ℝ) + 2) * (Q + 1) ^ (2 * D + 1) ≤ X * (Real.log P / Real.log Q) := by
      have hQ0 : 0 < Q := by nlinarith
      have h2d1 : (1 : ℝ) ≤ 2 * (D : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) D]
      have hE1 : (1 : ℝ) ≤ Real.exp (Real.sqrt (Real.log X)) + 1 := by
        have := Real.exp_pos (Real.sqrt (Real.log X)); linarith
      calc (2 * (D : ℝ) + 2) * (Q + 1) ^ (2 * D + 1)
          ≤ ((2 * (D : ℝ) + 2) ^ 2) * (Real.exp (Real.sqrt (Real.log X)) + 1) ^ (4 * D + 1) := by
            have hA : 2 * (D : ℝ) + 2 ≤ (2 * (D : ℝ) + 2) ^ 2 := by nlinarith
            have hB : (Q + 1) ^ (2 * D + 1) ≤ (Real.exp (Real.sqrt (Real.log X)) + 1) ^ (4 * D + 1) :=
              (pow_le_pow_left₀ (by linarith) (by linarith) _).trans
                (pow_le_pow_right₀ hE1 (by omega))
            exact mul_le_mul hA hB (pow_nonneg (by linarith) _) (by positivity)
        _ ≤ X / Real.log X ^ 3 := b2
        _ = X * (1 / Real.log X ^ 3) := by ring
        _ ≤ X * (Real.log P / Real.log Q) := mul_le_mul_of_nonneg_left (hinvx3.trans hinvx) hX0.le
    calc _ ≤ X * (4 * Real.exp 80 * (Real.log P / Real.log Q)) + X * (2 * (1 / 2) ^ (2 * D + 1)) +
          (2 * D + 2) * (Q + 1) ^ (2 * D + 1) := hic
      _ ≤ X * (4 * Real.exp 80 * (Real.log P / Real.log Q)) + X * (Real.log P / Real.log Q) +
          X * (Real.log P / Real.log Q) := by linarith
      _ ≤ (4 * Real.exp 80 + 4) * (Real.log P / Real.log Q) * X := by nlinarith

lemma jfacts (P₁ Q₁ : ℝ) (hP : 10 < P₁) (hPQ : P₁ < Q₁) (j : ℕ) (hj : 2 ≤ j) :
    10 < Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁) ∧
    Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁) ^ 2 <
      Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j) ∧
    Real.log (Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) /
      Real.log (Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) =
        (Real.log P₁ / Real.log Q₁) / (j : ℝ) ^ 2 ∧
    (j : ℝ) ≤ (j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j := by
  have hLP : 1 < Real.log P₁ := by
    rw [← Real.log_exp 1]; exact Real.log_lt_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hLPQ : Real.log P₁ < Real.log Q₁ := Real.log_lt_log (by linarith) hPQ
  have hj1 : (1 : ℝ) ≤ j := by exact_mod_cast (by omega : 1 ≤ j)
  have hjj : (1 : ℝ) ≤ (j : ℝ) ^ (4 * j) := one_le_pow₀ hj1
  have hLQj : (1 : ℝ) ≤ Real.log Q₁ ^ (j - 1) := one_le_pow₀ (by linarith)
  have hQsplit : Real.log Q₁ ^ j = Real.log Q₁ ^ (j - 1) * Real.log Q₁ := by
    rw [← pow_succ]; congr 1; omega
  have hjsplit : (j : ℝ) ^ (4 * j + 2) = (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 := by rw [pow_add]
  have hj2 : (4 : ℝ) ≤ (j : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ j := by exact_mod_cast hj
    nlinarith
  refine ⟨?_, ?_, ?_, ?_⟩
  · have h1 : Real.log P₁ ≤ (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁ := by
      have := one_le_mul_of_one_le_of_one_le hjj hLQj
      nlinarith
    calc (10 : ℝ) < P₁ := hP
      _ = Real.exp (Real.log P₁) := (Real.exp_log (by linarith)).symm
      _ ≤ _ := Real.exp_le_exp.2 h1
  · rw [sq, ← Real.exp_add]
    apply Real.exp_lt_exp.2
    rw [hjsplit, hQsplit]
    have hpos : 0 < (j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) := by positivity
    have : 2 * Real.log P₁ < (j : ℝ) ^ 2 * Real.log Q₁ := by nlinarith
    nlinarith
  · rw [Real.log_exp, Real.log_exp, hjsplit, hQsplit]
    have : (0 : ℝ) < Real.log Q₁ := by linarith
    field_simp
  · rw [hjsplit]
    have h1 : (j : ℝ) ≤ (j : ℝ) ^ 2 := by nlinarith
    have h2 : (1 : ℝ) ≤ Real.log Q₁ ^ j := one_le_pow₀ (by linarith)
    have h3 : (j : ℝ) ^ 2 ≤ (j : ℝ) ^ (4 * j) * (j : ℝ) ^ 2 := by nlinarith
    nlinarith

theorem h3_proof : SieveBound := by
  obtain ⟨X₁, hX₁⟩ := interval_sieve
  refine ⟨2 * (4 * Real.exp 80 + 4), max X₁ 1, by positivity,
    fun X X₀ P₁ Q₁ hX hX₀1 hX₀2 hP hPQ hQ => ?_⟩
  intro S
  have hX1 : 1 ≤ X := le_trans (le_max_right _ _) hX
  have hXX₁ : X₁ ≤ X := le_trans (le_max_left _ _) hX
  set C₀ : ℝ := 4 * Real.exp 80 + 4 with hC₀
  set ρ := Real.log P₁ / Real.log Q₁ with hρ
  have hρ0 : 0 ≤ ρ := div_nonneg (Real.log_nonneg (by linarith)) (Real.log_nonneg (by linarith))
  set B := Real.exp (Real.sqrt (Real.log X₀)) with hB
  have hX₀pos : 0 < X₀ := lt_of_lt_of_le (Real.sqrt_pos.2 (by linarith)) hX₀1
  have hBX : B ≤ Real.exp (Real.sqrt (Real.log X)) :=
    Real.exp_le_exp.2 (Real.sqrt_le_sqrt (Real.log_le_log hX₀pos hX₀2))
  set J := ⌊Real.sqrt (Real.log X₀)⌋₊ + 1 with hJ
  have hper : ∀ j : ℕ, 1 ≤ j →
      (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ B →
      j ≤ J ∧
      (((Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
        (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
        (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)))).card : ℝ) ≤
        C₀ * (ρ / (j : ℝ) ^ 2) * X := by
    intro j hj hQj
    by_cases hj1 : j = 1
    · subst hj1
      simp only [if_true] at hQj ⊢
      refine ⟨by omega, ?_⟩
      have := hX₁ X P₁ Q₁ hXX₁ hP hPQ (hQj.trans hBX)
      simpa using this
    · simp only [hj1, if_false] at hQj ⊢
      obtain ⟨f1, f2, f3, f4⟩ := jfacts P₁ Q₁ hP hPQ j (by omega)
      have f2' : Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁) <
          Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j) := by
        nlinarith
      refine ⟨?_, ?_⟩
      · have h1 : (j : ℝ) ≤ Real.sqrt (Real.log X₀) := by
          have := Real.log_le_log (Real.exp_pos _) hQj
          rw [Real.log_exp, hB, Real.log_exp] at this
          linarith
        have := Nat.le_floor h1
        omega
      · have := hX₁ X _ _ hXX₁ f1 f2' (hQj.trans hBX)
        rw [f3] at this
        exact this
  have hsum : ∑ n ∈ Icc 1 ⌊X⌋₊, Sᶜ.indicator (fun _ => (1 : ℝ)) n =
      (((Icc 1 ⌊X⌋₊).filter (fun n => n ∉ S)).card : ℝ) := by
    rw [Finset.card_filter, Nat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    by_cases hn : n ∈ S <;> simp [Set.indicator, hn]
  rw [hsum]
  have hsub : (Icc 1 ⌊X⌋₊).filter (fun n => n ∉ S) ⊆
      ((Icc 1 J).filter (fun j : ℕ =>
        (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ B)).biUnion
        (fun j : ℕ => (Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
          (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
          (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)))) := by
    intro n hn
    rw [Finset.mem_filter] at hn
    obtain ⟨hnI, hnS⟩ := hn
    have : ∃ j : ℕ, 1 ≤ j ∧
        (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ B ∧
        ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
          (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
          (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) := by
      by_contra hcon
      apply hnS
      intro j hj hQj
      by_contra hne
      exact hcon ⟨j, hj, hQj, hne⟩
    obtain ⟨j, hj, hQj, hne⟩ := this
    rw [Finset.mem_biUnion]
    refine ⟨j, ?_, ?_⟩
    · rw [Finset.mem_filter, Finset.mem_Icc]
      exact ⟨⟨hj, (hper j hj hQj).1⟩, hQj⟩
    · rw [Finset.mem_filter]; exact ⟨hnI, hne⟩
  have hcard := (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have hcardr : (((Icc 1 ⌊X⌋₊).filter (fun n => n ∉ S)).card : ℝ) ≤
      ∑ j ∈ (Icc 1 J).filter (fun j : ℕ =>
        (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ B),
        (((Icc 1 ⌊X⌋₊).filter (fun n => ¬ ∃ p : ℕ, p.Prime ∧ p ∣ n ∧
          (if j = 1 then P₁ else Real.exp ((j : ℝ) ^ (4 * j) * Real.log Q₁ ^ (j - 1) * Real.log P₁)) ≤ p ∧
          (p : ℝ) ≤ (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)))).card : ℝ) := by
    exact_mod_cast hcard
  refine hcardr.trans ?_
  have hX0 : (0 : ℝ) ≤ X := by linarith
  calc _ ≤ ∑ j ∈ (Icc 1 J).filter (fun j : ℕ =>
        (if j = 1 then Q₁ else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log Q₁ ^ j)) ≤ B),
        C₀ * (ρ / (j : ℝ) ^ 2) * X := by
        refine Finset.sum_le_sum fun j hj => ?_
        rw [Finset.mem_filter, Finset.mem_Icc] at hj
        exact (hper j hj.1.1 hj.2).2
    _ ≤ ∑ j ∈ Icc 1 J, C₀ * (ρ / (j : ℝ) ^ 2) * X :=
        Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) (fun _ _ _ => by positivity)
    _ = C₀ * ρ * X * ∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹ := by
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    _ ≤ C₀ * ρ * X * 2 := by
        gcongr
        have hIoo : Icc 1 J = Ioo 0 (J + 1) := by
          ext j; simp only [Finset.mem_Icc, Finset.mem_Ioo]; omega
        rw [hIoo]
        have := sum_Ioo_inv_sq_le (α := ℝ) 0 (J + 1)
        simpa using this
    _ = 2 * C₀ * ρ * X := by ring

/- ## Section 2: CRT Counting and 2-Set / 2D Bonferroni Sieve -/

lemma prod_primes_coprime (A₁ A₂ : Finset ℕ) (h₁ : ∀ p ∈ A₁, p.Prime)
    (h₂ : ∀ q ∈ A₂, q.Prime) (hdisj : Disjoint A₁ A₂) :
    Nat.Coprime (∏ p ∈ A₁, p) (∏ q ∈ A₂, q) := by
  refine Nat.Coprime.prod_left fun p hp => ?_
  refine Nat.Coprime.prod_right fun q hq => ?_
  have hne : p ≠ q := fun h => (Finset.disjoint_left.mp hdisj hp) (h ▸ hq)
  exact (Nat.coprime_primes (h₁ p hp) (h₂ q hq)).mpr hne

lemma card_Icc_mod_eq_approx (M D r₀ : ℕ) (hD : 0 < D) (hr : r₀ < D) :
    |(((Icc 1 M).filter (fun m => m % D = r₀)).card : ℝ) - (M : ℝ) / (D : ℝ)| ≤ 1 := by
  have hDR : (0 : ℝ) < (D : ℝ) := by exact_mod_cast hD
  rcases Nat.eq_zero_or_pos r₀ with rfl | hr0
  · have hbij : (Icc 1 M).filter (fun m => m % D = 0) =
        (Icc 1 (M / D)).image (fun k => D * k) := by
      ext m
      simp only [mem_filter, mem_Icc, mem_image, Nat.dvd_iff_mod_eq_zero.symm]
      constructor
      · rintro ⟨⟨hm1, hmM⟩, k, rfl⟩
        refine ⟨k, ⟨?_, ?_⟩, rfl⟩
        · by_contra hk0; push Not at hk0; interval_cases k; simp at hm1
        · exact (Nat.le_div_iff_mul_le hD).mpr (by rw [mul_comm]; exact hmM)
      · rintro ⟨k, ⟨hk1, hkdiv⟩, rfl⟩
        exact ⟨⟨Nat.mul_pos hD hk1, by rw [mul_comm]; exact (Nat.le_div_iff_mul_le hD).mp hkdiv⟩,
          dvd_mul_right D k⟩
    rw [hbij, card_image_of_injective _ (mul_right_injective₀ hD.ne'), Nat.card_Icc,
      Nat.add_sub_cancel, abs_le]
    constructor
    · have h1 : M < (M / D + 1) * D := by
        have := Nat.div_add_mod M D
        have := Nat.mod_lt M hD
        nlinarith
      have h2 : (M : ℝ) < (((M / D : ℕ) : ℝ) + 1) * (D : ℝ) := by exact_mod_cast h1
      have h3 : (M : ℝ) / (D : ℝ) < ((M / D : ℕ) : ℝ) + 1 := (div_lt_iff₀ hDR).mpr h2
      linarith
    · have h1 : ((M / D : ℕ) : ℝ) ≤ (M : ℝ) / (D : ℝ) := by
        rw [le_div_iff₀ hDR]
        exact_mod_cast Nat.div_mul_le_self M D
      linarith
  · by_cases hMr : M < r₀
    · have hemp : (Icc 1 M).filter (fun m => m % D = r₀) = ∅ := by
        ext m
        simp only [mem_filter, mem_Icc, notMem_empty, iff_false]
        rintro ⟨⟨_, hmM⟩, hmod⟩
        have hlt : m < D := by omega
        rw [Nat.mod_eq_of_lt hlt] at hmod
        omega
      rw [hemp, card_empty, Nat.cast_zero, zero_sub, abs_neg,
        abs_of_nonneg (by positivity)]
      rw [div_le_one hDR]
      exact_mod_cast (show M ≤ D by omega)
    · push Not at hMr
      have hbij : (Icc 1 M).filter (fun m => m % D = r₀) =
          (range ((M - r₀) / D + 1)).image (fun q => q * D + r₀) := by
        ext m
        simp only [mem_filter, mem_Icc, mem_image, mem_range]
        constructor
        · rintro ⟨⟨_, hmM⟩, hmod⟩
          refine ⟨m / D, ?_, ?_⟩
          · have hdm : m / D * D + r₀ = m := by
              rw [← hmod, mul_comm]; exact Nat.div_add_mod m D
            have hle : m / D * D ≤ M - r₀ := by omega
            have hdiv := (Nat.le_div_iff_mul_le hD).mpr hle
            omega
          · rw [← hmod, mul_comm]; exact Nat.div_add_mod m D
        · rintro ⟨q, hq, rfl⟩
          have hqle : q ≤ (M - r₀) / D := by omega
          have hqm : q * D ≤ M - r₀ := (Nat.le_div_iff_mul_le hD).mp hqle
          refine ⟨⟨by omega, by omega⟩, ?_⟩
          rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hr]
      have hinj : Function.Injective (fun q : ℕ => q * D + r₀) := by
        intro q₁ q₂ hq
        dsimp only at hq
        have h1 : q₁ * D = q₂ * D := by omega
        exact Nat.eq_of_mul_eq_mul_right hD h1
      rw [hbij, card_image_of_injective _ hinj, card_range, abs_le]
      push_cast
      constructor
      · have h1 : M - r₀ < ((M - r₀) / D + 1) * D := by
          have := Nat.div_add_mod (M - r₀) D
          have := Nat.mod_lt (M - r₀) hD
          nlinarith
        have h2a : M < ((M - r₀) / D + 1) * D + D := by omega
        have h2 : M < ((M - r₀) / D + 2) * D := by
          have : ((M - r₀) / D + 2) * D = ((M - r₀) / D + 1) * D + D := by ring
          omega
        have h3 : (M : ℝ) < ((((M - r₀) / D : ℕ) : ℝ) + 2) * (D : ℝ) := by exact_mod_cast h2
        have h4 : (M : ℝ) / (D : ℝ) < (((M - r₀) / D : ℕ) : ℝ) + 2 := (div_lt_iff₀ hDR).mpr h3
        linarith
      · have h1 : ((M - r₀) / D) * D ≤ M := (Nat.div_mul_le_self (M - r₀) D).trans (Nat.sub_le M r₀)
        have h2 : (((M - r₀) / D : ℕ) : ℝ) ≤ (M : ℝ) / (D : ℝ) := by
          rw [le_div_iff₀ hDR]; exact_mod_cast h1
        linarith

lemma card_coprime_pair_approx (M d : ℕ) (A₁ A₂ : Finset ℕ) (h₁ : ∀ p ∈ A₁, p.Prime)
    (h₂ : ∀ q ∈ A₂, q.Prime) (hdisj : Disjoint A₁ A₂) :
    |(((Icc 1 M).filter (fun m => (∀ p ∈ A₁, p ∣ m) ∧ (∀ q ∈ A₂, q ∣ m + d))).card : ℝ) -
      (M : ℝ) * (∏ p ∈ A₁, (1 : ℝ) / (p : ℝ)) * (∏ q ∈ A₂, (1 : ℝ) / (q : ℝ))| ≤ 1 := by
  set a₁ := ∏ p ∈ A₁, p with ha₁_def
  set a₂ := ∏ q ∈ A₂, q with ha₂_def
  have ha₁ : 0 < a₁ := prod_pos fun p hp => (h₁ p hp).pos
  have ha₂ : 0 < a₂ := prod_pos fun q hq => (h₂ q hq).pos
  have hcop : Nat.Coprime a₁ a₂ := prod_primes_coprime A₁ A₂ h₁ h₂ hdisj
  set b₂ := (a₂ - d % a₂) % a₂ with hb₂_def
  set sol := Nat.chineseRemainder hcop 0 b₂ with hsol_def
  set r₀ := sol.val % (a₁ * a₂) with hr₀_def
  have hD : 0 < a₁ * a₂ := Nat.mul_pos ha₁ ha₂
  have hr₀_lt : r₀ < a₁ * a₂ := Nat.mod_lt _ hD
  have hb₂_add : a₂ ∣ b₂ + d := by
    have hmod_lt : d % a₂ < a₂ := Nat.mod_lt d ha₂
    have h1 : b₂ ≡ a₂ - d % a₂ [MOD a₂] := Nat.mod_modEq (a₂ - d % a₂) a₂
    have h2 : b₂ + d ≡ (a₂ - d % a₂) + d [MOD a₂] := h1.add_right d
    have h3 : (a₂ - d % a₂) + d = a₂ * (d / a₂ + 1) := by
      have hdm := Nat.div_add_mod d a₂
      have hle : d % a₂ ≤ d := Nat.mod_le d a₂
      rw [mul_add, mul_one]
      omega
    rw [← Nat.modEq_zero_iff_dvd]
    refine h2.trans ?_
    rw [h3, Nat.modEq_zero_iff_dvd]
    exact dvd_mul_right a₂ _
  have hr₀_mod1 : r₀ ≡ 0 [MOD a₁] :=
    ((Nat.mod_modEq sol.val (a₁ * a₂)).of_mul_right a₂).trans sol.property.1
  have hr₀_mod2 : r₀ ≡ b₂ [MOD a₂] :=
    ((Nat.mod_modEq sol.val (a₁ * a₂)).of_mul_left a₁).trans sol.property.2
  have hiff : ∀ m : ℕ, ((∀ p ∈ A₁, p ∣ m) ∧ (∀ q ∈ A₂, q ∣ m + d)) ↔ m % (a₁ * a₂) = r₀ := by
    intro m
    rw [← prod_primes_dvd_iff A₁ h₁ m, ← prod_primes_dvd_iff A₂ h₂ (m + d)]
    constructor
    · rintro ⟨h1m, h2m⟩
      have hm1 : m ≡ r₀ [MOD a₁] := (Nat.modEq_zero_iff_dvd.mpr h1m).trans hr₀_mod1.symm
      have hr₀d : r₀ + d ≡ 0 [MOD a₂] :=
        (hr₀_mod2.add_right d).trans (Nat.modEq_zero_iff_dvd.mpr hb₂_add)
      have hm2d : m + d ≡ r₀ + d [MOD a₂] :=
        (Nat.modEq_zero_iff_dvd.mpr h2m).trans hr₀d.symm
      have hm2 : m ≡ r₀ [MOD a₂] := Nat.ModEq.add_right_cancel' d hm2d
      have hmul : m ≡ r₀ [MOD a₁ * a₂] := (Nat.modEq_and_modEq_iff_modEq_mul hcop).mp ⟨hm1, hm2⟩
      change m % (a₁ * a₂) = r₀ % (a₁ * a₂) at hmul
      rwa [Nat.mod_eq_of_lt hr₀_lt] at hmul
    · intro hmod
      have hmul : m ≡ r₀ [MOD a₁ * a₂] := by
        change m % (a₁ * a₂) = r₀ % (a₁ * a₂)
        rw [hmod, Nat.mod_eq_of_lt hr₀_lt]
      have hm1 : m ≡ 0 [MOD a₁] := (hmul.of_mul_right a₂).trans hr₀_mod1
      have hm2 : m ≡ b₂ [MOD a₂] := (hmul.of_mul_left a₁).trans hr₀_mod2
      have hm2d : m + d ≡ 0 [MOD a₂] :=
        (hm2.add_right d).trans (Nat.modEq_zero_iff_dvd.mpr hb₂_add)
      exact ⟨Nat.modEq_zero_iff_dvd.mp hm1, Nat.modEq_zero_iff_dvd.mp hm2d⟩
  have hfilt : (Icc 1 M).filter (fun m => (∀ p ∈ A₁, p ∣ m) ∧ (∀ q ∈ A₂, q ∣ m + d)) =
      (Icc 1 M).filter (fun m => m % (a₁ * a₂) = r₀) :=
    Finset.filter_congr fun m _ => hiff m
  rw [hfilt]
  have hprod : (M : ℝ) * (∏ p ∈ A₁, (1 : ℝ) / (p : ℝ)) * (∏ q ∈ A₂, (1 : ℝ) / (q : ℝ)) =
      (M : ℝ) / ((a₁ * a₂ : ℕ) : ℝ) := by
    rw [prod_div_distrib, prod_div_distrib, prod_const_one, prod_const_one,
      Nat.cast_mul, Nat.cast_prod, Nat.cast_prod]
    ring
  rw [hprod]
  exact card_Icc_mod_eq_approx M (a₁ * a₂) r₀ hD hr₀_lt

lemma card_same_dvd_approx (M d : ℕ) (A : Finset ℕ) (hA : ∀ p ∈ A, p.Prime ∧ ¬ p ∣ d) :
    |(((Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m * (m + d))).card : ℝ) -
      (M : ℝ) * (∏ p ∈ A, (2 : ℝ) / (p : ℝ))| ≤ (2 : ℝ) ^ A.card := by
  have hbi : (Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m * (m + d)) =
      A.powerset.biUnion (fun B =>
        (Icc 1 M).filter (fun m => (∀ p ∈ B, p ∣ m) ∧ (∀ q ∈ A \ B, q ∣ m + d))) := by
    ext m
    simp only [mem_filter, mem_biUnion, mem_powerset, mem_sdiff]
    constructor
    · rintro ⟨hmI, hall⟩
      refine ⟨A.filter (· ∣ m), filter_subset _ A, hmI, ?_, ?_⟩
      · intro p hp; exact (mem_filter.mp hp).2
      · intro q hq
        have hqA : q ∈ A := hq.1
        have hqnm : ¬ q ∣ m := fun h => hq.2 (mem_filter.mpr ⟨hqA, h⟩)
        rcases (hA q hqA).1.dvd_mul.mp (hall q hqA) with h | h
        · exact absurd h hqnm
        · exact h
    · rintro ⟨B, hBA, hmI, hB, hAB⟩
      refine ⟨hmI, fun p hpA => ?_⟩
      by_cases hpB : p ∈ B
      · exact dvd_mul_of_dvd_left (hB p hpB) _
      · exact dvd_mul_of_dvd_right (hAB p ⟨hpA, hpB⟩) _
  have hdisj : Set.PairwiseDisjoint (A.powerset : Set (Finset ℕ)) (fun B =>
      (Icc 1 M).filter (fun m => (∀ p ∈ B, p ∣ m) ∧ (∀ q ∈ A \ B, q ∣ m + d))) := by
    intro B₁ hB₁ B₂ hB₂ hne
    change Disjoint _ _
    rw [Finset.disjoint_left]
    intro m hm₁ hm₂
    simp only [mem_filter] at hm₁ hm₂
    apply hne
    ext p
    constructor
    · intro hp₁
      have hpA : p ∈ A := mem_powerset.mp hB₁ hp₁
      by_contra hp₂
      have h1 : p ∣ m := hm₁.2.1 p hp₁
      have h2 : p ∣ m + d := hm₂.2.2 p (mem_sdiff.mpr ⟨hpA, hp₂⟩)
      exact (hA p hpA).2 ((Nat.dvd_add_right h1).mp h2)
    · intro hp₂
      have hpA : p ∈ A := mem_powerset.mp hB₂ hp₂
      by_contra hp₁
      have h1 : p ∣ m := hm₂.2.1 p hp₂
      have h2 : p ∣ m + d := hm₁.2.2 p (mem_sdiff.mpr ⟨hpA, hp₁⟩)
      exact (hA p hpA).2 ((Nat.dvd_add_right h1).mp h2)
  rw [hbi, card_biUnion hdisj, Nat.cast_sum]
  have hmain_eq : (M : ℝ) * (∏ p ∈ A, (2 : ℝ) / (p : ℝ)) =
      ∑ B ∈ A.powerset, (M : ℝ) * (∏ p ∈ B, (1 : ℝ) / (p : ℝ)) * (∏ q ∈ A \ B, (1 : ℝ) / (q : ℝ)) := by
    have hterm : ∀ B ∈ A.powerset,
        (M : ℝ) * (∏ p ∈ B, (1 : ℝ) / (p : ℝ)) * (∏ q ∈ A \ B, (1 : ℝ) / (q : ℝ)) =
        (M : ℝ) * (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) := by
      intro B hB
      rw [mul_assoc, mul_comm (∏ p ∈ B, (1 : ℝ) / (p : ℝ)), Finset.prod_sdiff (mem_powerset.mp hB)]
    rw [sum_congr rfl hterm, sum_const, card_powerset, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat]
    have h2prod : (∏ p ∈ A, (2 : ℝ) / (p : ℝ)) = (2 : ℝ) ^ A.card * (∏ p ∈ A, (1 : ℝ) / (p : ℝ)) := by
      rw [← prod_const, ← prod_mul_distrib]
      refine prod_congr rfl fun p _ => by ring
    rw [h2prod]; ring
  rw [hmain_eq, ← sum_sub_distrib]
  calc _ ≤ ∑ B ∈ A.powerset,
            |(((Icc 1 M).filter (fun m => (∀ p ∈ B, p ∣ m) ∧ (∀ q ∈ A \ B, q ∣ m + d))).card : ℝ) -
              (M : ℝ) * (∏ p ∈ B, (1 : ℝ) / (p : ℝ)) * (∏ q ∈ A \ B, (1 : ℝ) / (q : ℝ))| :=
          abs_sum_le_sum_abs _ _
    _ ≤ ∑ _B ∈ A.powerset, (1 : ℝ) := by
          refine sum_le_sum fun B hB => ?_
          have hBA : B ⊆ A := mem_powerset.mp hB
          exact card_coprime_pair_approx M d B (A \ B)
            (fun p hp => (hA p (hBA hp)).1)
            (fun q hq => (hA q (mem_sdiff.mp hq).1).1)
            disjoint_sdiff_self_right
    _ = (2 : ℝ) ^ A.card := by simp

lemma bonferroni_disjoint_pair (S₁ S₂ : Finset ℕ) (h₁ : ∀ p ∈ S₁, p.Prime)
    (h₂ : ∀ q ∈ S₂, q.Prime) (hdisj : Disjoint S₁ S₂) (M d d₀ : ℕ) :
    (((Icc 1 M).filter (fun m => (∀ p ∈ S₁, ¬ p ∣ m) ∧ (∀ q ∈ S₂, ¬ q ∣ m + d))).card : ℝ) ≤
      (M : ℝ) *
        ((∏ p ∈ S₁, (1 - (1 : ℝ) / (p : ℝ))) +
          ∑ k ∈ Icc (2 * d₀ + 1) S₁.card, (∑ p ∈ S₁, (1 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ)) *
        ((∏ q ∈ S₂, (1 - (1 : ℝ) / (q : ℝ))) +
          ∑ k ∈ Icc (2 * d₀ + 1) S₂.card, (∑ q ∈ S₂, (1 : ℝ) / (q : ℝ)) ^ k / (Nat.factorial k : ℝ)) +
      (∑ k ∈ range (2 * d₀ + 1), (S₁.card : ℝ) ^ k) * (∑ k ∈ range (2 * d₀ + 1), (S₂.card : ℝ) ^ k) := by
  let B₁ : ℕ → ℝ := fun m =>
    ∑ k ∈ range (2 * d₀ + 1), ((-1 : ℝ) ^ k * (Nat.choose (S₁.filter (· ∣ m)).card k : ℝ))
  let B₂ : ℕ → ℝ := fun m =>
    ∑ k ∈ range (2 * d₀ + 1), ((-1 : ℝ) ^ k * (Nat.choose (S₂.filter (· ∣ m + d)).card k : ℝ))
  have hcount_le : (((Icc 1 M).filter (fun m => (∀ p ∈ S₁, ¬ p ∣ m) ∧ (∀ q ∈ S₂, ¬ q ∣ m + d))).card : ℝ) ≤
      ∑ m ∈ Icc 1 M, B₁ m * B₂ m := by
    have hcount_eq : (((Icc 1 M).filter (fun m => (∀ p ∈ S₁, ¬ p ∣ m) ∧ (∀ q ∈ S₂, ¬ q ∣ m + d))).card : ℝ) =
        ∑ m ∈ Icc 1 M, (if (S₁.filter (· ∣ m)).card = 0 then (1 : ℝ) else 0) *
                       (if (S₂.filter (· ∣ m + d)).card = 0 then (1 : ℝ) else 0) := by
      have h1 : ∑ m ∈ Icc 1 M, (if (S₁.filter (· ∣ m)).card = 0 then (1 : ℝ) else 0) *
                                (if (S₂.filter (· ∣ m + d)).card = 0 then (1 : ℝ) else 0) =
          ∑ m ∈ Icc 1 M, if (∀ p ∈ S₁, ¬ p ∣ m) ∧ (∀ q ∈ S₂, ¬ q ∣ m + d) then (1 : ℝ) else 0 := by
        refine sum_congr rfl fun m _ => ?_
        have e1 : (S₁.filter (· ∣ m)).card = 0 ↔ ∀ p ∈ S₁, ¬ p ∣ m := by
          simp [card_eq_zero, filter_eq_empty_iff]
        have e2 : (S₂.filter (· ∣ m + d)).card = 0 ↔ ∀ q ∈ S₂, ¬ q ∣ m + d := by
          simp [card_eq_zero, filter_eq_empty_iff]
        rw [if_congr e1 rfl rfl, if_congr e2 rfl rfl]
        split_ifs <;> (try norm_num) <;> tauto
      rw [h1, ← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    rw [hcount_eq]
    refine sum_le_sum fun m _ => ?_
    have hb1 := (bonferroni_indicator (S₁.filter (· ∣ m)).card d₀).2
    have hb2 := (bonferroni_indicator (S₂.filter (· ∣ m + d)).card d₀).2
    have hnn1 : (0 : ℝ) ≤ if (S₁.filter (· ∣ m)).card = 0 then 1 else 0 := by split_ifs <;> norm_num
    have hnn2 : (0 : ℝ) ≤ if (S₂.filter (· ∣ m + d)).card = 0 then 1 else 0 := by split_ifs <;> norm_num
    exact mul_le_mul hb1 hb2 hnn2 (hnn1.trans hb1)
  have hch : ∀ (S : Finset ℕ) (n k : ℕ), (Nat.choose (S.filter (· ∣ n)).card k : ℝ) =
      ∑ A ∈ S.powersetCard k, if ∀ p ∈ A, p ∣ n then (1 : ℝ) else 0 := by
    intro S n k
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1
    rw [← card_powersetCard]
    congr 1
    ext A
    simp only [mem_powersetCard, mem_filter, subset_iff]
    constructor
    · rintro ⟨hA, hcard⟩
      exact ⟨⟨fun p hp => (hA hp).1, hcard⟩, fun p hp => (hA hp).2⟩
    · rintro ⟨⟨hA, hcard⟩, hall⟩
      exact ⟨fun p hp => ⟨hA hp, hall p hp⟩, hcard⟩
  have hexpand : ∑ m ∈ Icc 1 M, B₁ m * B₂ m =
      ∑ k₁ ∈ range (2 * d₀ + 1), ∑ k₂ ∈ range (2 * d₀ + 1),
        (-1 : ℝ) ^ k₁ * (-1 : ℝ) ^ k₂ *
        ∑ A₁ ∈ S₁.powersetCard k₁, ∑ A₂ ∈ S₂.powersetCard k₂,
          (((Icc 1 M).filter (fun m => (∀ p ∈ A₁, p ∣ m) ∧ (∀ q ∈ A₂, q ∣ m + d))).card : ℝ) := by
    have h1 : ∀ m ∈ Icc 1 M, B₁ m * B₂ m =
        ∑ k₁ ∈ range (2 * d₀ + 1), ∑ k₂ ∈ range (2 * d₀ + 1),
          (-1 : ℝ) ^ k₁ * (-1 : ℝ) ^ k₂ *
          ∑ A₁ ∈ S₁.powersetCard k₁, ∑ A₂ ∈ S₂.powersetCard k₂,
            if (∀ p ∈ A₁, p ∣ m) ∧ (∀ q ∈ A₂, q ∣ m + d) then (1 : ℝ) else 0 := by
      intro m _
      simp only [B₁, B₂, hch]
      rw [sum_mul]
      refine sum_congr rfl fun k₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun k₂ _ => ?_
      rw [mul_mul_mul_comm]
      congr 1
      rw [sum_mul]
      refine sum_congr rfl fun A₁ _ => ?_
      rw [mul_sum]
      refine sum_congr rfl fun A₂ _ => ?_
      split_ifs <;> (try norm_num) <;> tauto
    rw [sum_congr rfl h1, sum_comm]
    refine sum_congr rfl fun k₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun k₂ _ => ?_
    rw [← mul_sum]
    congr 1
    rw [sum_comm]
    refine sum_congr rfl fun A₁ _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun A₂ _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  set T₁ : ℝ := ∑ k ∈ range (2 * d₀ + 1), (-1 : ℝ) ^ k * ∑ A ∈ S₁.powersetCard k, (∏ p ∈ A, (1 : ℝ) / (p : ℝ))
  set T₂ : ℝ := ∑ k ∈ range (2 * d₀ + 1), (-1 : ℝ) ^ k * ∑ A ∈ S₂.powersetCard k, (∏ q ∈ A, (1 : ℝ) / (q : ℝ))
  have hmain_factor : (M : ℝ) * T₁ * T₂ =
      ∑ k₁ ∈ range (2 * d₀ + 1), ∑ k₂ ∈ range (2 * d₀ + 1),
        (-1 : ℝ) ^ k₁ * (-1 : ℝ) ^ k₂ *
        ∑ A₁ ∈ S₁.powersetCard k₁, ∑ A₂ ∈ S₂.powersetCard k₂,
          (M : ℝ) * (∏ p ∈ A₁, (1 : ℝ) / (p : ℝ)) * (∏ q ∈ A₂, (1 : ℝ) / (q : ℝ)) := by
    dsimp only [T₁, T₂]
    rw [mul_assoc, sum_mul, mul_sum]
    refine sum_congr rfl fun k₁ _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun k₂ _ => ?_
    rw [mul_mul_mul_comm, mul_left_comm (M : ℝ)]
    congr 1
    rw [sum_mul, mul_sum]
    refine sum_congr rfl fun A₁ _ => ?_
    rw [mul_sum, mul_sum]
    refine sum_congr rfl fun A₂ _ => by ring
  have herr : |(∑ m ∈ Icc 1 M, B₁ m * B₂ m) - (M : ℝ) * T₁ * T₂| ≤
      (∑ k ∈ range (2 * d₀ + 1), (S₁.card : ℝ) ^ k) * (∑ k ∈ range (2 * d₀ + 1), (S₂.card : ℝ) ^ k) := by
    rw [hexpand, hmain_factor, ← sum_sub_distrib]
    calc _ ≤ ∑ k₁ ∈ range (2 * d₀ + 1),
              |∑ k₂ ∈ range (2 * d₀ + 1),
                ((-1 : ℝ) ^ k₁ * (-1 : ℝ) ^ k₂ *
                  ∑ A₁ ∈ S₁.powersetCard k₁, ∑ A₂ ∈ S₂.powersetCard k₂,
                    (((Icc 1 M).filter (fun m => (∀ p ∈ A₁, p ∣ m) ∧ (∀ q ∈ A₂, q ∣ m + d))).card : ℝ)) -
               ∑ k₂ ∈ range (2 * d₀ + 1),
                ((-1 : ℝ) ^ k₁ * (-1 : ℝ) ^ k₂ *
                  ∑ A₁ ∈ S₁.powersetCard k₁, ∑ A₂ ∈ S₂.powersetCard k₂,
                    (M : ℝ) * (∏ p ∈ A₁, (1 : ℝ) / (p : ℝ)) * (∏ q ∈ A₂, (1 : ℝ) / (q : ℝ)))| :=
            abs_sum_le_sum_abs _ _
      _ ≤ ∑ k₁ ∈ range (2 * d₀ + 1), ∑ k₂ ∈ range (2 * d₀ + 1), (S₁.card : ℝ) ^ k₁ * (S₂.card : ℝ) ^ k₂ := by
            refine sum_le_sum fun k₁ _ => ?_
            rw [← sum_sub_distrib]
            calc _ ≤ ∑ k₂ ∈ range (2 * d₀ + 1),
                      |(-1 : ℝ) ^ k₁ * (-1 : ℝ) ^ k₂ *
                        ∑ A₁ ∈ S₁.powersetCard k₁, ∑ A₂ ∈ S₂.powersetCard k₂,
                          ((((Icc 1 M).filter (fun m => (∀ p ∈ A₁, p ∣ m) ∧ (∀ q ∈ A₂, q ∣ m + d))).card : ℝ) -
                            (M : ℝ) * (∏ p ∈ A₁, (1 : ℝ) / (p : ℝ)) * (∏ q ∈ A₂, (1 : ℝ) / (q : ℝ)))| := by
                    refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k₂ _ => ?_)
                    refine le_of_eq (congrArg abs ?_)
                    simp only [sum_sub_distrib, mul_sub]
              _ ≤ ∑ k₂ ∈ range (2 * d₀ + 1), (S₁.card : ℝ) ^ k₁ * (S₂.card : ℝ) ^ k₂ := by
                    refine sum_le_sum fun k₂ _ => ?_
                    rw [abs_mul, abs_mul, abs_pow, abs_pow, abs_neg, abs_one, one_pow, one_pow,
                      one_mul, one_mul]
                    calc _ ≤ ∑ A₁ ∈ S₁.powersetCard k₁,
                              |∑ A₂ ∈ S₂.powersetCard k₂,
                                ((((Icc 1 M).filter (fun m => (∀ p ∈ A₁, p ∣ m) ∧ (∀ q ∈ A₂, q ∣ m + d))).card : ℝ) -
                                  (M : ℝ) * (∏ p ∈ A₁, (1 : ℝ) / (p : ℝ)) * (∏ q ∈ A₂, (1 : ℝ) / (q : ℝ)))| :=
                            abs_sum_le_sum_abs _ _
                      _ ≤ ∑ _A₁ ∈ S₁.powersetCard k₁, ∑ _A₂ ∈ S₂.powersetCard k₂, (1 : ℝ) := by
                            refine sum_le_sum fun A₁ hA₁ => (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun A₂ hA₂ => ?_)
                            have hsub1 : A₁ ⊆ S₁ := (mem_powersetCard.mp hA₁).1
                            have hsub2 : A₂ ⊆ S₂ := (mem_powersetCard.mp hA₂).1
                            exact card_coprime_pair_approx M d A₁ A₂
                              (fun p hp => h₁ p (hsub1 hp))
                              (fun q hq => h₂ q (hsub2 hq))
                              (hdisj.mono hsub1 hsub2)
                      _ = ((S₁.powersetCard k₁).card : ℝ) * ((S₂.powersetCard k₂).card : ℝ) := by
                            simp [sum_const, nsmul_eq_mul]
                      _ ≤ (S₁.card : ℝ) ^ k₁ * (S₂.card : ℝ) ^ k₂ := by
                            have hc1 : ((S₁.powersetCard k₁).card : ℝ) ≤ (S₁.card : ℝ) ^ k₁ := by
                              rw [card_powersetCard]
                              exact (Nat.choose_le_pow_div k₁ S₁.card).trans
                                (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k₁))
                            have hc2 : ((S₂.powersetCard k₂).card : ℝ) ≤ (S₂.card : ℝ) ^ k₂ := by
                              rw [card_powersetCard]
                              exact (Nat.choose_le_pow_div k₂ S₂.card).trans
                                (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k₂))
                            exact mul_le_mul hc1 hc2 (by positivity) (by positivity)
      _ = (∑ k ∈ range (2 * d₀ + 1), (S₁.card : ℝ) ^ k) * (∑ k ∈ range (2 * d₀ + 1), (S₂.card : ℝ) ^ k) := by
            rw [sum_mul]; refine sum_congr rfl fun k₁ _ => by rw [mul_sum]
  have hp1_nn : 0 ≤ ∏ p ∈ S₁, (1 - (1 : ℝ) / (p : ℝ)) := by
    refine prod_nonneg fun p hp => ?_
    have : (1 : ℝ) / (p : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (h₁ p hp).pos)]
      exact_mod_cast (h₁ p hp).one_lt.le
    linarith
  have hp2_nn : 0 ≤ ∏ q ∈ S₂, (1 - (1 : ℝ) / (q : ℝ)) := by
    refine prod_nonneg fun q hq => ?_
    have : (1 : ℝ) / (q : ℝ) ≤ 1 := by
      rw [div_le_one (by exact_mod_cast (h₂ q hq).pos)]
      exact_mod_cast (h₂ q hq).one_lt.le
    linarith
  have ht1 := trunc_prod_tail_err S₁ (fun p => (1 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) (2 * d₀ + 1)
  have ht2 := trunc_prod_tail_err S₂ (fun q => (1 : ℝ) / (q : ℝ)) (fun _ _ => by positivity) (2 * d₀ + 1)
  have hT1_abs : |T₁| ≤ (∏ p ∈ S₁, (1 - (1 : ℝ) / (p : ℝ))) +
      ∑ k ∈ Icc (2 * d₀ + 1) S₁.card, (∑ p ∈ S₁, (1 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
    have htri := abs_sub_abs_le_abs_sub T₁ (∏ p ∈ S₁, (1 - (1 : ℝ) / (p : ℝ)))
    rw [abs_of_nonneg hp1_nn] at htri
    linarith
  have hT2_abs : |T₂| ≤ (∏ q ∈ S₂, (1 - (1 : ℝ) / (q : ℝ))) +
      ∑ k ∈ Icc (2 * d₀ + 1) S₂.card, (∑ q ∈ S₂, (1 : ℝ) / (q : ℝ)) ^ k / (Nat.factorial k : ℝ) := by
    have htri := abs_sub_abs_le_abs_sub T₂ (∏ q ∈ S₂, (1 - (1 : ℝ) / (q : ℝ)))
    rw [abs_of_nonneg hp2_nn] at htri
    linarith
  have hT12 : T₁ * T₂ ≤
      ((∏ p ∈ S₁, (1 - (1 : ℝ) / (p : ℝ))) +
        ∑ k ∈ Icc (2 * d₀ + 1) S₁.card, (∑ p ∈ S₁, (1 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ)) *
      ((∏ q ∈ S₂, (1 - (1 : ℝ) / (q : ℝ))) +
        ∑ k ∈ Icc (2 * d₀ + 1) S₂.card, (∑ q ∈ S₂, (1 : ℝ) / (q : ℝ)) ^ k / (Nat.factorial k : ℝ)) := by
    calc T₁ * T₂ ≤ |T₁ * T₂| := le_abs_self _
      _ = |T₁| * |T₂| := abs_mul T₁ T₂
      _ ≤ _ := mul_le_mul hT1_abs hT2_abs (abs_nonneg _) (by
          have : (0 : ℝ) ≤ ∑ k ∈ Icc (2 * d₀ + 1) S₁.card,
              (∑ p ∈ S₁, (1 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ) :=
            sum_nonneg fun _ _ => by
              have : 0 ≤ ∑ p ∈ S₁, (1 : ℝ) / (p : ℝ) := sum_nonneg fun _ _ => by positivity
              positivity
          linarith)
  have herr_ub := (abs_le.mp herr).2
  have hM_mul := mul_le_mul_of_nonneg_left hT12 (Nat.cast_nonneg M)
  linarith [hcount_le, herr_ub, hM_mul]

lemma bonferroni_same_set (S' : Finset ℕ) (M d d₀ : ℕ)
    (hS' : ∀ p ∈ S', p.Prime ∧ ¬ p ∣ d) :
    (((Icc 1 M).filter (fun m => (∀ p ∈ S', ¬ p ∣ m) ∧ (∀ p ∈ S', ¬ p ∣ m + d))).card : ℝ) ≤
      (M : ℝ) *
        ((∏ p ∈ S', (1 - (2 : ℝ) / (p : ℝ))) +
          ∑ k ∈ Icc (2 * d₀ + 1) S'.card, (∑ p ∈ S', (2 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ)) +
      ∑ k ∈ range (2 * d₀ + 1), (2 * (S'.card : ℝ)) ^ k := by
  have hcount_eq : (((Icc 1 M).filter (fun m => (∀ p ∈ S', ¬ p ∣ m) ∧ (∀ p ∈ S', ¬ p ∣ m + d))).card : ℝ) =
      ∑ m ∈ Icc 1 M, if (S'.filter (fun p => p ∣ m * (m + d))).card = 0 then (1 : ℝ) else 0 := by
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
    congr 1; congr 1
    ext m
    simp only [mem_filter, card_eq_zero, filter_eq_empty_iff]
    constructor
    · rintro ⟨hmI, h1, h2⟩
      refine ⟨hmI, fun p hp hmul => ?_⟩
      rcases (hS' p hp).1.dvd_mul.mp hmul with h | h
      · exact h1 p hp h
      · exact h2 p hp h
    · rintro ⟨hmI, hall⟩
      exact ⟨hmI, fun p hp h => hall hp (dvd_mul_of_dvd_left h _),
        fun p hp h => hall hp (dvd_mul_of_dvd_right h _)⟩
  have hbonf_ub : (((Icc 1 M).filter (fun m => (∀ p ∈ S', ¬ p ∣ m) ∧ (∀ p ∈ S', ¬ p ∣ m + d))).card : ℝ) ≤
      ∑ m ∈ Icc 1 M, ∑ k ∈ range (2 * d₀ + 1),
        ((-1 : ℝ) ^ k * (Nat.choose (S'.filter (fun p => p ∣ m * (m + d))).card k : ℝ)) := by
    rw [hcount_eq]
    exact sum_le_sum fun m _ => (bonferroni_indicator (S'.filter (fun p => p ∣ m * (m + d))).card d₀).2
  have hexpand : ∑ m ∈ Icc 1 M, ∑ k ∈ range (2 * d₀ + 1),
      ((-1 : ℝ) ^ k * (Nat.choose (S'.filter (fun p => p ∣ m * (m + d))).card k : ℝ)) =
      ∑ k ∈ range (2 * d₀ + 1), (-1 : ℝ) ^ k * ∑ A ∈ S'.powersetCard k,
        (((Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m * (m + d))).card : ℝ) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum]
    congr 1
    have hch : ∀ m ∈ Icc 1 M, (Nat.choose (S'.filter (fun p => p ∣ m * (m + d))).card k : ℝ) =
        ∑ A ∈ S'.powersetCard k, if ∀ p ∈ A, p ∣ m * (m + d) then (1 : ℝ) else 0 := by
      intro m _
      rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
      congr 1
      rw [← card_powersetCard]
      congr 1
      ext A
      simp only [mem_powersetCard, mem_filter, subset_iff]
      constructor
      · rintro ⟨hA, hcard⟩
        exact ⟨⟨fun p hp => (hA hp).1, hcard⟩, fun p hp => (hA hp).2⟩
      · rintro ⟨⟨hA, hcard⟩, hall⟩
        exact ⟨fun p hp => ⟨hA hp, hall p hp⟩, hcard⟩
    rw [sum_congr rfl hch, sum_comm]
    refine sum_congr rfl fun A _ => ?_
    rw [← sum_filter, sum_const, nsmul_eq_mul, mul_one]
  set T : ℝ := ∑ k ∈ range (2 * d₀ + 1), (-1 : ℝ) ^ k * ∑ A ∈ S'.powersetCard k, (∏ p ∈ A, (2 : ℝ) / (p : ℝ))
  have herr : |(∑ k ∈ range (2 * d₀ + 1), (-1 : ℝ) ^ k * ∑ A ∈ S'.powersetCard k,
        (((Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m * (m + d))).card : ℝ)) - (M : ℝ) * T| ≤
      ∑ k ∈ range (2 * d₀ + 1), (2 * (S'.card : ℝ)) ^ k := by
    simp only [T, mul_sum, ← sum_sub_distrib]
    calc _ ≤ ∑ k ∈ range (2 * d₀ + 1),
              |(-1 : ℝ) ^ k * ∑ A ∈ S'.powersetCard k,
                  ((((Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m * (m + d))).card : ℝ) -
                    (M : ℝ) * (∏ p ∈ A, (2 : ℝ) / (p : ℝ)))| := by
            refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun k _ => ?_)
            refine le_of_eq (congrArg abs ?_)
            rw [mul_sum]
            refine sum_congr rfl fun A _ => by ring
      _ ≤ ∑ k ∈ range (2 * d₀ + 1), (2 * (S'.card : ℝ)) ^ k := by
            refine sum_le_sum fun k _ => ?_
            rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
            calc _ ≤ ∑ A ∈ S'.powersetCard k,
                      |(((Icc 1 M).filter (fun m => ∀ p ∈ A, p ∣ m * (m + d))).card : ℝ) -
                        (M : ℝ) * (∏ p ∈ A, (2 : ℝ) / (p : ℝ))| := abs_sum_le_sum_abs _ _
              _ ≤ ∑ _A ∈ S'.powersetCard k, (2 : ℝ) ^ k := by
                    refine sum_le_sum fun A hA => ?_
                    have hsub := (mem_powersetCard.mp hA).1
                    have hcard := (mem_powersetCard.mp hA).2
                    simpa [hcard] using card_same_dvd_approx M d A (fun p hp => hS' p (hsub hp))
              _ = ((S'.powersetCard k).card : ℝ) * (2 : ℝ) ^ k := by simp [sum_const, nsmul_eq_mul]
              _ ≤ (S'.card : ℝ) ^ k * (2 : ℝ) ^ k := by
                    gcongr
                    rw [card_powersetCard]
                    exact (Nat.choose_le_pow_div k S'.card).trans
                      (div_le_self (by positivity) (by exact_mod_cast Nat.factorial_pos k))
              _ = (2 * (S'.card : ℝ)) ^ k := by rw [mul_pow]; ring
  have htail := trunc_prod_tail_err S' (fun p => (2 : ℝ) / (p : ℝ)) (fun _ _ => by positivity) (2 * d₀ + 1)
  have hTub := (abs_le.mp htail).2
  have herr_ub := (abs_le.mp herr).2
  have hM_mul := mul_le_mul_of_nonneg_left (show T ≤ (∏ p ∈ S', (1 - (2 : ℝ) / (p : ℝ))) +
      ∑ k ∈ Icc (2 * d₀ + 1) S'.card, (∑ p ∈ S', (2 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ) by linarith)
    (Nat.cast_nonneg M)
  linarith [hbonf_ub, hexpand, herr_ub, hM_mul]

end SieveDev

/- ## Section 3: Local Mirror of Private Definitions from R1 -/

open OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1

noncomputable section

private def lower (h : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then Real.log h ^ (480 : ℕ)
  else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
    Real.log (Real.log h ^ (480 : ℕ)))

private def upper (h : ℝ) (j : ℕ) : ℝ :=
  if j = 1 then h
  else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)

private def typical (X h : ℝ) (n : ℕ) : Prop :=
  X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
    ∀ j : ℕ, 1 ≤ j → upper h j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ lower h j ≤ p ∧ (p : ℝ) ≤ upper h j

private def weight (X h : ℝ) (n : ℕ) : ℝ :=
  if typical X h n then 1 else 0

private def window (x h : ℝ) : Finset ℕ := Finset.Icc ⌈x⌉₊ ⌊x + h⌋₊

private def countAvg (h : ℝ) (w : ℕ → ℝ) (x : ℝ) : ℝ :=
  (∑ n ∈ window x h, w n) / h

private def density (X h : ℝ) : ℝ :=
  (∑ n ∈ window X X, weight X h n) / X

private def logRatio (h : ℝ) : ℝ := Real.log (Real.log h) / Real.log h

private def scaleErr (X : ℝ) : ℝ := 1 / Real.log X ^ (1 / 50 : ℝ)

private theorem integrable_window
    (X h : ℝ) (hX : 0 ≤ X) (F : ℕ × ℕ → ℝ) :
    IntervalIntegrable (fun x : ℝ => F (⌈x⌉₊, ⌊x + h⌋₊)) volume X (2 * X) := by
  have hXX : X ≤ 2 * X := by linarith
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hXX]
  let K : ℕ := ⌈2 * X⌉₊ + ⌊2 * X + h⌋₊ + 1
  let s : Finset (ℕ × ℕ) := (range K) ×ˢ (range K)
  refine Measure.integrableOn_of_bounded measure_Ioc_lt_top.ne ?_ (M := ∑ a ∈ s, ‖F a‖) ?_
  · exact (Measurable.of_discrete.comp
      (Nat.measurable_ceil.prodMk (Nat.measurable_floor.comp (measurable_id.add_const h)))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem (μ := volume) (s := Set.Ioc X (2 * X)) measurableSet_Ioc] with x hx
    have hc : ⌈x⌉₊ ≤ ⌈2 * X⌉₊ := Nat.ceil_mono hx.2
    have hf : ⌊x + h⌋₊ ≤ ⌊2 * X + h⌋₊ := Nat.floor_mono (add_le_add_left hx.2 h)
    apply Finset.single_le_sum (fun a _ => norm_nonneg (F a))
    simp only [s, mem_product, mem_range]
    dsimp [K]
    omega

private lemma inv_log_le_scaleErr (X : ℝ) (hlog : 1 ≤ Real.log X) :
    1 / Real.log X ≤ scaleErr X := by
  unfold scaleErr
  have hpos : 0 < Real.log X ^ (1 / 50 : ℝ) := Real.rpow_pos_of_pos (by linarith) _
  refine one_div_le_one_div_of_le hpos ?_
  calc Real.log X ^ (1 / 50 : ℝ) ≤ Real.log X ^ (1 : ℝ) :=
        Real.rpow_le_rpow_of_exponent_le hlog (by norm_num)
    _ = Real.log X := Real.rpow_one _

private lemma hexp2_lt_ten : Real.exp 2 < 10 := by
  have he := Real.exp_one_lt_d9
  have he0 := Real.exp_pos 1
  rw [show (2 : ℝ) = 1 + 1 by norm_num, Real.exp_add]
  nlinarith only [he, he0, mul_nonneg he0.le (sub_nonneg.mpr he.le)]

private lemma upper_lt_lower_succ (h : ℝ) (hh : 10 ≤ h) (j : ℕ) (hj : 1 ≤ j) :
    upper h j < lower h (j + 1) := by
  have hp : 0 < h := by linarith
  have hlog2 : 2 < Real.log h := (Real.lt_log_iff_exp_lt hp).2 (hexp2_lt_ten.trans_le hh)
  have hlogP : 1 < Real.log (Real.log h ^ (480 : ℕ)) := by
    rw [Real.log_pow]
    have hlog2_ge : (1 : ℝ) / 2 ≤ Real.log 2 := by
      have h1 := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < (1 : ℝ) / 2)
      rw [Real.log_div (by norm_num) (by norm_num), Real.log_one, zero_sub] at h1
      linarith
    have hll : Real.log 2 ≤ Real.log (Real.log h) := Real.log_le_log (by norm_num) hlog2.le
    push_cast; linarith
  have hne : j + 1 ≠ 1 := by omega
  simp only [lower, hne, if_false, Nat.add_sub_cancel]
  by_cases hj1 : j = 1
  · subst hj1
    simp only [upper, if_true, Nat.cast_add, Nat.cast_one, pow_one]
    conv_lhs => rw [show h = Real.exp (Real.log h) from (Real.exp_log hp).symm]
    apply Real.exp_lt_exp.2
    have hpow : (2 : ℝ) ≤ (1 + 1 : ℝ) ^ (4 * (1 + 1)) := by norm_num
    have h1 : Real.log h < (1 + 1 : ℝ) ^ (4 * (1 + 1)) * Real.log h := by nlinarith only [hlog2, hpow]
    nlinarith only [h1, hlogP, hlog2]
  · simp only [upper, hj1, if_false]
    apply Real.exp_lt_exp.2
    have hj_pos : (0 : ℝ) < (j : ℝ) := by positivity
    have hpow_lt : (j : ℝ) ^ (4 * j + 2) < ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) := by
      have h1 : (j : ℝ) ^ (4 * j + 2) ≤ ((j + 1 : ℕ) : ℝ) ^ (4 * j + 2) :=
        pow_le_pow_left₀ hj_pos.le (by exact_mod_cast Nat.le_succ j) _
      have h2 : ((j + 1 : ℕ) : ℝ) ^ (4 * j + 2) < ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) :=
        pow_lt_pow_right₀ (by exact_mod_cast (by omega : 1 < j + 1)) (by omega)
      exact h1.trans_lt h2
    have hlogj_pos : 0 < Real.log h ^ j := by positivity
    have h1 : (j : ℝ) ^ (4 * j + 2) * Real.log h ^ j <
        ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1)) * Real.log h ^ j :=
      mul_lt_mul_of_pos_right hpow_lt hlogj_pos
    nlinarith [mul_pos (by positivity : (0 : ℝ) < ((j + 1 : ℕ) : ℝ) ^ (4 * (j + 1))) hlogj_pos]

private lemma lower_le_upper (h : ℝ) (hh : 10 ≤ h) (hPsq : (Real.log h ^ (480 : ℕ)) ^ 2 < h)
    (j : ℕ) (hj : 1 ≤ j) :
    10 < lower h j ∧ lower h j ^ 2 < upper h j := by
  have hp : 0 < h := by linarith
  have hlog2 : 2 < Real.log h := (Real.lt_log_iff_exp_lt hp).2 (hexp2_lt_ten.trans_le hh)
  have hP10 : 10 < Real.log h ^ (480 : ℕ) := by
    have hpow : (2 : ℝ) ^ 480 ≤ Real.log h ^ (480 : ℕ) := pow_le_pow_left₀ (by norm_num) hlog2.le _
    have h4 : (2 : ℝ) ^ (4 : ℕ) ≤ 2 ^ (480 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (by norm_num : (10 : ℝ) < 2 ^ (4 : ℕ)).trans_le (h4.trans hpow)
  have hPh : Real.log h ^ (480 : ℕ) < h := by nlinarith
  by_cases hj1 : j = 1
  · subst hj1
    simp only [lower, upper, if_true]
    exact ⟨hP10, hPsq⟩
  · simp only [lower, upper, hj1, if_false]
    obtain ⟨f1, f2, _, _⟩ := SieveDev.jfacts (Real.log h ^ (480 : ℕ)) h hP10 hPh j (by omega)
    exact ⟨f1, f2⟩

private lemma upper_lt_lower_of_lt (h : ℝ) (hh : 10 ≤ h) (hPsq : (Real.log h ^ (480 : ℕ)) ^ 2 < h)
    {j k : ℕ} (hj : 1 ≤ j) (hjk : j < k) :
    upper h j < lower h k := by
  have hmono : ∀ m : ℕ, 1 ≤ m → lower h m < lower h (m + 1) := by
    intro m hm
    obtain ⟨h10, hsq⟩ := lower_le_upper h hh hPsq m hm
    have hlu : lower h m < upper h m := by nlinarith
    exact hlu.trans (upper_lt_lower_succ h hh m hm)
  have hstep : ∀ n : ℕ, lower h (j + 1) ≤ lower h (j + 1 + n) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [← add_assoc]
      exact ih.trans (hmono (j + 1 + n) (by omega)).le
  have hk_eq : k = j + 1 + (k - (j + 1)) := by omega
  rw [hk_eq]
  exact (upper_lt_lower_succ h hh j hj).trans_le (hstep (k - (j + 1)))

private lemma lower_one_le_lower (h : ℝ) (hh : 10 ≤ h) (hPsq : (Real.log h ^ (480 : ℕ)) ^ 2 < h)
    (j : ℕ) (hj : 1 ≤ j) :
    lower h 1 ≤ lower h j := by
  rcases eq_or_lt_of_le hj with rfl | hgt
  · exact le_rfl
  · obtain ⟨h10, hsq⟩ := lower_le_upper h hh hPsq 1 le_rfl
    have h1 : lower h 1 < upper h 1 := by nlinarith
    exact (h1.trans (upper_lt_lower_of_lt h hh hPsq le_rfl hgt)).le

private lemma sum_inv_divisors_le_one (h : ℝ) (hh : 10 ≤ h) (hPsq : (Real.log h ^ (480 : ℕ)) ^ 2 < h)
    (j d : ℕ) (hj : 1 ≤ j) (hd1 : 1 ≤ d) (hdh : (d : ℝ) ≤ h) :
    let Pset := (Icc 1 ⌊upper h j⌋₊).filter (fun p : ℕ => p.Prime ∧ lower h j ≤ (p : ℝ))
    ∑ p ∈ Pset.filter (· ∣ d), (1 : ℝ) / (p : ℝ) ≤ 1 := by
  intro Pset
  set R := Pset.filter (· ∣ d) with hR_def
  have hp : 0 < h := by linarith
  have hlog2 : 2 < Real.log h := (Real.lt_log_iff_exp_lt hp).2 (hexp2_lt_ten.trans_le hh)
  set P₁ := Real.log h ^ (480 : ℕ) with hP₁_def
  have hP10 : 10 < P₁ := by
    have hpow : (2 : ℝ) ^ 480 ≤ P₁ := pow_le_pow_left₀ (by norm_num) hlog2.le _
    have h4 : (2 : ℝ) ^ (4 : ℕ) ≤ 2 ^ (480 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (by norm_num : (10 : ℝ) < 2 ^ (4 : ℕ)).trans_le (h4.trans hpow)
  have hlow1 : P₁ ≤ lower h j := by
    simpa [lower, hP₁_def] using lower_one_le_lower h hh hPsq j hj
  have hR_prime : ∀ p ∈ R, p.Prime := fun p hp => (mem_filter.mp (mem_filter.mp hp).1).2.1
  have hR_dvd : (∏ p ∈ R, p) ∣ d :=
    (SieveDev.prod_primes_dvd_iff R hR_prime d).mpr fun p hp => (mem_filter.mp hp).2
  have hprod_le_d : ∏ p ∈ R, p ≤ d := Nat.le_of_dvd (by omega) hR_dvd
  have hprod_le_h : (∏ p ∈ R, (p : ℝ)) ≤ h := by
    calc (∏ p ∈ R, (p : ℝ)) = ((∏ p ∈ R, p : ℕ) : ℝ) := by rw [Nat.cast_prod]
      _ ≤ (d : ℝ) := by exact_mod_cast hprod_le_d
      _ ≤ h := hdh
  have hpow_le : P₁ ^ R.card ≤ h := by
    calc P₁ ^ R.card = ∏ _p ∈ R, P₁ := by rw [prod_const]
      _ ≤ ∏ p ∈ R, (p : ℝ) := prod_le_prod (fun _ _ => by linarith) fun p hp =>
          hlow1.trans (mem_filter.mp (mem_filter.mp hp).1).2.2
      _ ≤ h := hprod_le_h
  have hlogP1 : 1 ≤ Real.log P₁ := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith)
  have hcard_le : (R.card : ℝ) ≤ Real.log h := by
    have h1 := Real.log_le_log (by positivity : 0 < P₁ ^ R.card) hpow_le
    rw [Real.log_pow] at h1
    nlinarith [Nat.cast_nonneg (α := ℝ) R.card]
  have hlog_le_P1 : Real.log h ≤ P₁ := by
    have h1 : Real.log h ^ 1 ≤ Real.log h ^ (480 : ℕ) :=
      pow_le_pow_right₀ (by linarith) (by norm_num)
    simpa [hP₁_def] using h1
  calc ∑ p ∈ R, (1 : ℝ) / (p : ℝ)
      ≤ ∑ _p ∈ R, (1 : ℝ) / Real.log h := by
        refine sum_le_sum fun p hp => ?_
        have hple : Real.log h ≤ (p : ℝ) :=
          (hlog_le_P1.trans hlow1).trans (mem_filter.mp (mem_filter.mp hp).1).2.2
        exact one_div_le_one_div_of_le (by linarith) hple
    _ = (R.card : ℝ) * (1 / Real.log h) := by rw [sum_const, nsmul_eq_mul]
    _ ≤ Real.log h * (1 / Real.log h) := by gcongr
    _ = 1 := by field_simp [show Real.log h ≠ 0 by linarith]

/- ## Section 4: Density Bound (H3) and Shifted 2-Interval Sieve Bound -/

private theorem density_bound : H3 := by
  obtain ⟨C, X₀, hC, hsieve⟩ := SieveDev.h3_proof
  let K := 1 / Real.log (Real.log 10)
  have hK : 0 < K := one_div_pos.mpr log_log_ten_pos
  refine ⟨480 * (C * 2 + 2) + K, by positivity, max 10 X₀, ?_⟩
  intro X h hX hh hhCap
  change |1 - density X h| ≤ (480 * (C * 2 + 2) + K) * logRatio h
  have hX10 : 10 ≤ X := (le_max_left _ _).trans hX
  have hXp : 0 < X := by linarith
  have hp : 0 < h := by linarith
  have hlog2 : 2 < Real.log h :=
    (Real.lt_log_iff_exp_lt hp).2 (hexp2_lt_ten.trans_le hh)
  have hlogX2 : 2 < Real.log X :=
    (Real.lt_log_iff_exp_lt hXp).2 (hexp2_lt_ten.trans_le hX10)
  have hleX : h ≤ X := by
    have hs : Real.sqrt (Real.log X) ≤ Real.log X :=
      Real.sqrt_le_iff.2 ⟨by linarith, by nlinarith⟩
    exact (hhCap.trans (Real.exp_le_exp.2 hs)).trans_eq (Real.exp_log hXp)
  have hround : |1 - countAvg X (fun _ => 1) X| ≤ 1 / X := by
    rw [abs_sub_comm]
    exact rounding X X hXp.le hX10
  have hround' : 1 / X ≤ K * logRatio h := calc
    _ ≤ 1 / h := div_le_div_of_nonneg_left zero_le_one hp hleX
    _ ≤ _ := by
      have hr : 1 / h ≤ logRatio h / Real.log (Real.log 10) := inv_le_logRatio h hh
      simpa [K, div_eq_mul_inv, mul_comm] using hr
  let P : ℝ := Real.log h ^ (480 : ℕ)
  have hP10 : 10 < P := by
    have hpow : (2 : ℝ) ^ 480 ≤ P := pow_le_pow_left₀ (by norm_num) hlog2.le _
    have h4 : (2 : ℝ) ^ (4 : ℕ) ≤ 2 ^ (480 : ℕ) :=
      pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (by norm_num : (10 : ℝ) < 2 ^ (4 : ℕ)).trans_le (h4.trans hpow)
  have hlogP : Real.log P = 480 * Real.log (Real.log h) := by
    simp [P, Real.log_pow]
  let missing : ℕ → ℝ := fun n => 1 - weight X h n
  have hmiss (n : ℕ) : 0 ≤ missing n ∧ missing n ≤ 1 := by
    by_cases hn : typical X h n <;> simp [missing, weight, hn]
  have hdiff : 1 - density X h =
      (1 - countAvg X (fun _ => 1) X) + countAvg X missing X := by
    simp only [density, countAvg, missing, sum_sub_distrib]
    ring
  have hbound (R : ℝ) (hR : countAvg X missing X ≤ R) :
      |1 - density X h| ≤ K * logRatio h + R := by
    rw [hdiff]
    have hm : 0 ≤ countAvg X missing X :=
      div_nonneg (sum_nonneg fun n _ => (hmiss n).1) hXp.le
    exact (abs_add_le _ _).trans (add_le_add (hround.trans hround') (by rwa [abs_of_nonneg hm]))
  have hratio : 0 ≤ logRatio h :=
    div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  by_cases hPh : P < h
  · have hsqrt : Real.sqrt (2 * X) ≤ X :=
      Real.sqrt_le_iff.2 ⟨hXp.le, by nlinarith⟩
    have hS := hsieve (2 * X) X P h
      (show X₀ ≤ 2 * X from ((le_max_right _ _).trans hX).trans (by linarith))
      hsqrt (by linarith) hP10 hPh hhCap
    let S : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j → upper h j ≤ Real.exp (Real.sqrt (Real.log X)) →
      ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ lower h j ≤ p ∧ (p : ℝ) ≤ upper h j}
    change (∑ n ∈ Icc 1 ⌊2 * X⌋₊, Sᶜ.indicator (fun _ => (1 : ℝ)) n) ≤ _ at hS
    have hs : window X X ⊆ Icc 1 ⌊2 * X⌋₊ := by
      intro n hn
      rw [window, mem_Icc] at hn
      rw [mem_Icc]
      have hce : (1 : ℕ) ≤ ⌈X⌉₊ := by
        exact_mod_cast (show (1 : ℝ) ≤ (⌈X⌉₊ : ℝ) from
          (show (1 : ℝ) ≤ X by linarith).trans (Nat.le_ceil _))
      exact ⟨hce.trans hn.1, by simpa only [two_mul] using hn.2⟩
    have hind (n : ℕ) (hn : n ∈ window X X) :
        missing n = Sᶜ.indicator (fun _ => (1 : ℝ)) n := by
      rw [window, mem_Icc] at hn
      have hlo : X ≤ n := (Nat.le_ceil X).trans (by exact_mod_cast hn.1)
      have hup : (n : ℝ) ≤ 2 * X := by
        rw [two_mul]
        exact (show (n : ℝ) ≤ (⌊X + X⌋₊ : ℝ) by exact_mod_cast hn.2).trans
          (Nat.floor_le (by positivity))
      have htyp : typical X h n ↔ n ∈ S := by
        simp only [typical, hlo, hup, true_and]
        rfl
      by_cases hnS : n ∈ S <;> simp [missing, weight, htyp, hnS]
    have hcount : countAvg X missing X ≤ C * 2 * 480 * logRatio h := by
      rw [countAvg, div_le_iff₀ hXp]
      calc
        (∑ n ∈ window X X, missing n) =
            ∑ n ∈ window X X, Sᶜ.indicator (fun _ => (1 : ℝ)) n :=
          Finset.sum_congr rfl hind
        _ ≤ ∑ n ∈ Icc 1 ⌊2 * X⌋₊, Sᶜ.indicator (fun _ => (1 : ℝ)) n :=
          sum_le_sum_of_subset_of_nonneg hs (fun n _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _)
        _ ≤ _ := hS.trans (le_of_eq (by rw [hlogP]; unfold logRatio; ring))
    calc
      _ ≤ K * logRatio h + C * 2 * 480 * logRatio h := hbound _ hcount
      _ ≤ _ := by nlinarith only [hratio]
  · have hsmall : 1 ≤ 480 * logRatio h := by
      have hs := Real.log_le_log hp (le_of_not_gt hPh)
      rw [hlogP] at hs
      unfold logRatio
      rw [← mul_div_assoc, one_le_div (by linarith : 0 < Real.log h)]
      exact hs
    have hcount : countAvg X missing X ≤ 2 := by
      have hs : countAvg X missing X ≤ countAvg X (fun _ => 1) X :=
        div_le_div_of_nonneg_right (sum_le_sum fun n _ => (hmiss n).2) hXp.le
      have hu := (abs_le.mp hround).1
      have hx : 1 / X ≤ 1 := (div_le_iff₀ hXp).2 (by linarith)
      linarith
    calc
      _ ≤ K * logRatio h + 2 := hbound _ hcount
      _ ≤ _ := by
        have htwo : 2 ≤ (C * 2 + 2) * (480 * logRatio h) := by nlinarith only [hsmall, hC, hratio]
        nlinarith only [htwo]

private lemma same_interval_pair_bound (X h : ℝ) (M d j D : ℕ)
    (hlogX2 : 2 ≤ Real.log X)
    (hh : 10 ≤ h) (hPsq : (Real.log h ^ (480 : ℕ)) ^ 2 < h)
    (hj1 : 1 ≤ j) (hQjB : upper h j ≤ Real.exp (Real.sqrt (Real.log X)))
    (hd1 : 1 ≤ d) (hdh : (d : ℝ) ≤ h)
    (hD_ge : 2 * Real.exp 1 * (Real.log (Real.log X) + 81) ≤ (D : ℝ))
    (hTailBound : 2 * (1 / 2 : ℝ) ^ (2 * D + 1) ≤ 1 / Real.log X ^ 2) :
    let Pset := (Icc 1 ⌊upper h j⌋₊).filter (fun p : ℕ => p.Prime ∧ lower h j ≤ (p : ℝ))
    let K₁ : ℝ := Real.exp 2 * (4 * Real.exp 80 + 1) ^ 2
    (((Icc 1 M).filter (fun m => (∀ p ∈ Pset, ¬ p ∣ m) ∧ (∀ q ∈ Pset, ¬ q ∣ m + d))).card : ℝ) ≤
      (M : ℝ) * K₁ * (Real.log (lower h j) / Real.log (upper h j)) ^ 2 +
      ((2 * (D : ℝ) + 2) ^ 2) * (Real.exp (Real.sqrt (Real.log X)) + 1) ^ (4 * D + 1) := by
  intro Pset K₁
  set C₀ : ℝ := 4 * Real.exp 80 with hC₀
  set B : ℝ := Real.exp (Real.sqrt (Real.log X)) with hB
  obtain ⟨hPj10, hPjsq⟩ := lower_le_upper h hh hPsq j hj1
  have hQj_gt1 : 1 < upper h j := by nlinarith only [hPj10, hPjsq]
  have hQj_pos : 0 < upper h j := by linarith only [hQj_gt1]
  have hlogPj1 : 1 ≤ Real.log (lower h j) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith only [hPj10, this])
  have hlogQj_pos : 0 < Real.log (upper h j) := Real.log_pos hQj_gt1
  have hlogQjX : Real.log (upper h j) ≤ Real.log X := by
    have h1 : Real.log (upper h j) ≤ Real.sqrt (Real.log X) := by
      rw [← Real.log_exp (Real.sqrt (Real.log X))]; exact Real.log_le_log hQj_pos hQjB
    have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ Real.log X by linarith only [hlogX2])
    have hs1 : 1 ≤ Real.sqrt (Real.log X) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith only [hlogX2])
    nlinarith only [h1, hs, hs1]
  have hinv_j : 1 / Real.log X ≤ Real.log (lower h j) / Real.log (upper h j) := by
    rw [div_le_div_iff₀ (by linarith only [hlogX2]) hlogQj_pos]
    nlinarith only [hlogPj1, hlogQjX, hlogX2, hlogQj_pos]
  have hB1 : 1 ≤ B := Real.one_le_exp (Real.sqrt_nonneg _)
  have hcard_le_B : (Pset.card : ℝ) ≤ B := by
    have h1 : Pset.card ≤ ⌊upper h j⌋₊ := by
      calc Pset.card ≤ (Icc 1 ⌊upper h j⌋₊).card := card_filter_le _ _
        _ = ⌊upper h j⌋₊ := by simp
    exact ((by exact_mod_cast h1 : (Pset.card : ℝ) ≤ ⌊upper h j⌋₊).trans
      (Nat.floor_le hQj_pos.le)).trans hQjB
  obtain ⟨hexp_j, _, hsum_j⟩ := SieveDev.prod_bound_exp (lower h j) (upper h j) hPj10 hPjsq
  set S' := Pset.filter (fun p => ¬ p ∣ d) with hS'_def
  have hS'_sub : S' ⊆ Pset := filter_subset _ _
  have hmono_filt : ((Icc 1 M).filter (fun m => (∀ p ∈ Pset, ¬ p ∣ m) ∧ (∀ q ∈ Pset, ¬ q ∣ m + d))).card ≤
      ((Icc 1 M).filter (fun m => (∀ p ∈ S', ¬ p ∣ m) ∧ (∀ q ∈ S', ¬ q ∣ m + d))).card :=
    card_le_card fun m hm => by
      simp only [mem_filter] at hm ⊢
      exact ⟨hm.1, fun p hp => hm.2.1 p (hS'_sub hp), fun q hq => hm.2.2 q (hS'_sub hq)⟩
  have hS'_prop : ∀ p ∈ S', p.Prime ∧ ¬ p ∣ d := fun p hp =>
    ⟨(mem_filter.mp (mem_filter.mp hp).1).2.1, (mem_filter.mp hp).2⟩
  have hbonf := SieveDev.bonferroni_same_set S' M d D hS'_prop
  have hdrop : ∑ p ∈ Pset.filter (· ∣ d), (1 : ℝ) / (p : ℝ) ≤ 1 :=
    sum_inv_divisors_le_one h hh hPsq j d hj1 hd1 hdh
  have hsplit_sum : ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) =
      (∑ p ∈ Pset.filter (· ∣ d), (1 : ℝ) / (p : ℝ)) + (∑ p ∈ S', (1 : ℝ) / (p : ℝ)) :=
    (sum_filter_add_sum_filter_not Pset (· ∣ d) (fun p => (1 : ℝ) / (p : ℝ))).symm
  have hprod_S' : ∏ p ∈ S', (1 - (2 : ℝ) / (p : ℝ)) ≤
      Real.exp 2 * (C₀ * (Real.log (lower h j) / Real.log (upper h j))) ^ 2 := by
    have h1 : ∏ p ∈ S', (1 - (2 : ℝ) / (p : ℝ)) ≤ ∏ p ∈ S', Real.exp (-((2 : ℝ) / (p : ℝ))) := by
      refine prod_le_prod ?_ ?_
      · intro p hp
        have hple : 10 < (p : ℝ) := hPj10.trans_le (mem_filter.mp (mem_filter.mp hp).1).2.2
        have : (2 : ℝ) / (p : ℝ) ≤ 1 := by rw [div_le_one (by linarith only [hple])]; linarith only [hple]
        linarith only [this]
      · intro p _
        have := Real.add_one_le_exp (-((2 : ℝ) / (p : ℝ)))
        linarith only [this]
    rw [← Real.exp_sum] at h1
    have hsum_eq : ∑ p ∈ S', -((2 : ℝ) / (p : ℝ)) = -2 * ∑ p ∈ S', (1 : ℝ) / (p : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
    rw [hsum_eq] at h1
    have h2 : Real.exp (-2 * ∑ p ∈ S', (1 : ℝ) / (p : ℝ)) ≤
        Real.exp 2 * (Real.exp (-(∑ p ∈ Pset, (1 : ℝ) / (p : ℝ)))) ^ 2 := by
      rw [sq, ← Real.exp_add, ← Real.exp_add]
      apply Real.exp_le_exp.2
      linarith only [hdrop, hsplit_sum]
    exact (h1.trans h2).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le hexp_j 2) (Real.exp_pos 2).le)
  have hL2_le : ∑ p ∈ S', (2 : ℝ) / (p : ℝ) ≤ 2 * (Real.log (Real.log (upper h j)) + 81) := by
    have h1 : ∑ p ∈ S', (2 : ℝ) / (p : ℝ) = 2 * ∑ p ∈ S', (1 : ℝ) / (p : ℝ) := by
      rw [mul_sum]; refine sum_congr rfl fun p _ => by ring
    have h2 : ∑ p ∈ S', (1 : ℝ) / (p : ℝ) ≤ ∑ p ∈ Pset, (1 : ℝ) / (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hS'_sub fun _ _ _ => by positivity
    linarith only [h1, h2, hsum_j]
  have hL2_cond : 2 * Real.exp 1 * (∑ p ∈ S', (2 : ℝ) / (p : ℝ)) ≤ ((2 * D + 1 : ℕ) : ℝ) := by
    have hll : Real.log (Real.log (upper h j)) ≤ Real.log (Real.log X) :=
      Real.log_le_log hlogQj_pos hlogQjX
    have he1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
    have h1 : 2 * Real.exp 1 * (∑ p ∈ S', (2 : ℝ) / (p : ℝ)) ≤
        4 * Real.exp 1 * (Real.log (Real.log X) + 81) := by nlinarith only [hL2_le, hll, he1]
    push_cast; linarith only [h1, hD_ge]
  have htail_S' : ∑ k ∈ Icc (2 * D + 1) S'.card,
      (∑ p ∈ S', (2 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤
      (Real.log (lower h j) / Real.log (upper h j)) ^ 2 := by
    have ht := SieveDev.tail_bound (∑ p ∈ S', (2 : ℝ) / (p : ℝ))
      (sum_nonneg fun _ _ => by positivity) (2 * D + 1) S'.card hL2_cond (by omega)
    have hsq_inv : 1 / Real.log X ^ 2 ≤ (Real.log (lower h j) / Real.log (upper h j)) ^ 2 := by
      rw [show (1 : ℝ) / Real.log X ^ 2 = (1 / Real.log X) ^ 2 by ring]
      exact pow_le_pow_left₀ (by positivity) hinv_j 2
    exact (ht.trans hTailBound).trans hsq_inv
  have herr_S' : ∑ k ∈ range (2 * D + 1), (2 * (S'.card : ℝ)) ^ k ≤
      ((2 * (D : ℝ) + 2) ^ 2) * (B + 1) ^ (4 * D + 1) := by
    have hS'_card : (S'.card : ℝ) ≤ B :=
      (by exact_mod_cast card_le_card hS'_sub : (S'.card : ℝ) ≤ Pset.card).trans hcard_le_B
    have h2B : 2 * (S'.card : ℝ) ≤ (B + 1) ^ 2 := by nlinarith only [hS'_card, hB1]
    calc ∑ k ∈ range (2 * D + 1), (2 * (S'.card : ℝ)) ^ k
        ≤ ∑ _k ∈ range (2 * D + 1), (B + 1) ^ (4 * D + 1) := by
          refine sum_le_sum fun k hk => ?_
          have hk' : k < 2 * D + 1 := mem_range.mp hk
          calc (2 * (S'.card : ℝ)) ^ k ≤ ((B + 1) ^ 2) ^ k :=
                pow_le_pow_left₀ (mul_nonneg zero_le_two (Nat.cast_nonneg _)) h2B k
            _ = (B + 1) ^ (2 * k) := (pow_mul (B + 1) 2 k).symm
            _ ≤ (B + 1) ^ (4 * D + 1) := pow_le_pow_right₀ (by linarith only [hB1]) (by omega)
      _ = ((2 * D + 1 : ℕ) : ℝ) * (B + 1) ^ (4 * D + 1) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ ((2 * (D : ℝ) + 2) ^ 2) * (B + 1) ^ (4 * D + 1) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith only [hB1]) _)
          push_cast; nlinarith only [Nat.cast_nonneg (α := ℝ) D]
  have hcoef : Real.exp 2 * C₀ ^ 2 + 1 ≤ K₁ := by
    have hC0_pos : 0 < C₀ := by positivity
    have he2 : 1 ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    dsimp only [K₁]; rw [← hC₀]; nlinarith only [hC0_pos, he2]
  have hmonoR : (((Icc 1 M).filter (fun m => (∀ p ∈ Pset, ¬ p ∣ m) ∧ (∀ q ∈ Pset, ¬ q ∣ m + d))).card : ℝ) ≤
      (((Icc 1 M).filter (fun m => (∀ p ∈ S', ¬ p ∣ m) ∧ (∀ q ∈ S', ¬ q ∣ m + d))).card : ℝ) := by
    exact_mod_cast hmono_filt
  have hcomb : (∏ p ∈ S', (1 - (2 : ℝ) / (p : ℝ))) +
      ∑ k ∈ Icc (2 * D + 1) S'.card, (∑ p ∈ S', (2 : ℝ) / (p : ℝ)) ^ k / (Nat.factorial k : ℝ) ≤
      K₁ * (Real.log (lower h j) / Real.log (upper h j)) ^ 2 := by
    have hsq_nn : 0 ≤ (Real.log (lower h j) / Real.log (upper h j)) ^ 2 := sq_nonneg _
    have hprod_S'' : ∏ p ∈ S', (1 - (2 : ℝ) / (p : ℝ)) ≤
        Real.exp 2 * C₀ ^ 2 * (Real.log (lower h j) / Real.log (upper h j)) ^ 2 := by
      rw [mul_pow] at hprod_S'; linarith only [hprod_S']
    nlinarith only [hprod_S'', htail_S', hcoef, hsq_nn]
  have hM_comb := mul_le_mul_of_nonneg_left hcomb (Nat.cast_nonneg M)
  exact (hmonoR.trans hbonf).trans (by linarith only [hM_comb, herr_S'])

private lemma disjoint_interval_pair_bound (X h : ℝ) (M d j k D : ℕ)
    (hlogX2 : 2 ≤ Real.log X)
    (hh : 10 ≤ h) (hPsq : (Real.log h ^ (480 : ℕ)) ^ 2 < h)
    (hj1 : 1 ≤ j) (hk1 : 1 ≤ k) (hjk : j ≠ k)
    (hQjB : upper h j ≤ Real.exp (Real.sqrt (Real.log X)))
    (hQkB : upper h k ≤ Real.exp (Real.sqrt (Real.log X)))
    (hD_ge : 2 * Real.exp 1 * (Real.log (Real.log X) + 81) ≤ (D : ℝ))
    (hTailBound : 2 * (1 / 2 : ℝ) ^ (2 * D + 1) ≤ 1 / Real.log X ^ 2) :
    let Psetj := (Icc 1 ⌊upper h j⌋₊).filter (fun p : ℕ => p.Prime ∧ lower h j ≤ (p : ℝ))
    let Psetk := (Icc 1 ⌊upper h k⌋₊).filter (fun p : ℕ => p.Prime ∧ lower h k ≤ (p : ℝ))
    let K₁ : ℝ := Real.exp 2 * (4 * Real.exp 80 + 1) ^ 2
    (((Icc 1 M).filter (fun m => (∀ p ∈ Psetj, ¬ p ∣ m) ∧ (∀ q ∈ Psetk, ¬ q ∣ m + d))).card : ℝ) ≤
      (M : ℝ) * K₁ * (Real.log (lower h j) / Real.log (upper h j)) *
        (Real.log (lower h k) / Real.log (upper h k)) +
      ((2 * (D : ℝ) + 2) ^ 2) * (Real.exp (Real.sqrt (Real.log X)) + 1) ^ (4 * D + 1) := by
  intro Psetj Psetk K₁
  set C₀ : ℝ := 4 * Real.exp 80 with hC₀
  set B : ℝ := Real.exp (Real.sqrt (Real.log X)) with hB
  obtain ⟨hPj10, hPjsq⟩ := lower_le_upper h hh hPsq j hj1
  obtain ⟨hPk10, hPksq⟩ := lower_le_upper h hh hPsq k hk1
  have hQj_gt1 : 1 < upper h j := by nlinarith only [hPj10, hPjsq]
  have hQk_gt1 : 1 < upper h k := by nlinarith only [hPk10, hPksq]
  have hQj_pos : 0 < upper h j := by linarith only [hQj_gt1]
  have hQk_pos : 0 < upper h k := by linarith only [hQk_gt1]
  have hlogPj1 : 1 ≤ Real.log (lower h j) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith only [hPj10, this])
  have hlogPk1 : 1 ≤ Real.log (lower h k) := by
    rw [← Real.log_exp 1]
    exact Real.log_le_log (Real.exp_pos 1) (by have := Real.exp_one_lt_d9; linarith only [hPk10, this])
  have hlogQj_pos : 0 < Real.log (upper h j) := Real.log_pos hQj_gt1
  have hlogQk_pos : 0 < Real.log (upper h k) := Real.log_pos hQk_gt1
  have hsqrt_le_logX : Real.sqrt (Real.log X) ≤ Real.log X := by
    have hs := Real.mul_self_sqrt (show (0 : ℝ) ≤ Real.log X by linarith only [hlogX2])
    have hs1 : 1 ≤ Real.sqrt (Real.log X) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith only [hlogX2])
    nlinarith only [hs, hs1]
  have hlogQjX : Real.log (upper h j) ≤ Real.log X := by
    have h1 : Real.log (upper h j) ≤ Real.sqrt (Real.log X) := by
      rw [← Real.log_exp (Real.sqrt (Real.log X))]; exact Real.log_le_log hQj_pos hQjB
    linarith only [h1, hsqrt_le_logX]
  have hlogQkX : Real.log (upper h k) ≤ Real.log X := by
    have h1 : Real.log (upper h k) ≤ Real.sqrt (Real.log X) := by
      rw [← Real.log_exp (Real.sqrt (Real.log X))]; exact Real.log_le_log hQk_pos hQkB
    linarith only [h1, hsqrt_le_logX]
  have hinv_j : 1 / Real.log X ≤ Real.log (lower h j) / Real.log (upper h j) := by
    rw [div_le_div_iff₀ (by linarith only [hlogX2]) hlogQj_pos]
    nlinarith only [hlogPj1, hlogQjX, hlogX2, hlogQj_pos]
  have hinv_k : 1 / Real.log X ≤ Real.log (lower h k) / Real.log (upper h k) := by
    rw [div_le_div_iff₀ (by linarith only [hlogX2]) hlogQk_pos]
    nlinarith only [hlogPk1, hlogQkX, hlogX2, hlogQk_pos]
  have hinv2_le : 1 / Real.log X ^ 2 ≤ 1 / Real.log X := by
    have hlogX_pos : 0 < Real.log X := by linarith only [hlogX2]
    rw [div_le_div_iff₀ (pow_pos hlogX_pos 2) hlogX_pos]; nlinarith only [hlogX2]
  have hB1 : 1 ≤ B := Real.one_le_exp (Real.sqrt_nonneg _)
  have hcard_j : (Psetj.card : ℝ) ≤ B := by
    have h1 : Psetj.card ≤ ⌊upper h j⌋₊ := (card_filter_le _ _).trans (by simp)
    exact ((by exact_mod_cast h1 : (Psetj.card : ℝ) ≤ ⌊upper h j⌋₊).trans (Nat.floor_le hQj_pos.le)).trans hQjB
  have hcard_k : (Psetk.card : ℝ) ≤ B := by
    have h1 : Psetk.card ≤ ⌊upper h k⌋₊ := (card_filter_le _ _).trans (by simp)
    exact ((by exact_mod_cast h1 : (Psetk.card : ℝ) ≤ ⌊upper h k⌋₊).trans (Nat.floor_le hQk_pos.le)).trans hQkB
  obtain ⟨_, hprod_j, hsum_j⟩ := SieveDev.prod_bound_exp (lower h j) (upper h j) hPj10 hPjsq
  obtain ⟨_, hprod_k, hsum_k⟩ := SieveDev.prod_bound_exp (lower h k) (upper h k) hPk10 hPksq
  have hdisj : Disjoint Psetj Psetk := by
    rw [Finset.disjoint_left]
    intro p hpj hpk
    have hpj_le : (p : ℝ) ≤ upper h j :=
      (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hpj).1).2 : (p : ℝ) ≤ ⌊upper h j⌋₊).trans
        (Nat.floor_le hQj_pos.le)
    have hpk_le : (p : ℝ) ≤ upper h k :=
      (by exact_mod_cast (mem_Icc.mp (mem_filter.mp hpk).1).2 : (p : ℝ) ≤ ⌊upper h k⌋₊).trans
        (Nat.floor_le hQk_pos.le)
    have hpj_ge : lower h j ≤ (p : ℝ) := (mem_filter.mp hpj).2.2
    have hpk_ge : lower h k ≤ (p : ℝ) := (mem_filter.mp hpk).2.2
    rcases lt_or_gt_of_ne hjk with hlt | hgt
    · have := upper_lt_lower_of_lt h hh hPsq hj1 hlt; linarith only [hpj_le, hpk_ge, this]
    · have := upper_lt_lower_of_lt h hh hPsq hk1 hgt; linarith only [hpk_le, hpj_ge, this]
  have hbonf := SieveDev.bonferroni_disjoint_pair Psetj Psetk
    (fun p hp => (mem_filter.mp hp).2.1) (fun q hq => (mem_filter.mp hq).2.1) hdisj M d D
  have htail_j : ∑ i ∈ Icc (2 * D + 1) Psetj.card,
      (∑ p ∈ Psetj, (1 : ℝ) / (p : ℝ)) ^ i / (Nat.factorial i : ℝ) ≤
      Real.log (lower h j) / Real.log (upper h j) := by
    have hll : Real.log (Real.log (upper h j)) ≤ Real.log (Real.log X) :=
      Real.log_le_log hlogQj_pos hlogQjX
    have hcond : 2 * Real.exp 1 * (∑ p ∈ Psetj, (1 : ℝ) / (p : ℝ)) ≤ ((2 * D + 1 : ℕ) : ℝ) := by
      have he1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      push_cast; nlinarith only [hsum_j, hll, hD_ge, he1, hD0]
    have ht := SieveDev.tail_bound (∑ p ∈ Psetj, (1 : ℝ) / (p : ℝ))
      (sum_nonneg fun _ _ => by positivity) (2 * D + 1) Psetj.card hcond (by omega)
    exact ((ht.trans hTailBound).trans hinv2_le).trans hinv_j
  have htail_k : ∑ i ∈ Icc (2 * D + 1) Psetk.card,
      (∑ q ∈ Psetk, (1 : ℝ) / (q : ℝ)) ^ i / (Nat.factorial i : ℝ) ≤
      Real.log (lower h k) / Real.log (upper h k) := by
    have hll : Real.log (Real.log (upper h k)) ≤ Real.log (Real.log X) :=
      Real.log_le_log hlogQk_pos hlogQkX
    have hcond : 2 * Real.exp 1 * (∑ q ∈ Psetk, (1 : ℝ) / (q : ℝ)) ≤ ((2 * D + 1 : ℕ) : ℝ) := by
      have he1 : 0 ≤ Real.exp 1 := (Real.exp_pos 1).le
      have hD0 : (0 : ℝ) ≤ D := Nat.cast_nonneg D
      push_cast; nlinarith only [hsum_k, hll, hD_ge, he1, hD0]
    have ht := SieveDev.tail_bound (∑ q ∈ Psetk, (1 : ℝ) / (q : ℝ))
      (sum_nonneg fun _ _ => by positivity) (2 * D + 1) Psetk.card hcond (by omega)
    exact ((ht.trans hTailBound).trans hinv2_le).trans hinv_k
  have hfac_k_nn : 0 ≤ (∏ q ∈ Psetk, (1 - (1 : ℝ) / (q : ℝ))) +
      ∑ i ∈ Icc (2 * D + 1) Psetk.card, (∑ q ∈ Psetk, (1 : ℝ) / (q : ℝ)) ^ i / (Nat.factorial i : ℝ) := by
    have h1 : 0 ≤ ∏ q ∈ Psetk, (1 - (1 : ℝ) / (q : ℝ)) := prod_nonneg fun q hq => by
      have := (mem_filter.mp hq).2.1.two_le
      have : (1 : ℝ) / (q : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact_mod_cast (by omega : 1 ≤ q)
      linarith only [this]
    have h2 : 0 ≤ ∑ i ∈ Icc (2 * D + 1) Psetk.card,
        (∑ q ∈ Psetk, (1 : ℝ) / (q : ℝ)) ^ i / (Nat.factorial i : ℝ) :=
      sum_nonneg fun _ _ => by
        have : 0 ≤ ∑ q ∈ Psetk, (1 : ℝ) / (q : ℝ) := sum_nonneg fun _ _ => by positivity
        positivity
    linarith only [h1, h2]
  have hfac_j_le : (∏ p ∈ Psetj, (1 - (1 : ℝ) / (p : ℝ))) +
      ∑ i ∈ Icc (2 * D + 1) Psetj.card, (∑ p ∈ Psetj, (1 : ℝ) / (p : ℝ)) ^ i / (Nat.factorial i : ℝ) ≤
      (C₀ + 1) * (Real.log (lower h j) / Real.log (upper h j)) := by
    rw [hC₀]; linarith only [hprod_j, htail_j]
  have hfac_k_le : (∏ q ∈ Psetk, (1 - (1 : ℝ) / (q : ℝ))) +
      ∑ i ∈ Icc (2 * D + 1) Psetk.card, (∑ q ∈ Psetk, (1 : ℝ) / (q : ℝ)) ^ i / (Nat.factorial i : ℝ) ≤
      (C₀ + 1) * (Real.log (lower h k) / Real.log (upper h k)) := by
    rw [hC₀]; linarith only [hprod_k, htail_k]
  have hmain_le : (M : ℝ) *
      ((∏ p ∈ Psetj, (1 - (1 : ℝ) / (p : ℝ))) +
        ∑ i ∈ Icc (2 * D + 1) Psetj.card, (∑ p ∈ Psetj, (1 : ℝ) / (p : ℝ)) ^ i / (Nat.factorial i : ℝ)) *
      ((∏ q ∈ Psetk, (1 - (1 : ℝ) / (q : ℝ))) +
        ∑ i ∈ Icc (2 * D + 1) Psetk.card, (∑ q ∈ Psetk, (1 : ℝ) / (q : ℝ)) ^ i / (Nat.factorial i : ℝ)) ≤
      (M : ℝ) * K₁ * (Real.log (lower h j) / Real.log (upper h j)) *
        (Real.log (lower h k) / Real.log (upper h k)) := by
    have hrj_nn : 0 ≤ Real.log (lower h j) / Real.log (upper h j) :=
      div_nonneg (by linarith only [hlogPj1]) hlogQj_pos.le
    have hrk_nn : 0 ≤ Real.log (lower h k) / Real.log (upper h k) :=
      div_nonneg (by linarith only [hlogPk1]) hlogQk_pos.le
    have hmul := mul_le_mul hfac_j_le hfac_k_le hfac_k_nn (mul_nonneg (by positivity) hrj_nn)
    have he2 : (1 : ℝ) ≤ Real.exp 2 := Real.one_le_exp (by norm_num)
    have hK1_ge : (C₀ + 1) ^ 2 ≤ K₁ := by dsimp only [K₁]; rw [← hC₀]; nlinarith only [he2, sq_nonneg (C₀ + 1)]
    have hprod_nn : 0 ≤ (Real.log (lower h j) / Real.log (upper h j)) *
        (Real.log (lower h k) / Real.log (upper h k)) := mul_nonneg hrj_nn hrk_nn
    have hstep1 : ((C₀ + 1) * (Real.log (lower h j) / Real.log (upper h j))) *
        ((C₀ + 1) * (Real.log (lower h k) / Real.log (upper h k))) ≤
        K₁ * (Real.log (lower h j) / Real.log (upper h j)) *
          (Real.log (lower h k) / Real.log (upper h k)) := by
      have : ((C₀ + 1) * (Real.log (lower h j) / Real.log (upper h j))) *
          ((C₀ + 1) * (Real.log (lower h k) / Real.log (upper h k))) =
          (C₀ + 1) ^ 2 * ((Real.log (lower h j) / Real.log (upper h j)) *
            (Real.log (lower h k) / Real.log (upper h k))) := by ring
      rw [this, mul_assoc]
      exact mul_le_mul_of_nonneg_right hK1_ge hprod_nn
    have hMmul := mul_le_mul_of_nonneg_left (hmul.trans hstep1) (Nat.cast_nonneg M)
    simpa only [mul_assoc] using hMmul
  have herr_bnd : ∀ (c : ℝ), 0 ≤ c → c ≤ B →
      ∑ t ∈ range (2 * D + 1), c ^ t ≤ (2 * (D : ℝ) + 2) * (B + 1) ^ (2 * D) := by
    intro c hc0 hcB
    calc ∑ t ∈ range (2 * D + 1), c ^ t
        ≤ ∑ _t ∈ range (2 * D + 1), (B + 1) ^ (2 * D) := by
          refine sum_le_sum fun t ht => ?_
          have ht' : t < 2 * D + 1 := mem_range.mp ht
          exact (pow_le_pow_left₀ hc0 (by linarith only [hcB]) t).trans
            (pow_le_pow_right₀ (by linarith only [hB1]) (by omega))
      _ = ((2 * D + 1 : ℕ) : ℝ) * (B + 1) ^ (2 * D) := by rw [sum_const, card_range, nsmul_eq_mul]
      _ ≤ (2 * (D : ℝ) + 2) * (B + 1) ^ (2 * D) := by
          refine mul_le_mul_of_nonneg_right ?_ (pow_nonneg (by linarith only [hB1]) _)
          push_cast; linarith
  have herr_prod : (∑ t ∈ range (2 * D + 1), (Psetj.card : ℝ) ^ t) *
      (∑ t ∈ range (2 * D + 1), (Psetk.card : ℝ) ^ t) ≤
      ((2 * (D : ℝ) + 2) ^ 2) * (B + 1) ^ (4 * D + 1) := by
    have h1 := mul_le_mul (herr_bnd _ (Nat.cast_nonneg _) hcard_j) (herr_bnd _ (Nat.cast_nonneg _) hcard_k)
      (sum_nonneg fun _ _ => by positivity) (mul_nonneg (by positivity) (pow_nonneg (by linarith only [hB1]) _))
    calc _ ≤ ((2 * (D : ℝ) + 2) * (B + 1) ^ (2 * D)) * ((2 * (D : ℝ) + 2) * (B + 1) ^ (2 * D)) := h1
      _ = ((2 * (D : ℝ) + 2) ^ 2) * (B + 1) ^ (4 * D) := by
          rw [show 4 * D = 2 * D + 2 * D by omega, pow_add]; ring
      _ ≤ ((2 * (D : ℝ) + 2) ^ 2) * (B + 1) ^ (4 * D + 1) := by
          refine mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (by linarith only [hB1]) (by omega)) (sq_nonneg _)
  linarith only [hbonf, hmain_le, herr_prod]

private lemma shifted_pair_sieve :
    ∃ C_pair X₁ : ℝ, 0 < C_pair ∧ 10 ≤ X₁ ∧ ∀ X h : ℝ,
      X₁ ≤ X → 10 ≤ h → (Real.log h ^ (480 : ℕ)) ^ 2 < h →
      h ≤ Real.exp (Real.sqrt (Real.log X)) →
      let S : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j → upper h j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ lower h j ≤ p ∧ (p : ℝ) ≤ upper h j}
      ∀ d : ℕ, 1 ≤ d → (d : ℝ) ≤ h →
        (((Icc 1 ⌊2 * X⌋₊).filter (fun m => m ∉ S ∧ m + d ∉ S)).card : ℝ) ≤
          C_pair * (logRatio h ^ 2 + scaleErr X) * X := by
  obtain ⟨X₁, hX₁⟩ := SieveDev.eventually_X_all
  set K₁ : ℝ := Real.exp 2 * (4 * Real.exp 80 + 1) ^ 2 with hK₁
  refine ⟨2 * K₁ * (960 : ℝ) ^ 2 + 8, max X₁ 10, by positivity, le_max_right _ _,
    fun X h hX hh hPsq hhCap => ?_⟩
  intro S d hd1 hdh
  obtain ⟨hlogX2, hEbound, hTailBound, _⟩ := hX₁ X (le_trans (le_max_left _ _) hX)
  have hX10 : 10 ≤ X := (le_max_right _ _).trans hX
  have hXp : 0 < X := by linarith
  have hp : 0 < h := by linarith
  have hlog2 : 2 < Real.log h := (Real.lt_log_iff_exp_lt hp).2 (hexp2_lt_ten.trans_le hh)
  set P₁ : ℝ := Real.log h ^ (480 : ℕ) with hP₁
  have hP10 : 10 < P₁ := by
    have hpow : (2 : ℝ) ^ 480 ≤ P₁ := pow_le_pow_left₀ (by norm_num) hlog2.le _
    have h4 : (2 : ℝ) ^ (4 : ℕ) ≤ 2 ^ (480 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
    exact (by norm_num : (10 : ℝ) < 2 ^ (4 : ℕ)).trans_le (h4.trans hpow)
  have hPh : P₁ < h := by nlinarith only [hP10, hPsq]
  have hlogP1 : Real.log P₁ = 480 * Real.log (Real.log h) := by simp [P₁, Real.log_pow]
  set B := Real.exp (Real.sqrt (Real.log X)) with hB
  set J := ⌊Real.sqrt (Real.log X)⌋₊ + 1 with hJ
  set Act := (Icc 1 J).filter (fun j : ℕ => upper h j ≤ B) with hAct
  set Pset : ℕ → Finset ℕ := fun j =>
    (Icc 1 ⌊upper h j⌋₊).filter (fun p : ℕ => p.Prime ∧ lower h j ≤ (p : ℝ)) with hPset
  set M := ⌊2 * X⌋₊ with hM
  have hMle : (M : ℝ) ≤ 2 * X := Nat.floor_le (by positivity)
  set D := ⌈2 * Real.exp 1 * (Real.log (Real.log X) + 81)⌉₊ with hD
  have hD_ge : 2 * Real.exp 1 * (Real.log (Real.log X) + 81) ≤ (D : ℝ) := Nat.le_ceil _
  have hratio_j : ∀ j ∈ Act,
      Real.log (lower h j) / Real.log (upper h j) = 480 * logRatio h / (j : ℝ) ^ 2 := by
    intro j hj
    have hj1 : 1 ≤ j := (mem_Icc.mp (mem_filter.mp hj).1).1
    by_cases hjeq : j = 1
    · subst hjeq
      simp only [lower, upper, if_true, Nat.cast_one, one_pow, div_one]
      rw [hlogP1]; unfold logRatio; ring
    · simp only [lower, upper, hjeq, if_false]
      obtain ⟨_, _, f3, _⟩ := SieveDev.jfacts P₁ h hP10 hPh j (by omega)
      rw [f3, hlogP1]; unfold logRatio; ring
  have hactive_le_J : ∀ j : ℕ, 1 ≤ j → upper h j ≤ B → j ≤ J := by
    intro j hj hQj
    by_cases hjeq : j = 1
    · omega
    · simp only [upper, hjeq, if_false] at hQj
      obtain ⟨_, _, _, f4⟩ := SieveDev.jfacts P₁ h hP10 hPh j (by omega)
      have h1 : (j : ℝ) ≤ Real.sqrt (Real.log X) := by
        have := Real.log_le_log (Real.exp_pos _) hQj
        rw [Real.log_exp, hB, Real.log_exp] at this
        linarith
      have := Nat.le_floor h1
      omega
  have hmiss_iff : ∀ j : ℕ, 1 ≤ j → ∀ m : ℕ,
      (¬ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ lower h j ≤ (p : ℝ) ∧ (p : ℝ) ≤ upper h j) ↔
        ∀ p ∈ Pset j, ¬ p ∣ m := by
    intro j hj m
    obtain ⟨h10, hsq⟩ := lower_le_upper h hh hPsq j hj
    have hQpos : 0 < upper h j := by nlinarith only [h10, hsq]
    constructor
    · intro hnot p hp hpm
      simp only [hPset, mem_filter, mem_Icc] at hp
      exact hnot ⟨p, hp.2.1, hpm, hp.2.2, (by exact_mod_cast hp.1.2 : (p : ℝ) ≤ ⌊upper h j⌋₊).trans
        (Nat.floor_le hQpos.le)⟩
    · rintro hnot ⟨p, hp, hpm, h1, h2⟩
      refine hnot p ?_ hpm
      simp only [hPset, mem_filter, mem_Icc]
      exact ⟨⟨hp.one_lt.le, Nat.le_floor h2⟩, hp, h1⟩
  have hsub : (Icc 1 M).filter (fun m => m ∉ S ∧ m + d ∉ S) ⊆
      (Act ×ˢ Act).biUnion (fun jk =>
        (Icc 1 M).filter (fun m => (∀ p ∈ Pset jk.1, ¬ p ∣ m) ∧ (∀ q ∈ Pset jk.2, ¬ q ∣ m + d))) := by
    intro m hm
    simp only [mem_filter] at hm
    obtain ⟨hmI, hm1, hm2⟩ := hm
    have hex1 : ∃ j ∈ Act, ∀ p ∈ Pset j, ¬ p ∣ m := by
      have : ∃ j : ℕ, 1 ≤ j ∧ upper h j ≤ B ∧
          ¬ ∃ p : ℕ, p.Prime ∧ p ∣ m ∧ lower h j ≤ (p : ℝ) ∧ (p : ℝ) ≤ upper h j := by
        by_contra hc; apply hm1; intro j hj hQj; by_contra hne; exact hc ⟨j, hj, hQj, hne⟩
      obtain ⟨j, hj, hQj, hne⟩ := this
      exact ⟨j, mem_filter.mpr ⟨mem_Icc.mpr ⟨hj, hactive_le_J j hj hQj⟩, hQj⟩,
        (hmiss_iff j hj m).mp hne⟩
    have hex2 : ∃ k ∈ Act, ∀ q ∈ Pset k, ¬ q ∣ m + d := by
      have : ∃ k : ℕ, 1 ≤ k ∧ upper h k ≤ B ∧
          ¬ ∃ q : ℕ, q.Prime ∧ q ∣ m + d ∧ lower h k ≤ (q : ℝ) ∧ (q : ℝ) ≤ upper h k := by
        by_contra hc; apply hm2; intro k hk hQk; by_contra hne; exact hc ⟨k, hk, hQk, hne⟩
      obtain ⟨k, hk, hQk, hne⟩ := this
      exact ⟨k, mem_filter.mpr ⟨mem_Icc.mpr ⟨hk, hactive_le_J k hk hQk⟩, hQk⟩,
        (hmiss_iff k hk (m + d)).mp hne⟩
    obtain ⟨j, hj, hjm⟩ := hex1
    obtain ⟨k, hk, hkm⟩ := hex2
    rw [mem_biUnion]
    exact ⟨(j, k), mem_product.mpr ⟨hj, hk⟩, mem_filter.mpr ⟨hmI, hjm, hkm⟩⟩
  have hcard_union : (((Icc 1 M).filter (fun m => m ∉ S ∧ m + d ∉ S)).card : ℝ) ≤
      ∑ j ∈ Act, ∑ k ∈ Act,
        (((Icc 1 M).filter (fun m => (∀ p ∈ Pset j, ¬ p ∣ m) ∧ (∀ q ∈ Pset k, ¬ q ∣ m + d))).card : ℝ) := by
    have h1 := (card_le_card hsub).trans card_biUnion_le
    rw [sum_product] at h1
    exact_mod_cast h1
  have hpair_bound : ∀ j ∈ Act, ∀ k ∈ Act,
      (((Icc 1 M).filter (fun m => (∀ p ∈ Pset j, ¬ p ∣ m) ∧ (∀ q ∈ Pset k, ¬ q ∣ m + d))).card : ℝ) ≤
        (M : ℝ) * K₁ * (Real.log (lower h j) / Real.log (upper h j)) *
          (Real.log (lower h k) / Real.log (upper h k)) +
        ((2 * (D : ℝ) + 2) ^ 2) * (B + 1) ^ (4 * D + 1) := by
    intro j hj k hk
    have hj1 : 1 ≤ j := (mem_Icc.mp (mem_filter.mp hj).1).1
    have hk1 : 1 ≤ k := (mem_Icc.mp (mem_filter.mp hk).1).1
    have hQjB : upper h j ≤ B := (mem_filter.mp hj).2
    have hQkB : upper h k ≤ B := (mem_filter.mp hk).2
    by_cases hjk : j = k
    · subst hjk
      have h1 := same_interval_pair_bound X h M d j D hlogX2 hh hPsq hj1 hQjB hd1 hdh hD_ge hTailBound
      dsimp only at h1
      rw [hK₁, hB, hPset]
      dsimp only
      exact h1.trans (le_of_eq (by ring))
    · exact disjoint_interval_pair_bound X h M d j k D hlogX2 hh hPsq hj1 hk1 hjk hQjB hQkB hD_ge hTailBound
  -- Sum over (j, k) ∈ Act × Act
  have hsum_act : ∑ j ∈ Act, Real.log (lower h j) / Real.log (upper h j) ≤ 960 * logRatio h := by
    have hlr_nn : 0 ≤ logRatio h := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    calc ∑ j ∈ Act, Real.log (lower h j) / Real.log (upper h j)
        = ∑ j ∈ Act, 480 * logRatio h / (j : ℝ) ^ 2 := sum_congr rfl hratio_j
      _ ≤ ∑ j ∈ Icc 1 J, 480 * logRatio h / (j : ℝ) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (filter_subset _ _) fun _ _ _ => by positivity
      _ = 480 * logRatio h * ∑ j ∈ Icc 1 J, ((j : ℝ) ^ 2)⁻¹ := by
          rw [mul_sum]; refine sum_congr rfl fun j _ => by ring
      _ ≤ 480 * logRatio h * 2 := by
          gcongr
          have hIoo : Icc 1 J = Ioo 0 (J + 1) := by ext j; simp only [mem_Icc, mem_Ioo]; omega
          rw [hIoo]
          simpa using sum_Ioo_inv_sq_le (α := ℝ) 0 (J + 1)
      _ = 960 * logRatio h := by ring
  have hsum_act_nn : 0 ≤ ∑ j ∈ Act, Real.log (lower h j) / Real.log (upper h j) := by
    refine sum_nonneg fun j hj => ?_
    rw [hratio_j j hj]
    have : 0 ≤ logRatio h := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
    positivity
  have hAct_card : (Act.card : ℝ) ^ 2 ≤ 4 * Real.log X := by
    have h1 : Act.card ≤ J := by
      calc Act.card ≤ (Icc 1 J).card := card_filter_le _ _
        _ = J := by simp
    have hJle : (J : ℝ) ≤ Real.sqrt (Real.log X) + 1 := by
      rw [hJ]; push_cast
      linarith [Nat.floor_le (Real.sqrt_nonneg (Real.log X))]
    have hsx1 : 1 ≤ Real.sqrt (Real.log X) := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_le_sqrt (by linarith)
    have h2 : (Act.card : ℝ) ≤ 2 * Real.sqrt (Real.log X) := by
      have : (Act.card : ℝ) ≤ (J : ℝ) := by exact_mod_cast h1
      linarith
    calc (Act.card : ℝ) ^ 2 ≤ (2 * Real.sqrt (Real.log X)) ^ 2 :=
          pow_le_pow_left₀ (Nat.cast_nonneg _) h2 2
      _ = 4 * Real.log X := by
          rw [mul_pow, Real.sq_sqrt (by linarith)]; ring
  have herr_sum : (Act.card : ℝ) ^ 2 * (((2 * (D : ℝ) + 2) ^ 2) * (B + 1) ^ (4 * D + 1)) ≤
      4 * scaleErr X * X := by
    have h1 : (Act.card : ℝ) ^ 2 * (((2 * (D : ℝ) + 2) ^ 2) * (B + 1) ^ (4 * D + 1)) ≤
        (4 * Real.log X) * (X / Real.log X ^ 3) :=
      mul_le_mul hAct_card hEbound (by positivity) (by positivity)
    have h2 : (4 * Real.log X) * (X / Real.log X ^ 3) = 4 * (1 / Real.log X ^ 2) * X := by
      have hne : Real.log X ≠ 0 := by linarith
      field_simp [hne]
    have h3 : 1 / Real.log X ^ 2 ≤ scaleErr X := by
      have hlogX_pos : 0 < Real.log X := by linarith only [hlogX2]
      have hinv2 : 1 / Real.log X ^ 2 ≤ 1 / Real.log X := by
        rw [div_le_div_iff₀ (pow_pos hlogX_pos 2) hlogX_pos]; nlinarith only [hlogX2]
      exact hinv2.trans (inv_log_le_scaleErr X (by linarith only [hlogX2]))
    calc _ ≤ (4 * Real.log X) * (X / Real.log X ^ 3) := h1
      _ = 4 * (1 / Real.log X ^ 2) * X := h2
      _ ≤ 4 * scaleErr X * X := by gcongr
  calc (((Icc 1 M).filter (fun m => m ∉ S ∧ m + d ∉ S)).card : ℝ)
      ≤ ∑ j ∈ Act, ∑ k ∈ Act,
          ((M : ℝ) * K₁ * (Real.log (lower h j) / Real.log (upper h j)) *
            (Real.log (lower h k) / Real.log (upper h k)) +
          ((2 * (D : ℝ) + 2) ^ 2) * (B + 1) ^ (4 * D + 1)) :=
        hcard_union.trans (sum_le_sum fun j hj => sum_le_sum fun k hk => hpair_bound j hj k hk)
    _ = (M : ℝ) * K₁ * (∑ j ∈ Act, Real.log (lower h j) / Real.log (upper h j)) ^ 2 +
        (Act.card : ℝ) ^ 2 * (((2 * (D : ℝ) + 2) ^ 2) * (B + 1) ^ (4 * D + 1)) := by
        simp only [sum_add_distrib, sum_const, nsmul_eq_mul]
        congr 1
        · rw [sq, sum_mul]
          simp only [mul_sum]
          refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring
        · ring
    _ ≤ (2 * X) * K₁ * (960 * logRatio h) ^ 2 + 4 * scaleErr X * X := by
        have hM1 : (M : ℝ) * K₁ * (∑ j ∈ Act, Real.log (lower h j) / Real.log (upper h j)) ^ 2 ≤
            (2 * X) * K₁ * (960 * logRatio h) ^ 2 := by
          have hsq := pow_le_pow_left₀ hsum_act_nn hsum_act 2
          have h1 : (M : ℝ) * K₁ ≤ (2 * X) * K₁ := mul_le_mul_of_nonneg_right hMle (by positivity)
          exact mul_le_mul h1 hsq (sq_nonneg _) (by positivity)
        linarith only [hM1, herr_sum]
    _ ≤ (2 * K₁ * (960 : ℝ) ^ 2 + 8) * (logRatio h ^ 2 + scaleErr X) * X := by
        have hs0 : 0 ≤ scaleErr X := by unfold scaleErr; positivity
        have hr0 : 0 ≤ logRatio h ^ 2 := sq_nonneg _
        have hK1_0 : 0 ≤ K₁ := by positivity
        have h1 : 0 ≤ 2 * K₁ * (960 : ℝ) ^ 2 * scaleErr X * X := by positivity
        have h2 : 0 ≤ 8 * logRatio h ^ 2 * X := by positivity
        have h3 : 0 ≤ 4 * scaleErr X * X := by positivity
        have heq : (2 * K₁ * (960 : ℝ) ^ 2 + 8) * (logRatio h ^ 2 + scaleErr X) * X -
            ((2 * X) * K₁ * (960 * logRatio h) ^ 2 + 4 * scaleErr X * X) =
            2 * K₁ * (960 : ℝ) ^ 2 * scaleErr X * X + 8 * logRatio h ^ 2 * X + 4 * scaleErr X * X := by ring
        linarith only [h1, h2, h3, heq]

/- ## Section 5: Integral Expansion and Proof of H2 -/

private lemma integral_indicator_Icc_le (X a b : ℝ) (hX : 0 ≤ X) :
    ∫ x in X..(2 * X), (Set.Icc a b).indicator (fun _ => (1 : ℝ)) x ≤ max (b - a) 0 := by
  rw [intervalIntegral.integral_of_le (show X ≤ 2 * X by linarith)]
  rw [MeasureTheory.setIntegral_indicator measurableSet_Icc]
  rw [MeasureTheory.setIntegral_const, smul_eq_mul, mul_one]
  by_cases hab : a ≤ b
  · have hfin : volume (Set.Icc a b) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hle : volume.real (Set.Ioc X (2 * X) ∩ Set.Icc a b) ≤ volume.real (Set.Icc a b) :=
      MeasureTheory.measureReal_mono Set.inter_subset_right hfin
    have hvol : volume.real (Set.Icc a b) = b - a := by
      rw [Measure.real, Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]
    rw [hvol] at hle
    exact hle.trans (le_max_left _ _)
  · push Not at hab
    have hemp : Set.Icc a b = ∅ := Set.Icc_eq_empty_of_lt hab
    simp [hemp]

private lemma integral_indicator_Icc_eq_zero_of_lt (X a b : ℝ) (hab : b < a) :
    ∫ x in X..(2 * X), (Set.Icc a b).indicator (fun _ => (1 : ℝ)) x = 0 := by
  have hemp : Set.Icc a b = ∅ := Set.Icc_eq_empty_of_lt hab
  simp [hemp]

private lemma intervalIntegrable_indicator_Icc (X a b : ℝ) (hX : 0 ≤ X) :
    IntervalIntegrable ((Set.Icc a b).indicator (fun _ => (1 : ℝ))) volume X (2 * X) := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (show X ≤ 2 * X by linarith)]
  exact (integrableOn_const (hs := measure_Ioc_lt_top.ne)).indicator measurableSet_Icc

private lemma bad_integral_le_diag_off (X h : ℝ) (hXp : 0 < X) (hp : 0 < h)
    (bad : ℕ → ℝ) (hbad_01 : ∀ n : ℕ, 0 ≤ bad n ∧ bad n ≤ 1)
    (hbad_sq : ∀ n : ℕ, bad n * bad n = bad n) :
    let I : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X + h⌋₊
    (1 / X) * ∫ x in X..(2 * X), (countAvg h bad x) ^ 2 ≤
      (1 / (h * X)) * (∑ m ∈ I, bad m) +
      (2 / (h * X)) * ∑ d ∈ Icc 1 ⌊h⌋₊, ∑ m ∈ I, bad m * bad (m + d) := by
  intro I
  have hpt_eq : ∀ x ∈ Set.Icc X (2 * X),
      (countAvg h bad x) ^ 2 =
        (1 / h ^ 2) * ∑ m ∈ I, ∑ n ∈ I,
          (bad m * bad n) *
            (Set.Icc (max ((m : ℝ) - h) ((n : ℝ) - h)) (min (m : ℝ) (n : ℝ))).indicator (fun _ => (1 : ℝ)) x := by
    intro x hx
    have hwin_eq : ∑ n ∈ window x h, bad n =
        ∑ n ∈ I, (Set.Icc ((n : ℝ) - h) (n : ℝ)).indicator (fun _ => bad n) x := by
      have hsub : window x h ⊆ I := by
        intro n hn
        simp only [window, I, mem_Icc] at hn ⊢
        exact ⟨(Nat.ceil_mono hx.1).trans hn.1, hn.2.trans (Nat.floor_mono (by linarith [hx.2]))⟩
      rw [← sum_subset hsub]
      · refine sum_congr rfl fun n hn => ?_
        simp only [window, mem_Icc] at hn
        have hx1 : x ≤ (n : ℝ) := (Nat.le_ceil x).trans (by exact_mod_cast hn.1)
        have hx2 : (n : ℝ) ≤ x + h := (by exact_mod_cast hn.2 : (n : ℝ) ≤ ⌊x + h⌋₊).trans
          (Nat.floor_le (by linarith [hx.1]))
        have hmem : x ∈ Set.Icc ((n : ℝ) - h) (n : ℝ) := ⟨by linarith, hx1⟩
        simp [Set.indicator_of_mem hmem]
      · intro n hnI hnw
        have hnot : x ∉ Set.Icc ((n : ℝ) - h) (n : ℝ) := by
          intro hmem
          apply hnw
          simp only [window, mem_Icc]
          exact ⟨Nat.ceil_le.mpr hmem.2, (Nat.le_floor_iff (by linarith [hx.1])).mpr (by linarith [hmem.1])⟩
        simp [Set.indicator_of_notMem hnot]
    rw [countAvg, hwin_eq, div_pow, div_eq_mul_inv, mul_comm, ← one_div]
    congr 1
    rw [sq, sum_mul]
    refine sum_congr rfl fun m _ => ?_
    rw [mul_sum]
    refine sum_congr rfl fun n _ => ?_
    have hinter : Set.Icc ((m : ℝ) - h) (m : ℝ) ∩ Set.Icc ((n : ℝ) - h) (n : ℝ) =
        Set.Icc (max ((m : ℝ) - h) ((n : ℝ) - h)) (min (m : ℝ) (n : ℝ)) := Set.Icc_inter_Icc
    by_cases hm : x ∈ Set.Icc ((m : ℝ) - h) (m : ℝ) <;>
    by_cases hn : x ∈ Set.Icc ((n : ℝ) - h) (n : ℝ)
    · have hmn : x ∈ Set.Icc (max ((m : ℝ) - h) ((n : ℝ) - h)) (min (m : ℝ) (n : ℝ)) := by
        rw [← hinter]; exact ⟨hm, hn⟩
      simp [Set.indicator_of_mem hm, Set.indicator_of_mem hn, Set.indicator_of_mem hmn]
    · have hmn : x ∉ Set.Icc (max ((m : ℝ) - h) ((n : ℝ) - h)) (min (m : ℝ) (n : ℝ)) := by
        rw [← hinter]; exact fun h => hn h.2
      simp [Set.indicator_of_mem hm, Set.indicator_of_notMem hn, Set.indicator_of_notMem hmn]
    · have hmn : x ∉ Set.Icc (max ((m : ℝ) - h) ((n : ℝ) - h)) (min (m : ℝ) (n : ℝ)) := by
        rw [← hinter]; exact fun h => hm h.1
      simp [Set.indicator_of_notMem hm, Set.indicator_of_mem hn, Set.indicator_of_notMem hmn]
    · have hmn : x ∉ Set.Icc (max ((m : ℝ) - h) ((n : ℝ) - h)) (min (m : ℝ) (n : ℝ)) := by
        rw [← hinter]; exact fun h => hm h.1
      simp [Set.indicator_of_notMem hm, Set.indicator_of_notMem hn, Set.indicator_of_notMem hmn]
  have hint_eq : ∫ x in X..(2 * X), (countAvg h bad x) ^ 2 =
      (1 / h ^ 2) * ∑ m ∈ I, ∑ n ∈ I,
        (bad m * bad n) *
          ∫ x in X..(2 * X),
            (Set.Icc (max ((m : ℝ) - h) ((n : ℝ) - h)) (min (m : ℝ) (n : ℝ))).indicator (fun _ => (1 : ℝ)) x := by
    have hcongr : ∫ x in X..(2 * X), (countAvg h bad x) ^ 2 =
        ∫ x in X..(2 * X), (1 / h ^ 2) * ∑ m ∈ I, ∑ n ∈ I,
          (bad m * bad n) *
            (Set.Icc (max ((m : ℝ) - h) ((n : ℝ) - h)) (min (m : ℝ) (n : ℝ))).indicator (fun _ => (1 : ℝ)) x := by
      refine intervalIntegral.integral_congr fun x hx => ?_
      rw [Set.uIcc_of_le (show X ≤ 2 * X by linarith)] at hx
      exact hpt_eq x hx
    rw [hcongr, intervalIntegral.integral_const_mul]
    congr 1
    rw [intervalIntegral.integral_finsetSum]
    · refine sum_congr rfl fun m _ => ?_
      rw [intervalIntegral.integral_finsetSum]
      · refine sum_congr rfl fun n _ => ?_
        rw [intervalIntegral.integral_const_mul]
      · intro n _
        exact (intervalIntegrable_indicator_Icc X _ _ hXp.le).const_mul _
    · intro m _
      induction I using Finset.induction_on with
      | empty => simp only [sum_empty]; exact intervalIntegrable_const
      | insert a s ha ih =>
        simp_rw [sum_insert ha]
        exact ((intervalIntegrable_indicator_Icc X _ _ hXp.le).const_mul _).add ih
  have hpair_int : ∀ m ∈ I, ∀ n ∈ I,
      (bad m * bad n) *
        ∫ x in X..(2 * X),
          (Set.Icc (max ((m : ℝ) - h) ((n : ℝ) - h)) (min (m : ℝ) (n : ℝ))).indicator (fun _ => (1 : ℝ)) x ≤
      if (m ≤ n ∧ n ≤ m + ⌊h⌋₊) ∨ (n ≤ m ∧ m ≤ n + ⌊h⌋₊) then (bad m * bad n) * h else 0 := by
    intro m _ n _
    split_ifs with hcond
    · refine mul_le_mul_of_nonneg_left ?_ (mul_nonneg (hbad_01 m).1 (hbad_01 n).1)
      refine (integral_indicator_Icc_le X _ _ hXp.le).trans ?_
      rw [max_le_iff]
      refine ⟨?_, hp.le⟩
      have h1 : min (m : ℝ) (n : ℝ) ≤ (m : ℝ) := min_le_left _ _
      have h2 : (m : ℝ) - h ≤ max ((m : ℝ) - h) ((n : ℝ) - h) := le_max_left _ _
      linarith
    · have hlt : min (m : ℝ) (n : ℝ) < max ((m : ℝ) - h) ((n : ℝ) - h) := by
        have hfl : h < (⌊h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one h
        rcases le_or_gt m n with hmn | hnm
        · have hbig : m + ⌊h⌋₊ + 1 ≤ n := by omega
          have hbigR : (m : ℝ) + (⌊h⌋₊ : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast hbig
          have h1 : min (m : ℝ) (n : ℝ) ≤ (m : ℝ) := min_le_left _ _
          have h2 : (n : ℝ) - h ≤ max ((m : ℝ) - h) ((n : ℝ) - h) := le_max_right _ _
          linarith
        · have hbig : n + ⌊h⌋₊ + 1 ≤ m := by omega
          have hbigR : (n : ℝ) + (⌊h⌋₊ : ℝ) + 1 ≤ (m : ℝ) := by exact_mod_cast hbig
          have h1 : min (m : ℝ) (n : ℝ) ≤ (n : ℝ) := min_le_right _ _
          have h2 : (m : ℝ) - h ≤ max ((m : ℝ) - h) ((n : ℝ) - h) := le_max_left _ _
          linarith
      rw [integral_indicator_Icc_eq_zero_of_lt X _ _ hlt, mul_zero]
  have hsplit_mn : ∑ m ∈ I, ∑ n ∈ I,
      (if (m ≤ n ∧ n ≤ m + ⌊h⌋₊) ∨ (n ≤ m ∧ m ≤ n + ⌊h⌋₊) then (bad m * bad n) * h else 0) ≤
      h * ((∑ m ∈ I, bad m) + 2 * ∑ d ∈ Icc 1 ⌊h⌋₊, ∑ m ∈ I, bad m * bad (m + d)) := by
    have hdiag_off : ∀ m ∈ I, ∀ n ∈ I,
        (if (m ≤ n ∧ n ≤ m + ⌊h⌋₊) ∨ (n ≤ m ∧ m ≤ n + ⌊h⌋₊) then bad m * bad n else 0) ≤
        (if m = n then bad m else 0) +
        (if m < n ∧ n ≤ m + ⌊h⌋₊ then bad m * bad n else 0) +
        (if n < m ∧ m ≤ n + ⌊h⌋₊ then bad n * bad m else 0) := by
      intro m _ n _
      rcases lt_trichotomy m n with hlt | rfl | hgt
      · have hne : m ≠ n := hlt.ne
        have h1 : ¬ (n < m ∧ m ≤ n + ⌊h⌋₊) := by omega
        have h2 : ¬ (n ≤ m ∧ m ≤ n + ⌊h⌋₊) := by omega
        by_cases hc : n ≤ m + ⌊h⌋₊
        · simp [hne, hlt, h1, hc, hlt.le]
        · simp [hne, hlt, h1, h2, hc]
      · simp [hbad_sq m]
      · have hne : m ≠ n := hgt.ne'
        have h1 : ¬ (m < n ∧ n ≤ m + ⌊h⌋₊) := by omega
        have h2 : ¬ (m ≤ n ∧ n ≤ m + ⌊h⌋₊) := by omega
        by_cases hc : m ≤ n + ⌊h⌋₊
        · simp [hne, hgt, h1, h2, hc, hgt.le, mul_comm]
        · simp [hne, hgt, h1, h2, hc]
    have hfact : ∑ m ∈ I, ∑ n ∈ I,
        (if (m ≤ n ∧ n ≤ m + ⌊h⌋₊) ∨ (n ≤ m ∧ m ≤ n + ⌊h⌋₊) then (bad m * bad n) * h else 0) =
        h * ∑ m ∈ I, ∑ n ∈ I,
          (if (m ≤ n ∧ n ≤ m + ⌊h⌋₊) ∨ (n ≤ m ∧ m ≤ n + ⌊h⌋₊) then bad m * bad n else 0) := by
      rw [mul_sum]; refine sum_congr rfl fun m _ => ?_
      rw [mul_sum]; refine sum_congr rfl fun n _ => ?_
      split_ifs <;> ring
    rw [hfact]
    refine mul_le_mul_of_nonneg_left ?_ hp.le
    have hsum_le := sum_le_sum fun m hm => sum_le_sum fun n hn => hdiag_off m hm n hn
    simp only [sum_add_distrib] at hsum_le
    have hdiag_eq : ∑ m ∈ I, ∑ n ∈ I, (if m = n then bad m else 0) = ∑ m ∈ I, bad m := by
      refine sum_congr rfl fun m hm => ?_
      rw [sum_ite_eq I m (fun _ => bad m), if_pos hm]
    have hsym : ∑ m ∈ I, ∑ n ∈ I, (if n < m ∧ m ≤ n + ⌊h⌋₊ then bad n * bad m else 0) =
        ∑ m ∈ I, ∑ n ∈ I, (if m < n ∧ n ≤ m + ⌊h⌋₊ then bad m * bad n else 0) := by
      rw [sum_comm]
    have hoff_le : ∑ m ∈ I, ∑ n ∈ I, (if m < n ∧ n ≤ m + ⌊h⌋₊ then bad m * bad n else 0) ≤
        ∑ d ∈ Icc 1 ⌊h⌋₊, ∑ m ∈ I, bad m * bad (m + d) := by
      conv_rhs => rw [sum_comm]
      refine sum_le_sum fun m _ => ?_
      have h1 : ∑ n ∈ I, (if m < n ∧ n ≤ m + ⌊h⌋₊ then bad m * bad n else 0) ≤
          ∑ n ∈ Icc (m + 1) (m + ⌊h⌋₊), bad m * bad n := by
        rw [← sum_filter]
        refine sum_le_sum_of_subset_of_nonneg ?_ fun n _ _ => mul_nonneg (hbad_01 m).1 (hbad_01 n).1
        intro n hn
        simp only [mem_filter, mem_Icc] at hn ⊢
        omega
      refine h1.trans (le_of_eq ?_)
      refine sum_nbij (fun n => n - m) ?_ ?_ ?_ ?_
      · intro n hn; simp only [mem_Icc] at hn ⊢; omega
      · intro n₁ hn₁ n₂ hn₂ heq; simp only [mem_coe, mem_Icc] at hn₁ hn₂; dsimp only at heq; omega
      · intro d hd; simp only [mem_coe, mem_Icc] at hd
        refine ⟨m + d, by simp only [mem_coe, mem_Icc]; omega, by dsimp only; omega⟩
      · intro n hn; simp only [mem_Icc] at hn; rw [Nat.add_sub_of_le (by omega)]
    linarith [hsum_le, hdiag_eq, hsym, hoff_le]
  rw [hint_eq]
  have h1 := sum_le_sum fun m hm => sum_le_sum fun n hn => hpair_int m hm n hn
  have h2 := h1.trans hsplit_mn
  have h3 := mul_le_mul_of_nonneg_left h2 (show 0 ≤ (1 / X) * (1 / h ^ 2) by positivity)
  calc (1 / X) * ((1 / h ^ 2) * ∑ m ∈ I, ∑ n ∈ I,
          (bad m * bad n) *
            ∫ x in X..(2 * X),
              (Set.Icc (max ((m : ℝ) - h) ((n : ℝ) - h)) (min (m : ℝ) (n : ℝ))).indicator (fun _ => (1 : ℝ)) x)
      = ((1 / X) * (1 / h ^ 2)) * ∑ m ∈ I, ∑ n ∈ I,
          (bad m * bad n) *
            ∫ x in X..(2 * X),
              (Set.Icc (max ((m : ℝ) - h) ((n : ℝ) - h)) (min (m : ℝ) (n : ℝ))).indicator (fun _ => (1 : ℝ)) x := by
        ring
    _ ≤ ((1 / X) * (1 / h ^ 2)) *
          (h * ((∑ m ∈ I, bad m) + 2 * ∑ d ∈ Icc 1 ⌊h⌋₊, ∑ m ∈ I, bad m * bad (m + d))) := h3
    _ = (1 / (h * X)) * (∑ m ∈ I, bad m) +
        (2 / (h * X)) * ∑ d ∈ Icc 1 ⌊h⌋₊, ∑ m ∈ I, bad m * bad (m + d) := by
        field_simp [hp.ne', hXp.ne']

private lemma bad_second_moment_bound :
    ∃ C_bad X₂ : ℝ, 0 < C_bad ∧ 10 ≤ X₂ ∧ ∀ X h : ℝ,
      X₂ ≤ X → 10 ≤ h → (Real.log h ^ (480 : ℕ)) ^ 2 < h →
      h ≤ Real.exp (Real.sqrt (Real.log X)) →
      (1 / X) * ∫ x in X..(2 * X), (countAvg h (fun n => 1 - weight X h n) x) ^ 2 ≤
        C_bad * (logRatio h ^ 2 + scaleErr X) := by
  obtain ⟨C_pair, X_pair, hCp, hXp10, hpair⟩ := shifted_pair_sieve
  obtain ⟨C_sieve, X_sieve, hCs, hsieve⟩ := SieveDev.h3_proof
  obtain ⟨X_asymp, hX_asymp⟩ := SieveDev.eventually_X_all
  let K_inv := 1 / Real.log (Real.log 10)
  have hKinv : 0 < K_inv := one_div_pos.mpr log_log_ten_pos
  refine ⟨C_sieve * 960 * K_inv + 2 * C_pair + 12,
    max (max X_pair X_sieve) (max X_asymp 10), by positivity,
    (le_max_right _ _).trans (le_max_right _ _),
    fun X h hX hh hPsq hhCap => ?_⟩
  have hX_pair : X_pair ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX_sieve : X_sieve ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX_asymp' : X_asymp ≤ X := ((le_max_left _ _).trans (le_max_right _ _)).trans hX
  have hX10 : 10 ≤ X := ((le_max_right _ _).trans (le_max_right _ _)).trans hX
  have hXp : 0 < X := by linarith
  have hp : 0 < h := by linarith
  obtain ⟨hlogX2, _, _, hB_le_Xdiv⟩ := hX_asymp X hX_asymp'
  have h_div_X : h / X ≤ scaleErr X := by
    have h1 : h ≤ X / Real.log X := hhCap.trans hB_le_Xdiv
    have h2 : h / X ≤ 1 / Real.log X := by
      rw [div_le_div_iff₀ hXp (by linarith)]
      have := (le_div_iff₀ (by linarith : 0 < Real.log X)).mp h1
      linarith
    exact h2.trans (inv_log_le_scaleErr X (by linarith))
  have h1_div_X : 1 / X ≤ scaleErr X := by
    have h1 : 1 / X ≤ h / X := div_le_div_of_nonneg_right (by linarith) hXp.le
    exact h1.trans h_div_X
  let bad : ℕ → ℝ := fun n => 1 - weight X h n
  have hbad_01 : ∀ n : ℕ, 0 ≤ bad n ∧ bad n ≤ 1 := fun n => by
    by_cases hn : typical X h n <;> simp [bad, weight, hn]
  have hbad_sq : ∀ n : ℕ, bad n * bad n = bad n := fun n => by
    by_cases hn : typical X h n <;> simp [bad, weight, hn]
  let I : Finset ℕ := Finset.Icc ⌈X⌉₊ ⌊2 * X + h⌋₊
  have hint_le : (1 / X) * ∫ x in X..(2 * X), (countAvg h bad x) ^ 2 ≤
      (1 / (h * X)) * (∑ m ∈ I, bad m) +
      (2 / (h * X)) * ∑ d ∈ Icc 1 ⌊h⌋₊, ∑ m ∈ I, bad m * bad (m + d) :=
    bad_integral_le_diag_off X h hXp hp bad hbad_01 hbad_sq
  -- Define S and relate `bad` to `m ∉ S` plus boundary terms `m > ⌊2*X⌋₊` or `m + d > ⌊2*X⌋₊`.
  let S : Set ℕ := {n | ∀ j : ℕ, 1 ≤ j → upper h j ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ lower h j ≤ p ∧ (p : ℝ) ≤ upper h j}
  have hbad_eq_miss : ∀ m : ℕ, ⌈X⌉₊ ≤ m → m ≤ ⌊2 * X⌋₊ →
      bad m = Sᶜ.indicator (fun _ => (1 : ℝ)) m := by
    intro m hm1 hm2
    have hlo : X ≤ (m : ℝ) := (Nat.le_ceil X).trans (by exact_mod_cast hm1)
    have hup : (m : ℝ) ≤ 2 * X := (by exact_mod_cast hm2 : (m : ℝ) ≤ ⌊2 * X⌋₊).trans
      (Nat.floor_le (by positivity))
    have htyp : typical X h m ↔ m ∈ S := by simp only [typical, hlo, hup, true_and]; rfl
    by_cases hmS : m ∈ S <;> simp [bad, weight, htyp, hmS]
  have hceil_pos : 1 ≤ ⌈X⌉₊ := by
    exact_mod_cast (show (1 : ℝ) ≤ (⌈X⌉₊ : ℝ) from (show (1 : ℝ) ≤ X by linarith).trans (Nat.le_ceil _))
  -- Diagonal bound via H3 sieve (`hsieve`)
  have hdiag_bound : (1 / (h * X)) * (∑ m ∈ I, bad m) ≤
      (C_sieve * 960 * K_inv) * logRatio h ^ 2 + 2 * scaleErr X := by
    have hlog2 : 2 < Real.log h := (Real.lt_log_iff_exp_lt hp).2 (hexp2_lt_ten.trans_le hh)
    set P₁ := Real.log h ^ (480 : ℕ) with hP₁
    have hP10 : 10 < P₁ := by
      have hpow : (2 : ℝ) ^ 480 ≤ P₁ := pow_le_pow_left₀ (by norm_num) hlog2.le _
      have h4 : (2 : ℝ) ^ (4 : ℕ) ≤ 2 ^ (480 : ℕ) := pow_le_pow_right₀ (by norm_num) (by norm_num)
      exact (by norm_num : (10 : ℝ) < 2 ^ (4 : ℕ)).trans_le (h4.trans hpow)
    have hPh : P₁ < h := by nlinarith
    have hsqrt : Real.sqrt (2 * X) ≤ X := Real.sqrt_le_iff.2 ⟨hXp.le, by nlinarith⟩
    have hS1 := hsieve (2 * X) X P₁ h (hX_sieve.trans (by linarith)) hsqrt (by linarith) hP10 hPh hhCap
    change (∑ n ∈ Icc 1 ⌊2 * X⌋₊, Sᶜ.indicator (fun _ => (1 : ℝ)) n) ≤ _ at hS1
    have hlogP1 : Real.log P₁ = 480 * Real.log (Real.log h) := by simp [P₁, Real.log_pow]
    have hS1' : ∑ n ∈ Icc 1 ⌊2 * X⌋₊, Sᶜ.indicator (fun _ => (1 : ℝ)) n ≤
        C_sieve * 960 * logRatio h * X := by
      refine hS1.trans (le_of_eq ?_)
      rw [hlogP1]; unfold logRatio; ring
    have hsplitI : ∑ m ∈ I, bad m =
        (∑ m ∈ I.filter (· ≤ ⌊2 * X⌋₊), bad m) + (∑ m ∈ I.filter (fun m => ¬ m ≤ ⌊2 * X⌋₊), bad m) :=
      (sum_filter_add_sum_filter_not I (· ≤ ⌊2 * X⌋₊) bad).symm
    have hpart1 : ∑ m ∈ I.filter (· ≤ ⌊2 * X⌋₊), bad m ≤ C_sieve * 960 * logRatio h * X := by
      have hsub1 : I.filter (· ≤ ⌊2 * X⌋₊) ⊆ Icc 1 ⌊2 * X⌋₊ := by
        intro m hm; simp only [I, mem_filter, mem_Icc] at hm ⊢; omega
      calc ∑ m ∈ I.filter (· ≤ ⌊2 * X⌋₊), bad m
          = ∑ m ∈ I.filter (· ≤ ⌊2 * X⌋₊), Sᶜ.indicator (fun _ => (1 : ℝ)) m :=
            sum_congr rfl fun m hm => hbad_eq_miss m (mem_Icc.mp (mem_filter.mp hm).1).1 (mem_filter.mp hm).2
        _ ≤ ∑ m ∈ Icc 1 ⌊2 * X⌋₊, Sᶜ.indicator (fun _ => (1 : ℝ)) m :=
            sum_le_sum_of_subset_of_nonneg hsub1 fun _ _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _
        _ ≤ C_sieve * 960 * logRatio h * X := hS1'
    have hpart2 : ∑ m ∈ I.filter (fun m => ¬ m ≤ ⌊2 * X⌋₊), bad m ≤ h + 1 := by
      have hsub2 : I.filter (fun m => ¬ m ≤ ⌊2 * X⌋₊) ⊆ Ioc ⌊2 * X⌋₊ ⌊2 * X + h⌋₊ := by
        intro m hm; simp only [I, mem_filter, mem_Icc, mem_Ioc] at hm ⊢; omega
      have hcard2 : (Ioc ⌊2 * X⌋₊ ⌊2 * X + h⌋₊).card ≤ ⌊h⌋₊ + 1 := by
        rw [Nat.card_Ioc]
        have hfl1 : (⌊2 * X + h⌋₊ : ℝ) ≤ 2 * X + h := Nat.floor_le (by positivity)
        have hfl2 : 2 * X < (⌊2 * X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * X)
        have hfl3 : h < (⌊h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one h
        have hlt : (⌊2 * X + h⌋₊ : ℝ) < (⌊2 * X⌋₊ : ℝ) + (⌊h⌋₊ : ℝ) + 2 := by linarith
        have hnat : ⌊2 * X + h⌋₊ < ⌊2 * X⌋₊ + ⌊h⌋₊ + 2 := by exact_mod_cast hlt
        omega
      calc ∑ m ∈ I.filter (fun m => ¬ m ≤ ⌊2 * X⌋₊), bad m
          ≤ ∑ _m ∈ I.filter (fun m => ¬ m ≤ ⌊2 * X⌋₊), (1 : ℝ) := sum_le_sum fun m _ => (hbad_01 m).2
        _ = ((I.filter (fun m => ¬ m ≤ ⌊2 * X⌋₊)).card : ℝ) := by simp
        _ ≤ ((Ioc ⌊2 * X⌋₊ ⌊2 * X + h⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub2
        _ ≤ ((⌊h⌋₊ + 1 : ℕ) : ℝ) := by exact_mod_cast hcard2
        _ ≤ h + 1 := by push_cast; linarith [Nat.floor_le hp.le]
    have hinv_h : 1 / h ≤ K_inv * logRatio h := by
      have hr : 1 / h ≤ logRatio h / Real.log (Real.log 10) := inv_le_logRatio h hh
      simpa [K_inv, div_eq_mul_inv, mul_comm] using hr
    have hlr_nn : 0 ≤ logRatio h := div_nonneg (Real.log_nonneg (by linarith only [hlog2])) (by linarith only [hlog2])
    calc (1 / (h * X)) * (∑ m ∈ I, bad m)
        ≤ (1 / (h * X)) * (C_sieve * 960 * logRatio h * X + (h + 1)) := by
          gcongr; linarith only [hsplitI, hpart1, hpart2]
      _ = C_sieve * 960 * (1 / h) * logRatio h + (h + 1) / (h * X) := by
          field_simp [hp.ne', hXp.ne']
      _ ≤ C_sieve * 960 * (K_inv * logRatio h) * logRatio h + 2 * (1 / X) := by
          have h1 : C_sieve * 960 * (1 / h) * logRatio h ≤ C_sieve * 960 * (K_inv * logRatio h) * logRatio h := by
            have hc_nn : 0 ≤ C_sieve * 960 * logRatio h := by positivity
            have := mul_le_mul_of_nonneg_left hinv_h hc_nn
            linarith only [this]
          have h2 : (h + 1) / (h * X) ≤ 2 * (1 / X) := by
            rw [mul_one_div, div_le_div_iff₀ (mul_pos hp hXp) hXp]
            nlinarith only [hh, hXp]
          linarith only [h1, h2]
      _ ≤ (C_sieve * 960 * K_inv) * logRatio h ^ 2 + 2 * scaleErr X := by
          have : C_sieve * 960 * (K_inv * logRatio h) * logRatio h =
              (C_sieve * 960 * K_inv) * logRatio h ^ 2 := by ring
          linarith only [this, h1_div_X]
  -- Off-diagonal bound via `shifted_pair_sieve`
  have hoff_bound : (2 / (h * X)) * ∑ d ∈ Icc 1 ⌊h⌋₊, ∑ m ∈ I, bad m * bad (m + d) ≤
      2 * C_pair * (logRatio h ^ 2 + scaleErr X) + 10 * scaleErr X := by
    have hper_d : ∀ d ∈ Icc 1 ⌊h⌋₊,
        ∑ m ∈ I, bad m * bad (m + d) ≤
          C_pair * (logRatio h ^ 2 + scaleErr X) * X + (2 * h + 2) := by
      intro d hd
      have hd1 : 1 ≤ d := (mem_Icc.mp hd).1
      have hdh : (d : ℝ) ≤ h := (by exact_mod_cast (mem_Icc.mp hd).2 : (d : ℝ) ≤ ⌊h⌋₊).trans
        (Nat.floor_le hp.le)
      have hsplit_d : ∑ m ∈ I, bad m * bad (m + d) =
          (∑ m ∈ I.filter (fun m => m + d ≤ ⌊2 * X⌋₊), bad m * bad (m + d)) +
          (∑ m ∈ I.filter (fun m => ¬ m + d ≤ ⌊2 * X⌋₊), bad m * bad (m + d)) :=
        (sum_filter_add_sum_filter_not I (fun m => m + d ≤ ⌊2 * X⌋₊) (fun m => bad m * bad (m + d))).symm
      have hp1 : ∑ m ∈ I.filter (fun m => m + d ≤ ⌊2 * X⌋₊), bad m * bad (m + d) ≤
          C_pair * (logRatio h ^ 2 + scaleErr X) * X := by
        have hsub1 : (I.filter (fun m => m + d ≤ ⌊2 * X⌋₊)).filter (fun m => m ∉ S ∧ m + d ∉ S) ⊆
            (Icc 1 ⌊2 * X⌋₊).filter (fun m => m ∉ S ∧ m + d ∉ S) := by
          intro m hm; simp only [I, mem_filter, mem_Icc] at hm ⊢
          exact ⟨⟨by omega, by omega⟩, hm.2⟩
        have heq1 : ∑ m ∈ I.filter (fun m => m + d ≤ ⌊2 * X⌋₊), bad m * bad (m + d) =
            (((I.filter (fun m => m + d ≤ ⌊2 * X⌋₊)).filter (fun m => m ∉ S ∧ m + d ∉ S)).card : ℝ) := by
          rw [Finset.card_filter, Nat.cast_sum]
          refine sum_congr rfl fun m hm => ?_
          have hmI := (mem_filter.mp hm).1
          have hmd := (mem_filter.mp hm).2
          have hm1 : ⌈X⌉₊ ≤ m := (mem_Icc.mp hmI).1
          have hb1 := hbad_eq_miss m hm1 (by omega)
          have hb2 := hbad_eq_miss (m + d) (by omega) hmd
          rw [hb1, hb2]
          by_cases c1 : m ∈ S <;> by_cases c2 : m + d ∈ S <;> simp [c1, c2]
        rw [heq1]
        have hle := (by exact_mod_cast card_le_card hsub1 :
          (((I.filter (fun m => m + d ≤ ⌊2 * X⌋₊)).filter (fun m => m ∉ S ∧ m + d ∉ S)).card : ℝ) ≤
          (((Icc 1 ⌊2 * X⌋₊).filter (fun m => m ∉ S ∧ m + d ∉ S)).card : ℝ))
        exact hle.trans (hpair X h hX_pair hh hPsq hhCap d hd1 hdh)
      have hp2 : ∑ m ∈ I.filter (fun m => ¬ m + d ≤ ⌊2 * X⌋₊), bad m * bad (m + d) ≤ 2 * h + 2 := by
        have hsub2 : I.filter (fun m => ¬ m + d ≤ ⌊2 * X⌋₊) ⊆
            Ioc (⌊2 * X⌋₊ - d) ⌊2 * X + h⌋₊ := by
          intro m hm; simp only [I, mem_filter, mem_Icc, mem_Ioc] at hm ⊢; omega
        have hcard2 : (Ioc (⌊2 * X⌋₊ - d) ⌊2 * X + h⌋₊).card ≤ 2 * ⌊h⌋₊ + 2 := by
          rw [Nat.card_Ioc]
          have hdle : d ≤ ⌊h⌋₊ := (mem_Icc.mp hd).2
          have hfl1 : (⌊2 * X + h⌋₊ : ℝ) ≤ 2 * X + h := Nat.floor_le (by positivity)
          have hfl2 : 2 * X < (⌊2 * X⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one (2 * X)
          have hfl3 : h < (⌊h⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one h
          have hlt : (⌊2 * X + h⌋₊ : ℝ) < (⌊2 * X⌋₊ : ℝ) + (⌊h⌋₊ : ℝ) + 2 := by linarith
          have hnat : ⌊2 * X + h⌋₊ < ⌊2 * X⌋₊ + ⌊h⌋₊ + 2 := by exact_mod_cast hlt
          omega
        calc ∑ m ∈ I.filter (fun m => ¬ m + d ≤ ⌊2 * X⌋₊), bad m * bad (m + d)
            ≤ ∑ _m ∈ I.filter (fun m => ¬ m + d ≤ ⌊2 * X⌋₊), (1 : ℝ) :=
              sum_le_sum fun m _ => by
                have h1 := hbad_01 m; have h2 := hbad_01 (m + d); nlinarith
          _ = ((I.filter (fun m => ¬ m + d ≤ ⌊2 * X⌋₊)).card : ℝ) := by simp
          _ ≤ ((Ioc (⌊2 * X⌋₊ - d) ⌊2 * X + h⌋₊).card : ℝ) := by exact_mod_cast card_le_card hsub2
          _ ≤ ((2 * ⌊h⌋₊ + 2 : ℕ) : ℝ) := by exact_mod_cast hcard2
          _ ≤ 2 * h + 2 := by push_cast; linarith [Nat.floor_le hp.le]
      linarith [hsplit_d, hp1, hp2]
    have hsum_d : ∑ d ∈ Icc 1 ⌊h⌋₊, ∑ m ∈ I, bad m * bad (m + d) ≤
        h * (C_pair * (logRatio h ^ 2 + scaleErr X) * X + (2 * h + 2)) := by
      calc ∑ d ∈ Icc 1 ⌊h⌋₊, ∑ m ∈ I, bad m * bad (m + d)
          ≤ ∑ _d ∈ Icc 1 ⌊h⌋₊, (C_pair * (logRatio h ^ 2 + scaleErr X) * X + (2 * h + 2)) :=
            sum_le_sum hper_d
        _ = ((Icc 1 ⌊h⌋₊).card : ℝ) * (C_pair * (logRatio h ^ 2 + scaleErr X) * X + (2 * h + 2)) := by
            rw [sum_const, nsmul_eq_mul]
        _ = (⌊h⌋₊ : ℝ) * (C_pair * (logRatio h ^ 2 + scaleErr X) * X + (2 * h + 2)) := by simp
        _ ≤ h * (C_pair * (logRatio h ^ 2 + scaleErr X) * X + (2 * h + 2)) := by
            have hs0 : 0 ≤ scaleErr X := by unfold scaleErr; positivity
            exact mul_le_mul_of_nonneg_right (Nat.floor_le hp.le) (by positivity)
    calc (2 / (h * X)) * ∑ d ∈ Icc 1 ⌊h⌋₊, ∑ m ∈ I, bad m * bad (m + d)
        ≤ (2 / (h * X)) * (h * (C_pair * (logRatio h ^ 2 + scaleErr X) * X + (2 * h + 2))) :=
          mul_le_mul_of_nonneg_left hsum_d (by positivity)
      _ = 2 * C_pair * (logRatio h ^ 2 + scaleErr X) + (4 * (h / X) + 4 * (1 / X)) := by
          field_simp [hp.ne', hXp.ne']; ring
      _ ≤ 2 * C_pair * (logRatio h ^ 2 + scaleErr X) + 10 * scaleErr X := by
          have hs0 : 0 ≤ scaleErr X := by unfold scaleErr; positivity
          linarith only [h_div_X, h1_div_X, hs0]
  have hs0 : 0 ≤ scaleErr X := by unfold scaleErr; positivity
  have hr0 : 0 ≤ logRatio h ^ 2 := sq_nonneg _
  have h1 : 0 ≤ C_sieve * 960 * K_inv * scaleErr X := by positivity
  change (1 / X) * ∫ x in X..(2 * X), (countAvg h bad x) ^ 2 ≤ _
  linarith only [hint_le, hdiag_bound, hoff_bound, h1, hs0, hr0]

private theorem variance_bound : H2 := by
  obtain ⟨D, hD, X_dens, hDens⟩ := density_bound
  obtain ⟨C_bad, X_bad, hCb, hXb10, hBad⟩ := bad_second_moment_bound
  let K_round := 1 / (Real.log (Real.log 10)) ^ 2
  have hKr : 0 < K_round := by dsimp [K_round]; have := log_log_ten_pos; positivity
  refine ⟨max (4 * (960 : ℝ) ^ 2) (3 * (K_round + D ^ 2 + C_bad)), by positivity,
    max (max X_dens X_bad) 10, ?_⟩
  intro X h hX hh hhCap
  change (1 / X) * ∫ x in X..(2 * X), (countAvg h (weight X h) x - density X h) ^ 2 ≤
    max (4 * (960 : ℝ) ^ 2) (3 * (K_round + D ^ 2 + C_bad)) * (logRatio h ^ 2 + scaleErr X)
  have hX_dens : X_dens ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX_bad : X_bad ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hX10 : 10 ≤ X := (le_max_right _ _).trans hX
  have hXp : 0 < X := by linarith
  have hp : 0 < h := by linarith
  have hlog2 : 2 < Real.log h := (Real.lt_log_iff_exp_lt hp).2 (hexp2_lt_ten.trans_le hh)
  have hlogX2 : 2 < Real.log X := (Real.lt_log_iff_exp_lt hXp).2 (hexp2_lt_ten.trans_le hX10)
  have hscale_nn : 0 ≤ scaleErr X := by unfold scaleErr; positivity
  have hratio_nn : 0 ≤ logRatio h := div_nonneg (Real.log_nonneg (by linarith)) (by linarith)
  have hw_int : IntervalIntegrable (fun x => (countAvg h (weight X h) x - density X h) ^ 2) volume X (2 * X) :=
    integrable_window X h hXp.le (fun a => ((∑ n ∈ Finset.Icc a.1 a.2, weight X h n) / h - density X h) ^ 2)
  by_cases hPsq : (Real.log h ^ (480 : ℕ)) ^ 2 < h
  · -- Large h: decompose `countAvg h weight x - density X h = (countAvg h 1 x - 1) + (1 - density X h) - countAvg h bad x`
    let bad : ℕ → ℝ := fun n => 1 - weight X h n
    have hdens_val := hDens X h hX_dens hh hhCap
    change |1 - density X h| ≤ D * logRatio h at hdens_val
    have hdsq : (1 - density X h) ^ 2 ≤ D ^ 2 * logRatio h ^ 2 := by
      simpa only [sq_abs, mul_pow] using pow_le_pow_left₀ (abs_nonneg _) hdens_val 2
    have hround_sq : (1 / h) ^ 2 ≤ K_round * logRatio h ^ 2 := by
      calc (1 / h) ^ 2 ≤ (logRatio h / Real.log (Real.log 10)) ^ 2 :=
            pow_le_pow_left₀ (by positivity) (inv_le_logRatio h hh) 2
        _ = K_round * logRatio h ^ 2 := by dsimp [K_round]; ring
    have hpt : ∀ x ∈ Set.Icc X (2 * X),
        (countAvg h (weight X h) x - density X h) ^ 2 ≤
          3 * ((1 / h) ^ 2 + (1 - density X h) ^ 2 + (countAvg h bad x) ^ 2) := by
      intro x hx
      have hdecomp : countAvg h (weight X h) x - density X h =
          (countAvg h (fun _ => 1) x - 1) + (1 - density X h) - countAvg h bad x := by
        simp only [countAvg, bad, sum_sub_distrib]; ring
      rw [hdecomp]
      have hquad : ∀ a b c : ℝ, (a + b - c) ^ 2 ≤ 3 * (a ^ 2 + b ^ 2 + c ^ 2) := by
        intro a b c; nlinarith [sq_nonneg (a - b), sq_nonneg (a + c), sq_nonneg (b + c)]
      have hr : (countAvg h (fun _ => 1) x - 1) ^ 2 ≤ (1 / h) ^ 2 := by
        have hround : |countAvg h (fun _ => 1) x - 1| ≤ 1 / h := rounding x h (hXp.le.trans hx.1) hh
        simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hround 2
      have h1 := hquad (countAvg h (fun _ => 1) x - 1) (1 - density X h) (countAvg h bad x)
      linarith
    have hbad_int : IntervalIntegrable (fun x => (countAvg h bad x) ^ 2) volume X (2 * X) :=
      integrable_window X h hXp.le (fun a => ((∑ n ∈ Finset.Icc a.1 a.2, bad n) / h) ^ 2)
    have hrhs_int : IntervalIntegrable
        (fun x => 3 * ((1 / h) ^ 2 + (1 - density X h) ^ 2 + (countAvg h bad x) ^ 2)) volume X (2 * X) :=
      (intervalIntegrable_const.add hbad_int).const_mul 3
    have hint := intervalIntegral.integral_mono_on (show X ≤ 2 * X by linarith) hw_int hrhs_int hpt
    rw [intervalIntegral.integral_const_mul, intervalIntegral.integral_add intervalIntegrable_const hbad_int,
      intervalIntegral.integral_const, show 2 * X - X = X by ring, smul_eq_mul] at hint
    have hscale := mul_le_mul_of_nonneg_left hint (show 0 ≤ 1 / X by positivity)
    have hone : (1 / X) * (X * ((1 / h) ^ 2 + (1 - density X h) ^ 2)) =
        (1 / h) ^ 2 + (1 - density X h) ^ 2 := by field_simp [hXp.ne']
    have hbad_est := hBad X h hX_bad hh hPsq hhCap
    have hB_ge : 3 * (K_round + D ^ 2 + C_bad) ≤
        max (4 * (960 : ℝ) ^ 2) (3 * (K_round + D ^ 2 + C_bad)) := le_max_right _ _
    have hstep1 : (1 / X) * ∫ x in X..(2 * X), (countAvg h (weight X h) x - density X h) ^ 2 ≤
        3 * ((1 / h) ^ 2 + (1 - density X h) ^ 2 +
          (1 / X) * ∫ x in X..(2 * X), (countAvg h bad x) ^ 2) := by
      have hlin : (1 / X) * (3 * (X * ((1 / h) ^ 2 + (1 - density X h) ^ 2) +
          ∫ x in X..(2 * X), (countAvg h bad x) ^ 2)) =
          3 * ((1 / h) ^ 2 + (1 - density X h) ^ 2 +
            (1 / X) * ∫ x in X..(2 * X), (countAvg h bad x) ^ 2) := by
        field_simp [hXp.ne']
      linarith
    have hstep2 : 3 * ((1 / h) ^ 2 + (1 - density X h) ^ 2 +
        (1 / X) * ∫ x in X..(2 * X), (countAvg h bad x) ^ 2) ≤
        3 * (K_round + D ^ 2 + C_bad) * (logRatio h ^ 2 + scaleErr X) := by
      nlinarith [hround_sq, hdsq, hbad_est, hscale_nn, hKr, sq_nonneg D]
    exact (hstep1.trans hstep2).trans
      (mul_le_mul_of_nonneg_right hB_ge (by positivity))
  · -- Small h: `h ≤ (log h)^960`, so `1 / 960 ≤ logRatio h`, while integrand ≤ 4 trivially.
    have hle : h ≤ (Real.log h ^ (480 : ℕ)) ^ 2 := le_of_not_gt hPsq
    have hsmall : 1 ≤ 960 * logRatio h := by
      have h1 := Real.log_le_log hp hle
      rw [Real.log_pow, Real.log_pow] at h1
      unfold logRatio
      rw [← mul_div_assoc, one_le_div (by linarith : 0 < Real.log h)]
      push_cast at h1; linarith
    have hpt4 : ∀ x ∈ Set.Icc X (2 * X),
        (countAvg h (weight X h) x - density X h) ^ 2 ≤ 4 := by
      intro x hx
      have h01 : ∀ n : ℕ, 0 ≤ weight X h n ∧ weight X h n ≤ 1 := fun n => by
        by_cases hn : typical X h n <;> simp [weight, hn]
      have hca_nn : 0 ≤ countAvg h (weight X h) x :=
        div_nonneg (sum_nonneg fun n _ => (h01 n).1) hp.le
      have hca_le : countAvg h (weight X h) x ≤ 2 := by
        have h1 : countAvg h (weight X h) x ≤ countAvg h (fun _ => 1) x :=
          div_le_div_of_nonneg_right (sum_le_sum fun n _ => (h01 n).2) hp.le
        have hround : |countAvg h (fun _ => 1) x - 1| ≤ 1 / h := rounding x h (hXp.le.trans hx.1) hh
        have h2 := (abs_le.mp hround).2
        have h3 : 1 / h ≤ 1 := (div_le_iff₀ hp).2 (by linarith)
        linarith only [h1, h2, h3]
      have hde_nn : 0 ≤ density X h :=
        div_nonneg (sum_nonneg fun n _ => (h01 n).1) hXp.le
      have hde_le : density X h ≤ 2 := by
        have h1 : density X h ≤ countAvg X (fun _ => 1) X :=
          div_le_div_of_nonneg_right (sum_le_sum fun n _ => (h01 n).2) hXp.le
        have hround : |countAvg X (fun _ => 1) X - 1| ≤ 1 / X := rounding X X hXp.le hX10
        have h2 := (abs_le.mp hround).2
        have h3 : 1 / X ≤ 1 := (div_le_iff₀ hXp).2 (by linarith)
        linarith only [h1, h2, h3]
      nlinarith
    have hint := intervalIntegral.integral_mono_on (show X ≤ 2 * X by linarith)
      hw_int intervalIntegrable_const hpt4
    rw [intervalIntegral.integral_const, show 2 * X - X = X by ring, smul_eq_mul] at hint
    have hscale := mul_le_mul_of_nonneg_left hint (show 0 ≤ 1 / X by positivity)
    have hone : (1 / X) * (X * 4) = 4 := by field_simp [hXp.ne']
    rw [hone] at hscale
    have hB_ge : 4 * (960 : ℝ) ^ 2 ≤
        max (4 * (960 : ℝ) ^ 2) (3 * (K_round + D ^ 2 + C_bad)) := le_max_left _ _
    have h4le : (4 : ℝ) ≤ 4 * (960 : ℝ) ^ 2 * logRatio h ^ 2 := by
      have hsq : (1 : ℝ) ≤ (960 * logRatio h) ^ 2 := by nlinarith
      nlinarith
    exact hscale.trans (h4le.trans (by
      have : 4 * (960 : ℝ) ^ 2 * logRatio h ^ 2 ≤ 4 * (960 : ℝ) ^ 2 * (logRatio h ^ 2 + scaleErr X) := by
        nlinarith [hscale_nn]
      exact this.trans (mul_le_mul_of_nonneg_right hB_ge (by positivity))))

end

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2

theorem OMA.solution :
    OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1.H2 :=
  OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R3_H1_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2.variance_bound
