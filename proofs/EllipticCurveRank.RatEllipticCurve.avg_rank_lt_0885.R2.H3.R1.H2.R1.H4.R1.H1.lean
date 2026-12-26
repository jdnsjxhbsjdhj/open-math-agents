import OMAReductions.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt
import Mathlib.NumberTheory.Chebyshev
import Mathlib.Tactic

-- Credit: @bigdegenenergy

namespace OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H1

open Finset ArithmeticFunction
open scoped Classical

private def chi3 (n : ℕ) : ℝ :=
  if n % 3 = 1 then 1 else if n % 3 = 2 then -1 else 0

private lemma chi3_mul (a b : ℕ) : chi3 (a * b) = chi3 a * chi3 b := by
  unfold chi3
  have hm : (a * b) % 3 = (a % 3 * (b % 3)) % 3 := Nat.mul_mod a b 3
  have ha : a % 3 < 3 := Nat.mod_lt a (by decide)
  have hb : b % 3 < 3 := Nat.mod_lt b (by decide)
  rw [hm]
  interval_cases (a % 3) <;> interval_cases (b % 3) <;> norm_num

private lemma abs_chi3_le_one (n : ℕ) : |chi3 n| ≤ 1 := by
  unfold chi3
  split_ifs <;> norm_num

private noncomputable def S3 (N : ℕ) : ℝ :=
  ∑ m ∈ Finset.Icc 1 N, chi3 m / (m : ℝ)

private lemma S3_mul_three (M : ℕ) :
    S3 (3 * M) = ∑ k ∈ Finset.range M, (1 / ((3 * k + 1 : ℕ) : ℝ) - 1 / ((3 * k + 2 : ℕ) : ℝ)) := by
  induction M with
  | zero => simp [S3]
  | succ m ih =>
    unfold S3
    have hIcc : Finset.Icc 1 (3 * (m + 1)) =
        insert (3 * m + 3) (insert (3 * m + 2) (insert (3 * m + 1) (Finset.Icc 1 (3 * m)))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
      Finset.sum_insert (by simp)]
    change chi3 (3 * m + 3) / ((3 * m + 3 : ℕ) : ℝ) +
        (chi3 (3 * m + 2) / ((3 * m + 2 : ℕ) : ℝ) +
          (chi3 (3 * m + 1) / ((3 * m + 1 : ℕ) : ℝ) + S3 (3 * m))) = _
    rw [ih, Finset.sum_range_succ]
    have h1 : chi3 (3 * m + 1) = 1 := by unfold chi3; simp [show (3 * m + 1) % 3 = 1 by omega]
    have h2 : chi3 (3 * m + 2) = -1 := by unfold chi3; simp [show (3 * m + 2) % 3 = 2 by omega]
    have h3 : chi3 (3 * m + 3) = 0 := by unfold chi3; simp [show (3 * m + 3) % 3 = 0 by omega]
    rw [h1, h2, h3]
    ring

private lemma S3_mul_three_diff_le {M K : ℕ} (hMK : M ≤ K) :
    0 ≤ S3 (3 * K) - S3 (3 * M) ∧ S3 (3 * K) - S3 (3 * M) ≤ 1 / ((3 * M + 1 : ℕ) : ℝ) := by
  rw [S3_mul_three K, S3_mul_three M]
  have hsplit :
      (∑ k ∈ Finset.range K, (1 / ((3 * k + 1 : ℕ) : ℝ) - 1 / ((3 * k + 2 : ℕ) : ℝ))) -
      (∑ k ∈ Finset.range M, (1 / ((3 * k + 1 : ℕ) : ℝ) - 1 / ((3 * k + 2 : ℕ) : ℝ))) =
      ∑ k ∈ Finset.Ico M K, (1 / ((3 * k + 1 : ℕ) : ℝ) - 1 / ((3 * k + 2 : ℕ) : ℝ)) := by
    have hunion : Finset.range M ∪ Finset.Ico M K = Finset.range K := by
      ext k; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range M) (Finset.Ico M K) := by
      rw [Finset.disjoint_left]; intro k hk1 hk2
      rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
    rw [← hunion, Finset.sum_union hdisj]
    ring
  rw [hsplit]
  constructor
  · refine Finset.sum_nonneg fun k _ => ?_
    have hle : ((3 * k + 1 : ℕ) : ℝ) ≤ ((3 * k + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 3 * k + 1 ≤ 3 * k + 2)
    have hpos : (0 : ℝ) < ((3 * k + 1 : ℕ) : ℝ) := by positivity
    have := one_div_le_one_div_of_le hpos hle
    linarith
  · have hle_tele :
        (∑ k ∈ Finset.Ico M K, (1 / ((3 * k + 1 : ℕ) : ℝ) - 1 / ((3 * k + 2 : ℕ) : ℝ))) ≤
        ∑ k ∈ Finset.Ico M K, (1 / ((3 * k + 1 : ℕ) : ℝ) - 1 / ((3 * (k + 1) + 1 : ℕ) : ℝ)) := by
      refine Finset.sum_le_sum fun k _ => ?_
      have hpos : (0 : ℝ) < ((3 * k + 2 : ℕ) : ℝ) := by positivity
      have hle : ((3 * k + 2 : ℕ) : ℝ) ≤ ((3 * (k + 1) + 1 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 * k + 2 ≤ 3 * (k + 1) + 1)
      have := one_div_le_one_div_of_le hpos hle
      linarith
    have htele :
        (∑ k ∈ Finset.Ico M K, (1 / ((3 * k + 1 : ℕ) : ℝ) - 1 / ((3 * (k + 1) + 1 : ℕ) : ℝ))) =
          1 / ((3 * M + 1 : ℕ) : ℝ) - 1 / ((3 * K + 1 : ℕ) : ℝ) := by
      have hgen : ∀ K' : ℕ, M ≤ K' →
          (∑ k ∈ Finset.Ico M K', (1 / ((3 * k + 1 : ℕ) : ℝ) - 1 / ((3 * (k + 1) + 1 : ℕ) : ℝ))) =
            1 / ((3 * M + 1 : ℕ) : ℝ) - 1 / ((3 * K' + 1 : ℕ) : ℝ) := by
        intro K' hMK'
        induction K' with
        | zero =>
          have hM0 : M = 0 := by omega
          subst hM0
          simp
        | succ k ih =>
          rcases eq_or_lt_of_le hMK' with rfl | hlt
          · simp
          · have hIco : Finset.Ico M (k + 1) = insert k (Finset.Ico M k) := by
              ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
            rw [hIco, Finset.sum_insert (by simp), ih (by omega)]
            ring
      exact hgen K hMK
    have hposK : 0 ≤ 1 / ((3 * K + 1 : ℕ) : ℝ) := by positivity
    linarith

private lemma S3_three_X_ge_half {X : ℕ} (hX : 1 ≤ X) : (1 / 2 : ℝ) ≤ S3 (3 * X) := by
  have h1 := (S3_mul_three_diff_le hX).1
  have hS3 : S3 (3 * 1) = 1 / 2 := by
    rw [S3_mul_three]
    norm_num
  linarith

private lemma abs_S3_sub_S3_three_X_le {N X : ℕ} (hN : 1 ≤ N) (hNX : N ≤ 3 * X) :
    |S3 N - S3 (3 * X)| ≤ 3 / (N : ℝ) := by
  set M : ℕ := N / 3
  have hMX : M ≤ X := by omega
  have hrem : N = 3 * M ∨ N = 3 * M + 1 ∨ N = 3 * M + 2 := by omega
  have hNM : S3 (3 * M) ≤ S3 N ∧ S3 N ≤ S3 (3 * M) + 1 / ((3 * M + 1 : ℕ) : ℝ) := by
    rcases hrem with h0 | h1 | h2
    · rw [h0]
      exact ⟨le_rfl, by linarith [show (0 : ℝ) ≤ 1 / ((3 * M + 1 : ℕ) : ℝ) by positivity]⟩
    · rw [h1]
      have hIcc : Finset.Icc 1 (3 * M + 1) = insert (3 * M + 1) (Finset.Icc 1 (3 * M)) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hstep : S3 (3 * M + 1) = S3 (3 * M) + 1 / ((3 * M + 1 : ℕ) : ℝ) := by
        unfold S3
        rw [hIcc, Finset.sum_insert (by simp)]
        have hc : chi3 (3 * M + 1) = 1 := by unfold chi3; simp [show (3 * M + 1) % 3 = 1 by omega]
        rw [hc]; ring
      rw [hstep]
      exact ⟨by linarith [show (0 : ℝ) ≤ 1 / ((3 * M + 1 : ℕ) : ℝ) by positivity], le_rfl⟩
    · rw [h2]
      have hIcc : Finset.Icc 1 (3 * M + 2) =
          insert (3 * M + 2) (insert (3 * M + 1) (Finset.Icc 1 (3 * M))) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hstep : S3 (3 * M + 2) =
          S3 (3 * M) + 1 / ((3 * M + 1 : ℕ) : ℝ) - 1 / ((3 * M + 2 : ℕ) : ℝ) := by
        unfold S3
        rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
        have hc1 : chi3 (3 * M + 1) = 1 := by unfold chi3; simp [show (3 * M + 1) % 3 = 1 by omega]
        have hc2 : chi3 (3 * M + 2) = -1 := by unfold chi3; simp [show (3 * M + 2) % 3 = 2 by omega]
        rw [hc1, hc2]; ring
      rw [hstep]
      have hpos1 : (0 : ℝ) < ((3 * M + 1 : ℕ) : ℝ) := by positivity
      have hpos2 : (0 : ℝ) < ((3 * M + 2 : ℕ) : ℝ) := by positivity
      have hle : ((3 * M + 1 : ℕ) : ℝ) ≤ ((3 * M + 2 : ℕ) : ℝ) := by
        exact_mod_cast (by omega : 3 * M + 1 ≤ 3 * M + 2)
      have hdiv := one_div_le_one_div_of_le hpos1 hle
      exact ⟨by linarith, by linarith [one_div_pos.mpr hpos2]⟩
  have hdiff := S3_mul_three_diff_le hMX
  have habs : |S3 N - S3 (3 * X)| ≤ 1 / ((3 * M + 1 : ℕ) : ℝ) := by
    rw [abs_le]
    constructor <;> linarith [hNM.1, hNM.2, hdiff.1, hdiff.2]
  have hN_le : (N : ℝ) ≤ 3 * ((3 * M + 1 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : N ≤ 3 * (3 * M + 1))
  have h1le3 : 1 / ((3 * M + 1 : ℕ) : ℝ) ≤ 3 / (N : ℝ) := by
    have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
    have hMpos : (0 : ℝ) < ((3 * M + 1 : ℕ) : ℝ) := by positivity
    rw [div_le_div_iff₀ hMpos hNpos]
    linarith
  exact habs.trans h1le3

private lemma log_div_antitone {n m : ℕ} (hn : 3 ≤ n) (hnm : n ≤ m) :
    Real.log (m : ℝ) / (m : ℝ) ≤ Real.log (n : ℝ) / (n : ℝ) := by
  have hstep : ∀ k : ℕ, 3 ≤ k →
      Real.log ((k + 1 : ℕ) : ℝ) / ((k + 1 : ℕ) : ℝ) ≤ Real.log (k : ℝ) / (k : ℝ) := by
    intro k hk
    have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
    have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
    rw [div_le_div_iff₀ hk1_pos hk_pos]
    have h1 : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 :=
      Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
    rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
    have h2 : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
      have hmul := mul_le_mul_of_nonneg_left h1 hk_pos.le
      have hsimp : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
        push_cast
        field_simp [hk_pos.ne']
        ring
      linarith
    have hlogk : 1 ≤ Real.log (k : ℝ) := by
      have he3 : Real.exp 1 ≤ (k : ℝ) := by
        have he := Real.exp_one_lt_d9
        have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
        linarith
      have := Real.log_le_log (Real.exp_pos 1) he3
      rwa [Real.log_exp] at this
    push_cast at h2 ⊢
    nlinarith
  induction m with
  | zero => omega
  | succ k ih =>
    rcases eq_or_lt_of_le hnm with rfl | hlt
    · exact le_rfl
    · exact (hstep k (by omega)).trans (ih (by omega))

private noncomputable def T3 (X : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 X, chi3 n * Real.log (n : ℝ) / (n : ℝ)

private lemma abs_T3_le (X : ℕ) : |T3 X| ≤ 3 := by
  set f : ℕ → ℝ := fun n => Real.log (n : ℝ) / (n : ℝ)
  have hf_le1 : ∀ n : ℕ, 1 ≤ n → 0 ≤ f n ∧ f n ≤ 1 := by
    intro n hn
    have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hn_ge1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
    constructor
    · exact div_nonneg (Real.log_nonneg hn_ge1) hn_pos.le
    · rw [div_le_one hn_pos]
      linarith [Real.log_le_sub_one_of_pos hn_pos]
  have hmul3 : ∀ M : ℕ, |T3 (3 * M)| ≤ 2 := by
    intro M
    rcases Nat.eq_zero_or_pos M with rfl | hM
    · simp [T3]
    · have hsum_M :
          T3 (3 * M) = -(Real.log 2 / 2) +
            ∑ k ∈ Finset.Ico 1 M, (f (3 * k + 1) - f (3 * k + 2)) := by
        have hgen : ∀ M' : ℕ, 1 ≤ M' →
            T3 (3 * M') = -(Real.log 2 / 2) +
              ∑ k ∈ Finset.Ico 1 M', (f (3 * k + 1) - f (3 * k + 2)) := by
          intro M' hM'
          induction M' with
          | zero => omega
          | succ m ih =>
            rcases Nat.eq_zero_or_pos m with rfl | hm
            · unfold T3
              have hIcc : Finset.Icc 1 3 = {1, 2, 3} := by decide
              rw [hIcc]
              simp [chi3, Real.log_one]
              ring
            · have hIcc : Finset.Icc 1 (3 * (m + 1)) =
                  insert (3 * m + 3) (insert (3 * m + 2) (insert (3 * m + 1) (Finset.Icc 1 (3 * m)))) := by
                ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
              unfold T3
              rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp),
                Finset.sum_insert (by simp)]
              change chi3 (3 * m + 3) * Real.log ((3 * m + 3 : ℕ) : ℝ) / ((3 * m + 3 : ℕ) : ℝ) +
                  (chi3 (3 * m + 2) * Real.log ((3 * m + 2 : ℕ) : ℝ) / ((3 * m + 2 : ℕ) : ℝ) +
                    (chi3 (3 * m + 1) * Real.log ((3 * m + 1 : ℕ) : ℝ) / ((3 * m + 1 : ℕ) : ℝ) +
                      T3 (3 * m))) = _
              rw [ih hm]
              have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
                ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
              rw [hIco, Finset.sum_insert (by simp)]
              have h1 : chi3 (3 * m + 1) = 1 := by unfold chi3; simp [show (3 * m + 1) % 3 = 1 by omega]
              have h2 : chi3 (3 * m + 2) = -1 := by unfold chi3; simp [show (3 * m + 2) % 3 = 2 by omega]
              have h3 : chi3 (3 * m + 3) = 0 := by unfold chi3; simp [show (3 * m + 3) % 3 = 0 by omega]
              rw [h1, h2, h3]
              dsimp only [f]
              ring
        exact hgen M hM
      rw [hsum_M]
      have htail_nn : 0 ≤ ∑ k ∈ Finset.Ico 1 M, (f (3 * k + 1) - f (3 * k + 2)) := by
        refine Finset.sum_nonneg fun k hk => ?_
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hanti := log_div_antitone (by omega : 3 ≤ 3 * k + 1) (by omega : 3 * k + 1 ≤ 3 * k + 2)
        dsimp only [f]
        linarith
      have htail_ub : (∑ k ∈ Finset.Ico 1 M, (f (3 * k + 1) - f (3 * k + 2))) ≤ 1 := by
        have h1 :
            (∑ k ∈ Finset.Ico 1 M, (f (3 * k + 1) - f (3 * k + 2))) ≤
            ∑ k ∈ Finset.Ico 1 M, (f (3 * k + 1) - f (3 * (k + 1) + 1)) := by
          refine Finset.sum_le_sum fun k hk => ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hanti := log_div_antitone (by omega : 3 ≤ 3 * k + 2) (by omega : 3 * k + 2 ≤ 3 * (k + 1) + 1)
          dsimp only [f]
          linarith
        have htele :
            (∑ k ∈ Finset.Ico 1 M, (f (3 * k + 1) - f (3 * (k + 1) + 1))) = f 4 - f (3 * M + 1) := by
          have hgen : ∀ M' : ℕ, 1 ≤ M' →
              (∑ k ∈ Finset.Ico 1 M', (f (3 * k + 1) - f (3 * (k + 1) + 1))) = f 4 - f (3 * M' + 1) := by
            intro M' hM'
            induction M' with
            | zero => omega
            | succ m ih =>
              rcases Nat.eq_zero_or_pos m with rfl | hm
              · simp
              · have hIco : Finset.Ico 1 (m + 1) = insert m (Finset.Ico 1 m) := by
                  ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
                rw [hIco, Finset.sum_insert (by simp), ih hm]
                ring
          exact hgen M hM
        have hf4 := (hf_le1 4 (by decide)).2
        have hfM := (hf_le1 (3 * M + 1) (by omega)).1
        linarith
      have hlog2_nn : 0 ≤ Real.log 2 / 2 := div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num)
      have hlog2_ub : Real.log 2 / 2 ≤ 1 := by
        have := Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)
        linarith
      rw [abs_le]
      constructor <;> linarith
  set M : ℕ := X / 3
  have hrem : X = 3 * M ∨ X = 3 * M + 1 ∨ X = 3 * M + 2 := by omega
  have hM2 := hmul3 M
  rcases hrem with h0 | h1 | h2
  · rw [h0]; linarith
  · rw [h1]
    have hIcc : Finset.Icc 1 (3 * M + 1) = insert (3 * M + 1) (Finset.Icc 1 (3 * M)) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep : T3 (3 * M + 1) = T3 (3 * M) + f (3 * M + 1) := by
      unfold T3
      rw [hIcc, Finset.sum_insert (by simp)]
      have hc : chi3 (3 * M + 1) = 1 := by unfold chi3; simp [show (3 * M + 1) % 3 = 1 by omega]
      rw [hc]; dsimp only [f]; ring
    rw [hstep]
    have hf := hf_le1 (3 * M + 1) (by omega)
    rw [abs_le] at hM2 ⊢
    constructor <;> linarith
  · rw [h2]
    have hIcc : Finset.Icc 1 (3 * M + 2) =
        insert (3 * M + 2) (insert (3 * M + 1) (Finset.Icc 1 (3 * M))) := by
      ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hstep : T3 (3 * M + 2) = T3 (3 * M) + f (3 * M + 1) - f (3 * M + 2) := by
      unfold T3
      rw [hIcc, Finset.sum_insert (by simp), Finset.sum_insert (by simp)]
      have hc1 : chi3 (3 * M + 1) = 1 := by unfold chi3; simp [show (3 * M + 1) % 3 = 1 by omega]
      have hc2 : chi3 (3 * M + 2) = -1 := by unfold chi3; simp [show (3 * M + 2) % 3 = 2 by omega]
      rw [hc1, hc2]; dsimp only [f]; ring
    rw [hstep]
    have hf1 := hf_le1 (3 * M + 1) (by omega)
    have hf2 := hf_le1 (3 * M + 2) (by omega)
    rw [abs_le] at hM2 ⊢
    constructor <;> linarith

private lemma sum_divisors_swap (X : ℕ) (g : ℕ → ℕ → ℝ) :
    (∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, g d (n / d)) =
      ∑ d ∈ Finset.Icc 1 X, ∑ m ∈ Finset.Icc 1 (X / d), g d m := by
  rw [Finset.sum_sigma', Finset.sum_sigma']
  refine Finset.sum_nbij'
    (fun p => ⟨p.2, p.1 / p.2⟩)
    (fun q => ⟨q.1 * q.2, q.1⟩)
    ?_ ?_ ?_ ?_ ?_
  · rintro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp ⊢
    rcases hp with ⟨⟨hn1, hnX⟩, ⟨hdn, hn0⟩⟩
    have hd_pos : 1 ≤ d := Nat.pos_of_dvd_of_pos hdn (by omega)
    have hd_le : d ≤ n := Nat.le_of_dvd (by omega) hdn
    have hm_pos : 1 ≤ n / d := Nat.div_pos hd_le (by omega)
    have hm_le : n / d ≤ X / d := Nat.div_le_div_right hnX
    exact ⟨⟨hd_pos, by omega⟩, ⟨hm_pos, hm_le⟩⟩
  · rintro ⟨d, m⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hq ⊢
    rcases hq with ⟨⟨hd1, hdX⟩, ⟨hm1, hmX⟩⟩
    have hdm_pos : 1 ≤ d * m := Nat.mul_pos (by omega) (by omega)
    have hdm_le : d * m ≤ X := by
      calc d * m ≤ d * (X / d) := Nat.mul_le_mul_left d hmX
        _ ≤ X := Nat.mul_div_le X d
    exact ⟨⟨hdm_pos, hdm_le⟩, ⟨dvd_mul_right d m, Nat.mul_ne_zero (by omega) (by omega)⟩⟩
  · rintro ⟨n, d⟩ hp
    simp only [Finset.mem_sigma, Finset.mem_Icc, Nat.mem_divisors] at hp
    rcases hp with ⟨⟨hn1, _⟩, ⟨hdn, _⟩⟩
    ext
    · exact Nat.mul_div_cancel' hdn
    · rfl
  · rintro ⟨d, m⟩ hq
    simp only [Finset.mem_sigma, Finset.mem_Icc] at hq
    rcases hq with ⟨⟨hd1, _⟩, _⟩
    exact Sigma.ext rfl (heq_of_eq (Nat.mul_div_cancel_left m (by omega : 0 < d)))
  · rintro ⟨n, d⟩ _
    rfl

private lemma T3_eq_sum_S3 (X : ℕ) :
    T3 X = ∑ d ∈ Finset.Icc 1 X, (chi3 d * Λ d / (d : ℝ)) * S3 (X / d) := by
  have h1 : T3 X = ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors,
      (chi3 d * Λ d / (d : ℝ)) * (chi3 (n / d) / ((n / d : ℕ) : ℝ)) := by
    unfold T3
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn1 : 1 ≤ n := (Finset.mem_Icc.mp hn).1
    rw [← ArithmeticFunction.vonMangoldt_sum (n := n), Finset.mul_sum, Finset.sum_div]
    refine Finset.sum_congr rfl fun d hd => ?_
    have hdn : d ∣ n := (Nat.mem_divisors.mp hd).1
    have hmul : d * (n / d) = n := Nat.mul_div_cancel' hdn
    have hchi : chi3 n = chi3 d * chi3 (n / d) := by
      conv_lhs => rw [← hmul]
      exact chi3_mul d (n / d)
    have hcast : (n : ℝ) = (d : ℝ) * ((n / d : ℕ) : ℝ) := by exact_mod_cast hmul.symm
    rw [hchi, hcast]
    ring
  rw [h1, sum_divisors_swap X (fun d m => (chi3 d * Λ d / (d : ℝ)) * (chi3 m / (m : ℝ)))]
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [← Finset.mul_sum]
  rfl

private lemma abs_sum_chi3_vonMangoldt_div_le (X : ℕ) :
    |∑ d ∈ Finset.Icc 1 X, chi3 d * Λ d / (d : ℝ)| ≤ 80 := by
  rcases Nat.eq_zero_or_pos X with rfl | hX
  · simp
  · have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast hX
    set L : ℝ := S3 (3 * X)
    have hL : (1 / 2 : ℝ) ≤ L := S3_three_X_ge_half hX
    have herr :
        |T3 X - L * (∑ d ∈ Finset.Icc 1 X, chi3 d * Λ d / (d : ℝ))| ≤ 36 := by
      rw [T3_eq_sum_S3 X, Finset.mul_sum, ← Finset.sum_sub_distrib]
      have hle1 :
          |∑ d ∈ Finset.Icc 1 X, ((chi3 d * Λ d / (d : ℝ)) * S3 (X / d) -
              L * (chi3 d * Λ d / (d : ℝ)))| ≤
          ∑ d ∈ Finset.Icc 1 X, |(chi3 d * Λ d / (d : ℝ)) * (S3 (X / d) - L)| := by
        calc |∑ d ∈ Finset.Icc 1 X, ((chi3 d * Λ d / (d : ℝ)) * S3 (X / d) -
                L * (chi3 d * Λ d / (d : ℝ)))|
            = |∑ d ∈ Finset.Icc 1 X, (chi3 d * Λ d / (d : ℝ)) * (S3 (X / d) - L)| := by
                congr 1; refine Finset.sum_congr rfl fun d _ => by ring
          _ ≤ ∑ d ∈ Finset.Icc 1 X, |(chi3 d * Λ d / (d : ℝ)) * (S3 (X / d) - L)| :=
                Finset.abs_sum_le_sum_abs _ _
      have hterm : ∀ d ∈ Finset.Icc 1 X,
          |(chi3 d * Λ d / (d : ℝ)) * (S3 (X / d) - L)| ≤ (6 / (X : ℝ)) * Λ d := by
        intro d hd
        obtain ⟨hd1, hdX⟩ := Finset.mem_Icc.mp hd
        have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
        have hq1 : 1 ≤ X / d := Nat.div_pos hdX (by omega)
        have hqX : X / d ≤ 3 * X := by
          have : X / d ≤ X := Nat.div_le_self X d
          omega
        have hSdiff := abs_S3_sub_S3_three_X_le hq1 hqX
        have h2q : X ≤ 2 * (X / d) * d := by
          have hmod := Nat.div_add_mod X d
          have hlt : X % d < d := Nat.mod_lt X (by omega)
          nlinarith
        have h3div : 3 / ((X / d : ℕ) : ℝ) ≤ 6 * (d : ℝ) / (X : ℝ) := by
          have hq_pos : (0 : ℝ) < ((X / d : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < X / d)
          rw [div_le_div_iff₀ hq_pos hXpos]
          have h2qR : (X : ℝ) ≤ 2 * ((X / d : ℕ) : ℝ) * (d : ℝ) := by exact_mod_cast h2q
          linarith
        have hchi : |chi3 d| ≤ 1 := abs_chi3_le_one d
        have hΛ_nn : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
        rw [abs_mul, abs_div, abs_mul, abs_of_nonneg hΛ_nn, abs_of_pos hd_pos]
        have h1 : |chi3 d| * Λ d / (d : ℝ) ≤ Λ d / (d : ℝ) := by
          apply div_le_div_of_nonneg_right _ hd_pos.le
          nlinarith
        have h2 : |S3 (X / d) - L| ≤ 6 * (d : ℝ) / (X : ℝ) := hSdiff.trans h3div
        calc |chi3 d| * Λ d / (d : ℝ) * |S3 (X / d) - L|
            ≤ (Λ d / (d : ℝ)) * (6 * (d : ℝ) / (X : ℝ)) :=
              mul_le_mul h1 h2 (abs_nonneg _) (div_nonneg hΛ_nn hd_pos.le)
          _ = (6 / (X : ℝ)) * Λ d := by field_simp [hd_pos.ne', hXpos.ne']
      have hpsi : (∑ d ∈ Finset.Icc 1 X, Λ d) ≤ 6 * (X : ℝ) := by
        have hpsi_eq : (∑ d ∈ Finset.Icc 1 X, Λ d) = Chebyshev.psi (X : ℝ) := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
          have hIcc0 : Finset.Icc 0 X = insert 0 (Finset.Icc 1 X) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
        rw [hpsi_eq]
        have hcheb := Chebyshev.psi_le_const_mul_self (x := (X : ℝ)) hXpos.le
        have hlog4 : Real.log 4 ≤ 2 := by
          have h1 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
          have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        nlinarith
      calc |∑ d ∈ Finset.Icc 1 X, ((chi3 d * Λ d / (d : ℝ)) * S3 (X / d) -
              L * (chi3 d * Λ d / (d : ℝ)))|
          ≤ ∑ d ∈ Finset.Icc 1 X, |(chi3 d * Λ d / (d : ℝ)) * (S3 (X / d) - L)| := hle1
        _ ≤ ∑ d ∈ Finset.Icc 1 X, (6 / (X : ℝ)) * Λ d := Finset.sum_le_sum hterm
        _ = (6 / (X : ℝ)) * ∑ d ∈ Finset.Icc 1 X, Λ d := (Finset.mul_sum _ _ _).symm
        _ ≤ (6 / (X : ℝ)) * (6 * (X : ℝ)) :=
              mul_le_mul_of_nonneg_left hpsi (by positivity)
        _ = 36 := by field_simp [hXpos.ne']; ring
    have hT3 := abs_T3_le X
    have hLmul : |L * (∑ d ∈ Finset.Icc 1 X, chi3 d * Λ d / (d : ℝ))| ≤ 39 := by
      have htri : |L * (∑ d ∈ Finset.Icc 1 X, chi3 d * Λ d / (d : ℝ))| ≤
          |T3 X| + |T3 X - L * (∑ d ∈ Finset.Icc 1 X, chi3 d * Λ d / (d : ℝ))| := by
        have h1 := abs_sub_le (L * (∑ d ∈ Finset.Icc 1 X, chi3 d * Λ d / (d : ℝ))) (T3 X) 0
        rw [sub_zero, sub_zero, abs_sub_comm] at h1
        linarith
      linarith
    rw [abs_mul, abs_of_pos (by linarith : 0 < L)] at hLmul
    nlinarith [abs_nonneg (∑ d ∈ Finset.Icc 1 X, chi3 d * Λ d / (d : ℝ))]

private lemma sum_log_bounds (X : ℕ) (hX : 1 ≤ X) :
    (X : ℝ) * Real.log (X : ℝ) - (X : ℝ) ≤ (∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ)) ∧
      (∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ)) ≤ (X : ℝ) * Real.log (X : ℝ) := by
  constructor
  · induction X with
    | zero => omega
    | succ k ih =>
      rcases Nat.eq_zero_or_pos k with rfl | hk
      · simp
      · have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp)]
        have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast hk
        have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 0 < k + 1)
        have hdiff : (k : ℝ) * (Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ)) ≤ 1 := by
          have h1 : Real.log (((k + 1 : ℕ) : ℝ) / (k : ℝ)) ≤ ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 :=
            Real.log_le_sub_one_of_pos (div_pos hk1_pos hk_pos)
          rw [Real.log_div hk1_pos.ne' hk_pos.ne'] at h1
          have hmul := mul_le_mul_of_nonneg_left h1 hk_pos.le
          have hsimp : (k : ℝ) * (((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1) = 1 := by
            push_cast; field_simp [hk_pos.ne']; ring
          linarith
        have hih := ih hk
        push_cast at hdiff ⊢
        linarith
  · calc (∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ))
        ≤ ∑ _n ∈ Finset.Icc 1 X, Real.log (X : ℝ) := by
          refine Finset.sum_le_sum fun n hn => ?_
          obtain ⟨hn1, hnX⟩ := Finset.mem_Icc.mp hn
          exact Real.log_le_log (by exact_mod_cast (by omega : 0 < n)) (by exact_mod_cast hnX)
      _ = (X : ℝ) * Real.log (X : ℝ) := by simp

private lemma abs_mertens_first (X : ℕ) (hX : 1 ≤ X) :
    |(∑ d ∈ Finset.Icc 1 X, Λ d / (d : ℝ)) - Real.log (X : ℝ)| ≤ 7 := by
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hswap : (∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ)) =
      ∑ d ∈ Finset.Icc 1 X, Λ d * ((X / d : ℕ) : ℝ) := by
    have h1 : (∑ n ∈ Finset.Icc 1 X, Real.log (n : ℝ)) =
        ∑ n ∈ Finset.Icc 1 X, ∑ d ∈ n.divisors, Λ d := by
      refine Finset.sum_congr rfl fun n _ => (ArithmeticFunction.vonMangoldt_sum (n := n)).symm
    rw [h1, sum_divisors_swap X (fun d _ => Λ d)]
    refine Finset.sum_congr rfl fun d _ => by simp [mul_comm]
  have hdiff :
      0 ≤ (X : ℝ) * (∑ d ∈ Finset.Icc 1 X, Λ d / (d : ℝ)) -
            (∑ d ∈ Finset.Icc 1 X, Λ d * ((X / d : ℕ) : ℝ)) ∧
      (X : ℝ) * (∑ d ∈ Finset.Icc 1 X, Λ d / (d : ℝ)) -
            (∑ d ∈ Finset.Icc 1 X, Λ d * ((X / d : ℕ) : ℝ)) ≤ 6 * (X : ℝ) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
    have hpt : ∀ d ∈ Finset.Icc 1 X,
        0 ≤ (X : ℝ) * (Λ d / (d : ℝ)) - Λ d * ((X / d : ℕ) : ℝ) ∧
        (X : ℝ) * (Λ d / (d : ℝ)) - Λ d * ((X / d : ℕ) : ℝ) ≤ Λ d := by
      intro d hd
      obtain ⟨hd1, _⟩ := Finset.mem_Icc.mp hd
      have hd_pos : (0 : ℝ) < (d : ℝ) := by exact_mod_cast (by omega : 0 < d)
      have hΛ_nn : 0 ≤ Λ d := ArithmeticFunction.vonMangoldt_nonneg
      have hq_le : ((X / d : ℕ) : ℝ) ≤ (X : ℝ) / (d : ℝ) := by
        rw [le_div_iff₀ hd_pos]
        exact_mod_cast Nat.div_mul_le_self X d
      have hq_ge : (X : ℝ) / (d : ℝ) - 1 ≤ ((X / d : ℕ) : ℝ) := by
        have hlt : X < (X / d + 1) * d := by
          have := Nat.div_add_mod X d
          have := Nat.mod_lt X (by omega : 0 < d)
          nlinarith
        have hltR : (X : ℝ) < (((X / d : ℕ) : ℝ) + 1) * (d : ℝ) := by exact_mod_cast hlt
        have hdiv : (X : ℝ) / (d : ℝ) < ((X / d : ℕ) : ℝ) + 1 := (div_lt_iff₀ hd_pos).mpr hltR
        linarith
      have hrew : (X : ℝ) * (Λ d / (d : ℝ)) - Λ d * ((X / d : ℕ) : ℝ) =
          Λ d * ((X : ℝ) / (d : ℝ) - ((X / d : ℕ) : ℝ)) := by ring
      rw [hrew]
      exact ⟨mul_nonneg hΛ_nn (by linarith), by nlinarith⟩
    constructor
    · exact Finset.sum_nonneg fun d hd => (hpt d hd).1
    · have hpsi : (∑ d ∈ Finset.Icc 1 X, Λ d) ≤ 6 * (X : ℝ) := by
        have hpsi_eq : (∑ d ∈ Finset.Icc 1 X, Λ d) = Chebyshev.psi (X : ℝ) := by
          rw [Chebyshev.psi_eq_sum_Icc, Nat.floor_natCast]
          have hIcc0 : Finset.Icc 0 X = insert 0 (Finset.Icc 1 X) := by
            ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc0, Finset.sum_insert (by simp), ArithmeticFunction.map_zero, zero_add]
        rw [hpsi_eq]
        have hcheb := Chebyshev.psi_le_const_mul_self (x := (X : ℝ)) hXpos.le
        have hlog4 : Real.log 4 ≤ 2 := by
          have h1 : Real.log 4 = 2 * Real.log 2 := by
            rw [show (4 : ℝ) = 2 ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
          have h2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
          linarith
        nlinarith
      exact (Finset.sum_le_sum fun d hd => (hpt d hd).2).trans hpsi
  have hlog := sum_log_bounds X hX
  rw [hswap] at hlog
  have hmul : |(X : ℝ) * ((∑ d ∈ Finset.Icc 1 X, Λ d / (d : ℝ)) - Real.log (X : ℝ))| ≤ 7 * (X : ℝ) := by
    rw [mul_sub, abs_le]
    constructor <;> linarith [hdiff.1, hdiff.2, hlog.1, hlog.2]
  rw [abs_mul, abs_of_pos hXpos] at hmul
  nlinarith

private lemma sum_nonprime_vonMangoldt_div_le (X : ℕ) :
    (∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ)) ≤ 8 := by
  set S : Finset ℕ := (Finset.Icc 1 X).filter (fun d => ¬ d.Prime ∧ IsPrimePow d)
  have heq : (∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ)) =
      ∑ d ∈ S, Λ d / (d : ℝ) := by
    refine (Finset.sum_subset ?_ ?_).symm
    · intro d hd
      obtain ⟨h1, h2, _⟩ := Finset.mem_filter.mp hd
      exact Finset.mem_filter.mpr ⟨h1, h2⟩
    · intro d hd hnot
      have hnp : ¬ IsPrimePow d := by
        intro hpp
        apply hnot
        exact Finset.mem_filter.mpr ⟨(Finset.mem_filter.mp hd).1, (Finset.mem_filter.mp hd).2, hpp⟩
      rw [ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp, zero_div]
  rw [heq]
  -- Inject S into (Nat.primesBelow (X + 1)) x (Finset.Icc 2 X)
  have hinj :
      (∑ d ∈ S, Λ d / (d : ℝ)) ≤
      ∑ p ∈ Nat.primesBelow (X + 1), ∑ k ∈ Finset.Icc 2 (X + 2), Real.log (p : ℝ) / ((p : ℝ) ^ k) := by
    rw [← Finset.sum_product']
    set T : Finset (ℕ × ℕ) := (Nat.primesBelow (X + 1)) ×ˢ (Finset.Icc 2 (X + 2))
    let φ : ℕ → ℕ × ℕ := fun d => (d.minFac, d.factorization d.minFac)
    have hmin_pow : ∀ {p k : ℕ}, p.Prime → 0 < k → (p ^ k).minFac = p := by
      intro p k hp hk
      have hne1 : p ^ k ≠ 1 := by
        have h2 : 2 ≤ p ^ k := le_trans hp.two_le (Nat.le_self_pow hk.ne' p)
        omega
      have hpr : (p ^ k).minFac.Prime := Nat.minFac_prime hne1
      have hdvd : (p ^ k).minFac ∣ p := hpr.dvd_of_dvd_pow (Nat.minFac_dvd (p ^ k))
      exact ((hp.dvd_iff_eq hpr.ne_one).mp hdvd).symm
    have hmaps : ∀ d ∈ S, φ d ∈ T := by
      intro d hd
      obtain ⟨hIcc, hnp, hpp⟩ := Finset.mem_filter.mp hd
      obtain ⟨hd1, hdX⟩ := Finset.mem_Icc.mp hIcc
      rw [isPrimePow_nat_iff] at hpp
      rcases hpp with ⟨p, k, hp, hkpos, hpk⟩
      have hmin : d.minFac = p := by rw [← hpk]; exact hmin_pow hp hkpos
      have hfac : d.factorization p = k := by
        rw [← hpk, Nat.Prime.factorization_pow hp]
        simp
      have hk2 : 2 ≤ k := by
        by_contra hlt
        have hk1 : k = 1 := by omega
        rw [hk1, pow_one] at hpk
        exact hnp (hpk ▸ hp)
      have hp_le : p ≤ X := by
        have h1 : p ≤ p ^ k := Nat.le_self_pow hkpos.ne' p
        omega
      have hk_le : k ≤ X + 2 := by
        have h2k : k ≤ 2 ^ k := Nat.lt_two_pow_self.le
        have hpk2 : 2 ^ k ≤ p ^ k := Nat.pow_le_pow_left hp.two_le k
        omega
      dsimp only [φ]
      rw [hmin, hfac]
      exact Finset.mem_product.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega, hp⟩,
        Finset.mem_Icc.mpr ⟨hk2, hk_le⟩⟩
    have hval : ∀ d ∈ S, Λ d / (d : ℝ) = Real.log ((φ d).1 : ℝ) / (((φ d).1 : ℝ) ^ (φ d).2) := by
      intro d hd
      obtain ⟨_, _, hpp⟩ := Finset.mem_filter.mp hd
      rw [isPrimePow_nat_iff] at hpp
      rcases hpp with ⟨p, k, hp, hkpos, hpk⟩
      have hmin : d.minFac = p := by rw [← hpk]; exact hmin_pow hp hkpos
      have hfac : d.factorization p = k := by rw [← hpk, Nat.Prime.factorization_pow hp]; simp
      dsimp only [φ]
      rw [hmin, hfac, ← hpk, ArithmeticFunction.vonMangoldt_apply_pow hkpos.ne',
        ArithmeticFunction.vonMangoldt_apply_prime hp]
      push_cast
      rfl
    have hφinj : Set.InjOn φ (S : Set ℕ) := by
      intro d₁ hd₁ d₂ hd₂ hEq
      have hrec : ∀ d ∈ S, (φ d).1 ^ (φ d).2 = d := by
        intro d hd
        obtain ⟨_, _, hpp⟩ := Finset.mem_filter.mp (Finset.mem_coe.mp hd)
        rw [isPrimePow_nat_iff] at hpp
        rcases hpp with ⟨p, k, hp, hkpos, hpk⟩
        have hmin : d.minFac = p := by rw [← hpk]; exact hmin_pow hp hkpos
        have hfac : d.factorization p = k := by rw [← hpk, Nat.Prime.factorization_pow hp]; simp
        dsimp only [φ]
        rw [hmin, hfac, hpk]
      rw [← hrec d₁ hd₁, ← hrec d₂ hd₂, hEq]
    calc (∑ d ∈ S, Λ d / (d : ℝ))
        = ∑ d ∈ S, Real.log ((φ d).1 : ℝ) / (((φ d).1 : ℝ) ^ (φ d).2) :=
          Finset.sum_congr rfl hval
      _ = ∑ q ∈ S.image φ, Real.log (q.1 : ℝ) / ((q.1 : ℝ) ^ q.2) :=
          (Finset.sum_image (f := fun q : ℕ × ℕ => Real.log (q.1 : ℝ) / ((q.1 : ℝ) ^ q.2)) hφinj).symm
      _ ≤ ∑ q ∈ T, Real.log (q.1 : ℝ) / ((q.1 : ℝ) ^ q.2) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg ?_ ?_
          · intro q hq
            rcases Finset.mem_image.mp hq with ⟨d, hd, rfl⟩
            exact hmaps d hd
          · intro q hq _
            have hp : q.1.Prime := (Nat.mem_primesBelow.mp (Finset.mem_product.mp hq).1).2
            exact div_nonneg (Real.log_nonneg (by exact_mod_cast hp.one_le)) (by positivity)
  have hgeom : ∀ p ∈ Nat.primesBelow (X + 1),
      (∑ k ∈ Finset.Icc 2 (X + 2), Real.log (p : ℝ) / ((p : ℝ) ^ k)) ≤
        8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
    intro p hp
    have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hp).2
    have hp2 : 2 ≤ p := hp_prime.two_le
    have hpR : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp2
    have hp_pos : (0 : ℝ) < (p : ℝ) := by linarith
    have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by linarith)
    have hsum_k : (∑ k ∈ Finset.Icc 2 (X + 2), (1 / (p : ℝ)) ^ k) ≤ 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
      set r : ℝ := 1 / (p : ℝ)
      have hr_pos : 0 < r := by positivity
      have h1mr : 0 < 1 - r := by
        dsimp only [r]
        have : 1 / (p : ℝ) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) hpR
        linarith
      have htele : (1 - r) * (∑ k ∈ Finset.Icc 2 (X + 2), r ^ k) = r ^ 2 - r ^ (X + 3) := by
        have hgen : ∀ m : ℕ, (1 - r) * (∑ k ∈ Finset.Icc 2 (m + 2), r ^ k) = r ^ 2 - r ^ (m + 3) := by
          intro m
          induction m with
          | zero => simp; ring
          | succ n ih =>
            have hIcc : Finset.Icc 2 (n + 1 + 2) = insert (n + 3) (Finset.Icc 2 (n + 2)) := by
              ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [hIcc, Finset.sum_insert (by simp), mul_add, ih]
            ring
        exact hgen X
      have hr3_nn : 0 ≤ r ^ (X + 3) := by positivity
      have hle : (1 - r) * (∑ k ∈ Finset.Icc 2 (X + 2), r ^ k) ≤ r ^ 2 := by linarith
      have hdiv : (∑ k ∈ Finset.Icc 2 (X + 2), r ^ k) ≤ r ^ 2 / (1 - r) :=
        (le_div_iff₀' h1mr).mpr hle
      have hrew : r ^ 2 / (1 - r) = 1 / ((p : ℝ) * ((p : ℝ) - 1)) := by
        dsimp only [r]
        have hp1 : (p : ℝ) - 1 ≠ 0 := by linarith
        field_simp [hp_pos.ne', hp1]
      linarith
    have hlog_sq : Real.log (p : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by
      have h1 : Real.log (Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) - 1 :=
        Real.log_le_sub_one_of_pos (Real.sqrt_pos.mpr hp_pos)
      rw [Real.log_sqrt hp_pos.le] at h1
      linarith
    have hsq_pos : 0 < Real.sqrt (p : ℝ) := Real.sqrt_pos.mpr hp_pos
    have hsq1_pos : 0 < Real.sqrt ((p - 1 : ℕ) : ℝ) :=
      Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < p - 1))
    have hsq_le : Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ Real.sqrt (p : ℝ) :=
      Real.sqrt_le_sqrt (by exact_mod_cast (by omega : p - 1 ≤ p))
    have hcast_pm1 : ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
      simpa using Nat.cast_sub (R := ℝ) (by omega : 1 ≤ p)
    have hdiff_sq :
        1 / ((p : ℝ) * Real.sqrt (p : ℝ)) ≤
          2 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
      have hident :
          (Real.sqrt (p : ℝ) - Real.sqrt ((p - 1 : ℕ) : ℝ)) *
          (Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ)) = 1 := by
        have h1 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        have h2 : Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.sqrt ((p - 1 : ℕ) : ℝ) = (p : ℝ) - 1 := by
          rw [Real.mul_self_sqrt (Nat.cast_nonneg _), hcast_pm1]
        nlinarith
      have hsub_ge : 1 / (2 * Real.sqrt (p : ℝ)) ≤ Real.sqrt (p : ℝ) - Real.sqrt ((p - 1 : ℕ) : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        have hsum_le : Real.sqrt (p : ℝ) + Real.sqrt ((p - 1 : ℕ) : ℝ) ≤ 2 * Real.sqrt (p : ℝ) := by linarith
        have hdiff_nn : 0 ≤ Real.sqrt (p : ℝ) - Real.sqrt ((p - 1 : ℕ) : ℝ) := by linarith
        nlinarith
      have hrew : 1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ) =
          (Real.sqrt (p : ℝ) - Real.sqrt ((p - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
        field_simp [hsq_pos.ne', hsq1_pos.ne']
      rw [hrew]
      have hden_le : Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ) ≤ (p : ℝ) := by
        have h1 : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
        nlinarith
      have hstep1 : 1 / (2 * (p : ℝ) * Real.sqrt (p : ℝ)) ≤
          (Real.sqrt (p : ℝ) - Real.sqrt ((p - 1 : ℕ) : ℝ)) /
            (Real.sqrt ((p - 1 : ℕ) : ℝ) * Real.sqrt (p : ℝ)) := by
        rw [div_le_div_iff₀ (by positivity) (mul_pos hsq1_pos hsq_pos)]
        have hdiff_nn : 0 ≤ Real.sqrt (p : ℝ) - Real.sqrt ((p - 1 : ℕ) : ℝ) := by linarith
        have hmul1 : 1 ≤ (Real.sqrt (p : ℝ) - Real.sqrt ((p - 1 : ℕ) : ℝ)) * (2 * Real.sqrt (p : ℝ)) := by
          exact (div_le_iff₀ (by positivity)).mp hsub_ge
        nlinarith
      have hrew2 : 1 / (2 * (p : ℝ) * Real.sqrt (p : ℝ)) = (1 / 2) * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by ring
      linarith
    have hpm1_ge : (p : ℝ) / 2 ≤ (p : ℝ) - 1 := by linarith
    have hbound1 : Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) ≤ 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := by
      have hden1 : 0 < (p : ℝ) * ((p : ℝ) - 1) := mul_pos hp_pos (by linarith)
      have hden2 : 0 < (p : ℝ) * Real.sqrt (p : ℝ) := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      have hsq_sq : Real.sqrt (p : ℝ) * Real.sqrt (p : ℝ) = (p : ℝ) := Real.mul_self_sqrt hp_pos.le
      nlinarith
    calc (∑ k ∈ Finset.Icc 2 (X + 2), Real.log (p : ℝ) / ((p : ℝ) ^ k))
        = Real.log (p : ℝ) * ∑ k ∈ Finset.Icc 2 (X + 2), (1 / (p : ℝ)) ^ k := by
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun k _ => by rw [one_div, inv_pow]; ring
      _ ≤ Real.log (p : ℝ) * (1 / ((p : ℝ) * ((p : ℝ) - 1))) :=
            mul_le_mul_of_nonneg_left hsum_k hlogp_nn
      _ = Real.log (p : ℝ) / ((p : ℝ) * ((p : ℝ) - 1)) := by ring
      _ ≤ 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) := hbound1
      _ ≤ 8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) := by
            have hrew4 : 4 / ((p : ℝ) * Real.sqrt (p : ℝ)) = 4 * (1 / ((p : ℝ) * Real.sqrt (p : ℝ))) := by ring
            linarith
  have hsub_Icc : Nat.primesBelow (X + 1) ⊆ Finset.Icc 2 (X + 2) := by
    intro p hp
    obtain ⟨hlt, hpr⟩ := Nat.mem_primesBelow.mp hp
    exact Finset.mem_Icc.mpr ⟨hpr.two_le, by omega⟩
  have htele_sum :
      (∑ n ∈ Finset.Icc 2 (X + 2), (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) =
        1 - 1 / Real.sqrt ((X + 2 : ℕ) : ℝ) := by
    have hgen : ∀ M : ℕ,
        (∑ n ∈ Finset.Icc 2 (M + 2), (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ))) =
          1 - 1 / Real.sqrt ((M + 2 : ℕ) : ℝ) := by
      intro M
      induction M with
      | zero => simp
      | succ m ih =>
        have hIcc : Finset.Icc 2 (m + 1 + 2) = insert (m + 3) (Finset.Icc 2 (m + 2)) := by
          ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        have hsub : m + 3 - 1 = m + 2 := by omega
        rw [hsub]
        ring
    exact hgen X
  calc (∑ d ∈ S, Λ d / (d : ℝ))
      ≤ ∑ p ∈ Nat.primesBelow (X + 1), ∑ k ∈ Finset.Icc 2 (X + 2), Real.log (p : ℝ) / ((p : ℝ) ^ k) := hinj
    _ ≤ ∑ p ∈ Nat.primesBelow (X + 1), 8 * (1 / Real.sqrt ((p - 1 : ℕ) : ℝ) - 1 / Real.sqrt (p : ℝ)) :=
        Finset.sum_le_sum hgeom
    _ ≤ ∑ n ∈ Finset.Icc 2 (X + 2), 8 * (1 / Real.sqrt ((n - 1 : ℕ) : ℝ) - 1 / Real.sqrt (n : ℝ)) := by
        refine Finset.sum_le_sum_of_subset_of_nonneg hsub_Icc fun n hn _ => ?_
        have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
        have hpos : 0 < Real.sqrt ((n - 1 : ℕ) : ℝ) :=
          Real.sqrt_pos.mpr (by exact_mod_cast (by omega : 0 < n - 1))
        have hle : Real.sqrt ((n - 1 : ℕ) : ℝ) ≤ Real.sqrt (n : ℝ) :=
          Real.sqrt_le_sqrt (by exact_mod_cast (by omega : n - 1 ≤ n))
        have := one_div_le_one_div_of_le hpos hle
        linarith
    _ = 8 * (1 - 1 / Real.sqrt ((X + 2 : ℕ) : ℝ)) := by rw [← Finset.mul_sum, htele_sum]
    _ ≤ 8 := by linarith [show (0 : ℝ) ≤ 1 / Real.sqrt ((X + 2 : ℕ) : ℝ) by positivity]

private noncomputable def F2 (X : ℕ) : ℝ :=
  ∑ p ∈ (Nat.primesBelow (X + 1)).filter (fun p => 3 < p ∧ p % 3 = 2), Real.log (p : ℝ) / (p : ℝ)

private lemma abs_F2_sub_half_log (X : ℕ) (hX : 1 ≤ X) :
    |F2 X - Real.log (X : ℝ) / 2| ≤ 53 := by
  have hcomb :
      (∑ d ∈ Finset.Icc 1 X, (1 - chi3 d) * Λ d / (d : ℝ)) =
        (∑ d ∈ Finset.Icc 1 X, Λ d / (d : ℝ)) -
        (∑ d ∈ Finset.Icc 1 X, chi3 d * Λ d / (d : ℝ)) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun d _ => by ring
  have hsplit :
      (∑ d ∈ Finset.Icc 1 X, (1 - chi3 d) * Λ d / (d : ℝ)) =
        (∑ d ∈ (Finset.Icc 1 X).filter Nat.Prime, (1 - chi3 d) * Λ d / (d : ℝ)) +
        (∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime), (1 - chi3 d) * Λ d / (d : ℝ)) := by
    exact (Finset.sum_filter_add_sum_filter_not (Finset.Icc 1 X) Nat.Prime _).symm
  have hnp_nn : 0 ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime), (1 - chi3 d) * Λ d / (d : ℝ) := by
    refine Finset.sum_nonneg fun d _ => ?_
    have h1 : 0 ≤ 1 - chi3 d := by
      have := (abs_le.mp (abs_chi3_le_one d)).2; linarith
    exact div_nonneg (mul_nonneg h1 ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg d)
  have hnp_ub : (∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime), (1 - chi3 d) * Λ d / (d : ℝ)) ≤ 16 := by
    calc (∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime), (1 - chi3 d) * Λ d / (d : ℝ))
        ≤ ∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime), 2 * (Λ d / (d : ℝ)) := by
          refine Finset.sum_le_sum fun d _ => ?_
          have h1 : 1 - chi3 d ≤ 2 := by
            have := (abs_le.mp (abs_chi3_le_one d)).1; linarith
          have h2 : 0 ≤ Λ d / (d : ℝ) := div_nonneg ArithmeticFunction.vonMangoldt_nonneg (Nat.cast_nonneg d)
          have hrew : (1 - chi3 d) * Λ d / (d : ℝ) = (1 - chi3 d) * (Λ d / (d : ℝ)) := by ring
          rw [hrew]
          nlinarith
      _ = 2 * ∑ d ∈ (Finset.Icc 1 X).filter (fun d => ¬ d.Prime), Λ d / (d : ℝ) := (Finset.mul_sum _ _ _).symm
      _ ≤ 16 := by linarith [sum_nonprime_vonMangoldt_div_le X]
  have hpr_eq : (Finset.Icc 1 X).filter Nat.Prime = Nat.primesBelow (X + 1) := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_Icc, Nat.mem_primesBelow]
    constructor
    · rintro ⟨⟨_, hle⟩, hp⟩; exact ⟨by omega, hp⟩
    · rintro ⟨hlt, hp⟩; exact ⟨⟨hp.one_le, by omega⟩, hp⟩
  have hpr_diff :
      0 ≤ (∑ d ∈ Nat.primesBelow (X + 1), (1 - chi3 d) * Λ d / (d : ℝ)) - 2 * F2 X ∧
      (∑ d ∈ Nat.primesBelow (X + 1), (1 - chi3 d) * Λ d / (d : ℝ)) - 2 * F2 X ≤ 3 := by
    have hsplit_p :
        (∑ p ∈ Nat.primesBelow (X + 1), (1 - chi3 p) * Λ p / (p : ℝ)) =
        (∑ p ∈ (Nat.primesBelow (X + 1)).filter (fun p => 3 < p ∧ p % 3 = 2), (1 - chi3 p) * Λ p / (p : ℝ)) +
        (∑ p ∈ (Nat.primesBelow (X + 1)).filter (fun p => ¬ (3 < p ∧ p % 3 = 2)), (1 - chi3 p) * Λ p / (p : ℝ)) :=
      (Finset.sum_filter_add_sum_filter_not _ _ _).symm
    have hmain_p :
        (∑ p ∈ (Nat.primesBelow (X + 1)).filter (fun p => 3 < p ∧ p % 3 = 2), (1 - chi3 p) * Λ p / (p : ℝ)) =
          2 * F2 X := by
      unfold F2
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun p hp => ?_
      obtain ⟨hpb, _, hmod⟩ := Finset.mem_filter.mp hp
      have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hpb).2
      have hchi : chi3 p = -1 := by unfold chi3; simp [hmod]
      rw [hchi, ArithmeticFunction.vonMangoldt_apply_prime hp_prime]
      ring
    rw [hsplit_p, hmain_p, add_sub_cancel_left]
    constructor
    · refine Finset.sum_nonneg fun p _ => ?_
      have h1 : 0 ≤ 1 - chi3 p := by
        have := (abs_le.mp (abs_chi3_le_one p)).2; linarith
      exact div_nonneg (mul_nonneg h1 ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg p)
    · have hsub23 :
          ((Nat.primesBelow (X + 1)).filter (fun p => ¬ (3 < p ∧ p % 3 = 2))).filter
            (fun p => (1 - chi3 p) * Λ p / (p : ℝ) ≠ 0) ⊆ {2, 3} := by
        intro p hp
        obtain ⟨hp1, hne0⟩ := Finset.mem_filter.mp hp
        obtain ⟨hpb, hnot⟩ := Finset.mem_filter.mp hp1
        have hp_prime : p.Prime := (Nat.mem_primesBelow.mp hpb).2
        by_cases hle3 : p ≤ 3
        · have hp2 : 2 ≤ p := hp_prime.two_le
          simp only [Finset.mem_insert, Finset.mem_singleton]
          omega
        · exfalso
          have hgt3 : 3 < p := by omega
          have hmod0 : p % 3 ≠ 0 := by
            intro h0
            have hd3 : 3 ∣ p := Nat.dvd_of_mod_eq_zero h0
            have := (hp_prime.dvd_iff_eq (by decide)).mp hd3
            omega
          have hmod1 : p % 3 = 1 := by omega
          have hchi1 : chi3 p = 1 := by unfold chi3; simp [hmod1]
          apply hne0
          rw [hchi1]; ring
      have heq_f :
          (∑ p ∈ (Nat.primesBelow (X + 1)).filter (fun p => ¬ (3 < p ∧ p % 3 = 2)),
            (1 - chi3 p) * Λ p / (p : ℝ)) =
          ∑ p ∈ ((Nat.primesBelow (X + 1)).filter (fun p => ¬ (3 < p ∧ p % 3 = 2))).filter
            (fun p => (1 - chi3 p) * Λ p / (p : ℝ) ≠ 0), (1 - chi3 p) * Λ p / (p : ℝ) := by
        conv_rhs => rw [Finset.sum_filter]
        refine Finset.sum_congr rfl fun p _ => by
          by_cases h : (1 - chi3 p) * Λ p / (p : ℝ) = 0
          · simp [h]
          · simp [h]
      rw [heq_f]
      calc (∑ p ∈ ((Nat.primesBelow (X + 1)).filter (fun p => ¬ (3 < p ∧ p % 3 = 2))).filter
              (fun p => (1 - chi3 p) * Λ p / (p : ℝ) ≠ 0), (1 - chi3 p) * Λ p / (p : ℝ))
          ≤ ∑ p ∈ ({2, 3} : Finset ℕ), (1 - chi3 p) * Λ p / (p : ℝ) := by
            refine Finset.sum_le_sum_of_subset_of_nonneg hsub23 fun p _ _ => ?_
            have h1 : 0 ≤ 1 - chi3 p := by
              have := (abs_le.mp (abs_chi3_le_one p)).2; linarith
            exact div_nonneg (mul_nonneg h1 ArithmeticFunction.vonMangoldt_nonneg) (Nat.cast_nonneg p)
        _ ≤ 3 := by
            rw [Finset.sum_pair (by decide)]
            have h2p : Nat.Prime 2 := by decide
            have h3p : Nat.Prime 3 := by decide
            rw [ArithmeticFunction.vonMangoldt_apply_prime h2p,
              ArithmeticFunction.vonMangoldt_apply_prime h3p]
            have hc2 : chi3 2 = -1 := by unfold chi3; norm_num
            have hc3 : chi3 3 = 0 := by unfold chi3; norm_num
            rw [hc2, hc3]
            have hl2 : Real.log 2 ≤ 1 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
            have hl3 : Real.log 3 ≤ 2 := by linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 3)]
            norm_num at hl2 hl3 ⊢
            linarith
  have hm1 := abs_mertens_first X hX
  have hmc := abs_sum_chi3_vonMangoldt_div_le X
  rw [hpr_eq] at hsplit
  rw [abs_le] at hm1 hmc ⊢
  constructor <;> linarith [hcomb, hsplit, hnp_nn, hnp_ub, hpr_diff.1, hpr_diff.2, hm1.1, hm1.2, hmc.1, hmc.2]

theorem h1_proved :
    ∃ c : ℝ, 0 < c ∧ ∃ X₀ : ℕ, ∀ X : ℕ, X₀ ≤ X →
      c * (X : ℝ) / Real.log (X : ℝ) ≤
        (((Nat.primesBelow X).filter (fun p => 3 < p ∧ p % 3 = 2)).card : ℝ) := by
  set K : ℕ := Nat.ceil (Real.exp 216) + 1
  have hK_pos : 0 < K := by omega
  have hK_ge : Real.exp 216 ≤ (K : ℝ) := by
    have := Nat.le_ceil (Real.exp 216)
    have hle : (Nat.ceil (Real.exp 216) : ℝ) ≤ (K : ℝ) := by exact_mod_cast (by omega : Nat.ceil (Real.exp 216) ≤ K)
    linarith
  have hlogK : 216 ≤ Real.log (K : ℝ) := by
    have := Real.log_le_log (Real.exp_pos 216) hK_ge
    rwa [Real.log_exp] at this
  refine ⟨1 / (4 * (K : ℝ)), by positivity, 4 * K + 4, fun X hX => ?_⟩
  set N : ℕ := X - 1
  have hN1 : 1 ≤ N := by omega
  set Y : ℕ := N / K
  have hY1 : 1 ≤ Y := Nat.div_pos (by omega) hK_pos
  have hYN : Y ≤ N := Nat.div_le_self N K
  have hFN := abs_F2_sub_half_log N hN1
  have hFY := abs_F2_sub_half_log Y hY1
  have hNpos : (0 : ℝ) < (N : ℝ) := by exact_mod_cast (by omega : 0 < N)
  have hYpos : (0 : ℝ) < (Y : ℝ) := by exact_mod_cast (by omega : 0 < Y)
  have hKposR : (0 : ℝ) < (K : ℝ) := by exact_mod_cast hK_pos
  have hY_le_NK : (Y : ℝ) ≤ (N : ℝ) / (K : ℝ) := by
    rw [le_div_iff₀ hKposR]
    exact_mod_cast Nat.div_mul_le_self N K
  have hlog_diff : 216 ≤ Real.log (N : ℝ) - Real.log (Y : ℝ) := by
    have h1 : Real.log (Y : ℝ) ≤ Real.log ((N : ℝ) / (K : ℝ)) := Real.log_le_log hYpos hY_le_NK
    rw [Real.log_div hNpos.ne' hKposR.ne'] at h1
    linarith
  have hF_diff : 2 ≤ F2 N - F2 Y := by
    rw [abs_le] at hFN hFY
    linarith
  have hsub_F :
      (Nat.primesBelow (Y + 1)).filter (fun p => 3 < p ∧ p % 3 = 2) ⊆
      (Nat.primesBelow (N + 1)).filter (fun p => 3 < p ∧ p % 3 = 2) := by
    intro p hp
    obtain ⟨hpb, hrest⟩ := Finset.mem_filter.mp hp
    obtain ⟨hlt, hpr⟩ := Nat.mem_primesBelow.mp hpb
    exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega, hpr⟩, hrest⟩
  have hF_sdiff :
      F2 N - F2 Y =
        ∑ p ∈ ((Nat.primesBelow (N + 1)).filter (fun p => 3 < p ∧ p % 3 = 2)) \
              ((Nat.primesBelow (Y + 1)).filter (fun p => 3 < p ∧ p % 3 = 2)),
          Real.log (p : ℝ) / (p : ℝ) := by
    unfold F2
    have hsd := Finset.sum_sdiff hsub_F (f := fun p : ℕ => Real.log (p : ℝ) / (p : ℝ))
    linarith
  have hN1_eq : N + 1 = X := by omega
  have hXpos : (0 : ℝ) < (X : ℝ) := by exact_mod_cast (by omega : 0 < X)
  have hlogX_pos : 0 < Real.log (X : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < X))
  have hF_ub :
      F2 N - F2 Y ≤
        (((Nat.primesBelow X).filter (fun p => 3 < p ∧ p % 3 = 2)).card : ℝ) *
          (Real.log (X : ℝ) / (Y : ℝ)) := by
    rw [hF_sdiff, hN1_eq]
    set A : Finset ℕ := (Nat.primesBelow X).filter (fun p => 3 < p ∧ p % 3 = 2)
    set B : Finset ℕ := (Nat.primesBelow (Y + 1)).filter (fun p => 3 < p ∧ p % 3 = 2)
    have hpt : ∀ p ∈ A \ B, Real.log (p : ℝ) / (p : ℝ) ≤ Real.log (X : ℝ) / (Y : ℝ) := by
      intro p hp
      obtain ⟨hpA, hpB⟩ := Finset.mem_sdiff.mp hp
      obtain ⟨hpb, hp3, hmod⟩ := Finset.mem_filter.mp hpA
      obtain ⟨hltX, hpr⟩ := Nat.mem_primesBelow.mp hpb
      have hp_gt_Y : Y < p := by
        by_contra hle
        apply hpB
        exact Finset.mem_filter.mpr ⟨Nat.mem_primesBelow.mpr ⟨by omega, hpr⟩, hp3, hmod⟩
      have hp_pos : (0 : ℝ) < (p : ℝ) := by exact_mod_cast hpr.pos
      have hlog_le : Real.log (p : ℝ) ≤ Real.log (X : ℝ) :=
        Real.log_le_log hp_pos (by exact_mod_cast hltX.le)
      have hinv_le : 1 / (p : ℝ) ≤ 1 / (Y : ℝ) :=
        one_div_le_one_div_of_le hYpos (by exact_mod_cast hp_gt_Y.le)
      have hlogp_nn : 0 ≤ Real.log (p : ℝ) := Real.log_nonneg (by exact_mod_cast hpr.one_le)
      calc Real.log (p : ℝ) / (p : ℝ)
          = Real.log (p : ℝ) * (1 / (p : ℝ)) := by ring
        _ ≤ Real.log (X : ℝ) * (1 / (Y : ℝ)) := mul_le_mul hlog_le hinv_le (by positivity) hlogX_pos.le
        _ = Real.log (X : ℝ) / (Y : ℝ) := by ring
    calc (∑ p ∈ A \ B, Real.log (p : ℝ) / (p : ℝ))
        ≤ ∑ _p ∈ A \ B, Real.log (X : ℝ) / (Y : ℝ) := Finset.sum_le_sum hpt
      _ = ((A \ B).card : ℝ) * (Real.log (X : ℝ) / (Y : ℝ)) := by simp
      _ ≤ (A.card : ℝ) * (Real.log (X : ℝ) / (Y : ℝ)) := by
            refine mul_le_mul_of_nonneg_right ?_ (div_nonneg hlogX_pos.le hYpos.le)
            exact_mod_cast Finset.card_le_card Finset.sdiff_subset
  have hY_lb : (X : ℝ) / (4 * (K : ℝ)) ≤ (Y : ℝ) := by
    have h1 : X ≤ 4 * K * Y := by
      have hmod : K * Y + N % K = N := Nat.div_add_mod N K
      have hlt : N % K < K := Nat.mod_lt N hK_pos
      have hNY : N < (Y + 1) * K := by nlinarith
      nlinarith
    rw [div_le_iff₀ (by positivity)]
    have h1R : (X : ℝ) ≤ 4 * (K : ℝ) * (Y : ℝ) := by exact_mod_cast h1
    linarith
  have hcard_ge :
      (Y : ℝ) / Real.log (X : ℝ) ≤
        (((Nat.primesBelow X).filter (fun p => 3 < p ∧ p % 3 = 2)).card : ℝ) := by
    rw [div_le_iff₀ hlogX_pos]
    have h1 : 2 * (Y : ℝ) ≤ (((Nat.primesBelow X).filter (fun p => 3 < p ∧ p % 3 = 2)).card : ℝ) * Real.log (X : ℝ) := by
      have hmul := mul_le_mul_of_nonneg_right (hF_diff.trans hF_ub) hYpos.le
      have hrew : (((Nat.primesBelow X).filter (fun p => 3 < p ∧ p % 3 = 2)).card : ℝ) *
            (Real.log (X : ℝ) / (Y : ℝ)) * (Y : ℝ) =
          (((Nat.primesBelow X).filter (fun p => 3 < p ∧ p % 3 = 2)).card : ℝ) * Real.log (X : ℝ) := by
        field_simp [hYpos.ne']
      linarith
    linarith
  have hfinal : 1 / (4 * (K : ℝ)) * (X : ℝ) / Real.log (X : ℝ) ≤ (Y : ℝ) / Real.log (X : ℝ) := by
    apply div_le_div_of_nonneg_right _ hlogX_pos.le
    have hrew : 1 / (4 * (K : ℝ)) * (X : ℝ) = (X : ℝ) / (4 * (K : ℝ)) := by ring
    linarith
  exact hfinal.trans hcard_ge

end OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H1

theorem OMA.solution : OMA.R_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1.H1 :=
  OMA.P_EllipticCurveRank_RatEllipticCurve_avg_rank_lt_0885_R2_H3_R1_H2_R1_H4_R1_H1.h1_proved
