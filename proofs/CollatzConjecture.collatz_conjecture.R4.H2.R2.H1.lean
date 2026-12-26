import OMAReductions.R_CollatzConjecture_collatz_conjecture_R4_H2_R2
import Mathlib

-- Credit: @aaddbda

/-! Dyadic shell comparison for `CollatzConjecture.collatz_conjecture.R4.H2.R2.H1`.

On the shell `[2 ^ j, 2 ^ (j + 1))` each term `1 / n` is at most `1 / 2 ^ j`, so the harmonic
weight of `S` below `2 ^ K` is at most the normalized shell count `A`, and `d * A ≤ K / 2`.
Each shell has harmonic sum `> 1 / 2`, so the full harmonic sum below `2 ^ K` is `> K / 2`. -/

section CollatzProof

open Classical

namespace OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H1

theorem dyadic (f : ℕ → ℚ) (K : ℕ) :
    ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K), f n =
      ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), f n := by
  induction K with
  | zero => simp
  | succ K ih =>
    rw [Finset.sum_range_succ, ← ih]
    exact (Finset.sum_Ico_consecutive f Nat.one_le_two_pow
      (Nat.pow_le_pow_right (by norm_num) (Nat.le_succ K))).symm

theorem dyadicF (P : ℕ → Prop) [DecidablePred P] (f : ℕ → ℚ) (K : ℕ) :
    ∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ K)).filter P, f n =
      ∑ j ∈ Finset.range K, ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, f n := by
  rw [Finset.sum_filter, dyadic]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_filter]

theorem block_le (j : ℕ) : ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / n ≤ 1 := by
  have hj : (0 : ℚ) < 2 ^ j := by positivity
  calc ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / n
      ≤ ∑ _n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / 2 ^ j := by
        apply Finset.sum_le_sum
        intro n hn
        have h2 : ((2 : ℚ) ^ j) ≤ n := by exact_mod_cast (Finset.mem_Ico.mp hn).1
        exact one_div_le_one_div_of_le hj h2
    _ = 1 := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by rw [pow_succ]; omega]
        push_cast
        rw [mul_one_div, div_self (ne_of_gt hj)]

theorem block_gt (j : ℕ) :
    (1 : ℚ) / 2 < ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / n := by
  have hne : (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).Nonempty := by
    rw [Finset.nonempty_Ico, pow_succ]
    have := @Nat.one_le_two_pow j
    omega
  calc (1 : ℚ) / 2 = ∑ _n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / 2 ^ (j + 1) := by
        rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul,
          show 2 ^ (j + 1) - 2 ^ j = 2 ^ j by rw [pow_succ]; omega]
        push_cast
        rw [mul_one_div, pow_succ, eq_div_iff (by positivity)]
        ring
    _ < ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / n := by
        apply Finset.sum_lt_sum_of_nonempty hne
        intro n hn
        have h1 := Finset.mem_Ico.mp hn
        have hpos : 0 < n := by have := @Nat.one_le_two_pow j; omega
        have hn0 : (0 : ℚ) < n := by exact_mod_cast hpos
        have h2 : (n : ℚ) < 2 ^ (j + 1) := by exact_mod_cast h1.2
        exact one_div_lt_one_div_of_lt hn0 h2

theorem fblock_le (P : ℕ → Prop) [DecidablePred P] (j : ℕ) :
    ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, (1 : ℚ) / n ≤
      (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P).card : ℚ) / 2 ^ j := by
  have hj : (0 : ℚ) < 2 ^ j := by positivity
  calc ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, (1 : ℚ) / n
      ≤ ∑ _n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, (1 : ℚ) / 2 ^ j := by
        apply Finset.sum_le_sum
        intro n hn
        have h2 : ((2 : ℚ) ^ j) ≤ n := by
          exact_mod_cast (Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1).1
        exact one_div_le_one_div_of_le hj h2
    _ = _ := by rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]

theorem fblock_ge (P : ℕ → Prop) [DecidablePred P] (j : ℕ) :
    (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P).card : ℚ) / 2 ^ j ≤
      2 * ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, (1 : ℚ) / n := by
  have hj : (0 : ℚ) < 2 ^ j := by positivity
  rw [Finset.mul_sum]
  calc (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P).card : ℚ) / 2 ^ j
      = ∑ _n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, (1 : ℚ) / 2 ^ j := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one_div]
    _ ≤ ∑ n ∈ (Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter P, 2 * ((1 : ℚ) / n) := by
        apply Finset.sum_le_sum
        intro n hn
        have h1 := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
        have hpos : 0 < n := by have := @Nat.one_le_two_pow j; omega
        have hn0 : (0 : ℚ) < n := by exact_mod_cast hpos
        have h2 : (n : ℚ) ≤ 2 * 2 ^ j := by
          have : n ≤ 2 * 2 ^ j := by have := h1.2; rw [pow_succ] at this; omega
          exact_mod_cast this
        rw [mul_one_div, div_le_div_iff₀ hj hn0]
        linarith

theorem harm_gt (K : ℕ) (hK : 1 ≤ K) :
    (K : ℚ) / 2 < ∑ n ∈ Finset.Ico (1 : ℕ) (2 ^ K), (1 : ℚ) / n := by
  rw [dyadic]
  calc (K : ℚ) / 2 = ∑ _j ∈ Finset.range K, (1 : ℚ) / 2 := by
        rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        ring
    _ < ∑ j ∈ Finset.range K, ∑ n ∈ Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1)), (1 : ℚ) / n :=
        Finset.sum_lt_sum_of_nonempty (Finset.nonempty_range_iff.mpr (by omega))
          (fun j _ => block_gt j)

end OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H1

open OMA.P_CollatzConjecture_collatz_conjecture_R4_H2_R2_H1 in
theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R4_H2_R2.H1 := by
  intro S d K hd hK h
  have hA : ∑ n ∈ (Finset.Ico (1 : ℕ) (2 ^ K)).filter S, (1 : ℚ) / n ≤
      ∑ j ∈ Finset.range K,
        (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).card : ℚ) / (2 ^ j : ℚ) := by
    rw [dyadicF]
    exact Finset.sum_le_sum (fun j _ => fblock_le S j)
  have hH := harm_gt K hK
  have hd' : (0 : ℚ) ≤ d := by positivity
  have hm := mul_le_mul_of_nonneg_left hA hd'
  have h' : (2 * d : ℚ) * ∑ j ∈ Finset.range K,
      (((Finset.Ico (2 ^ j : ℕ) (2 ^ (j + 1))).filter S).card : ℚ) / (2 ^ j : ℚ) ≤ (K : ℚ) := h
  linarith

end CollatzProof
