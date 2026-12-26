import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-! Abel summation leaf: partial sums bounded by X * beta give the 1/n-weighted sum bounded by beta. -/

namespace OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

open Finset

/-- Abel summation: partial sums bounded by B give the 1/n-weighted sum bounded by B / N0. -/
theorem abel (N0 N1 : ℕ) (hN0 : 1 ≤ N0) (b : ℕ → ℂ) (B : ℝ) (hB : 0 ≤ B)
    (hS : ∀ m : ℕ, N0 ≤ m → m ≤ N1 → ‖∑ n ∈ Finset.Icc N0 m, b n‖ ≤ B) :
    ‖∑ n ∈ Finset.Icc N0 N1, b n * (((1 / (n : ℝ)) : ℝ) : ℂ)‖ ≤ B / N0 := by
  have hN0r : (0 : ℝ) < N0 := by exact_mod_cast (show 0 < N0 by omega)
  by_cases hle : N0 ≤ N1
  swap
  · rw [Finset.Icc_eq_empty (by omega)]
    simp only [Finset.sum_empty, norm_zero]
    positivity
  have key : ∀ m : ℕ, N0 ≤ m → m ≤ N1 →
      ‖(∑ n ∈ Finset.Icc N0 m, b n * (((1 / (n : ℝ)) : ℝ) : ℂ)) -
        (∑ n ∈ Finset.Icc N0 m, b n) * (((1 / (m : ℝ)) : ℝ) : ℂ)‖ ≤
          B * (1 / (N0 : ℝ) - 1 / (m : ℝ)) := by
    intro m hm
    induction m, hm using Nat.le_induction with
    | base =>
      intro _
      simp
    | succ m hm ih =>
      intro hm1
      have ih' := ih (by omega)
      rw [Finset.sum_Icc_succ_top (by omega), Finset.sum_Icc_succ_top (by omega)]
      have hS' := hS m hm (by omega)
      have hmpos : (0 : ℝ) < m := by exact_mod_cast (show 0 < m by omega)
      have hw : (0 : ℝ) ≤ 1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ) := by
        rw [sub_nonneg]
        apply one_div_le_one_div_of_le hmpos
        push_cast
        linarith
      have heq : (∑ n ∈ Finset.Icc N0 m, b n * (((1 / (n : ℝ)) : ℝ) : ℂ) +
            b (m + 1) * (((1 / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ)) -
          (∑ n ∈ Finset.Icc N0 m, b n + b (m + 1)) * (((1 / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) =
          ((∑ n ∈ Finset.Icc N0 m, b n * (((1 / (n : ℝ)) : ℝ) : ℂ)) -
            (∑ n ∈ Finset.Icc N0 m, b n) * (((1 / (m : ℝ)) : ℝ) : ℂ)) +
          (∑ n ∈ Finset.Icc N0 m, b n) *
            (((1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) : ℝ) : ℂ) := by
        push_cast
        ring
      rw [heq]
      refine (norm_add_le _ _).trans ?_
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hw]
      have hmul := mul_le_mul_of_nonneg_right hS' hw
      calc _ ≤ B * (1 / (N0 : ℝ) - 1 / (m : ℝ)) +
            B * (1 / (m : ℝ) - 1 / ((m + 1 : ℕ) : ℝ)) := add_le_add ih' hmul
        _ = _ := by ring
  have hk := key N1 hle le_rfl
  have hSN := hS N1 hle le_rfl
  have hN1r : (0 : ℝ) < N1 := by exact_mod_cast (show 0 < N1 by omega)
  have hsplit := norm_add_le
    ((∑ n ∈ Finset.Icc N0 N1, b n * (((1 / (n : ℝ)) : ℝ) : ℂ)) -
      (∑ n ∈ Finset.Icc N0 N1, b n) * (((1 / (N1 : ℝ)) : ℝ) : ℂ))
    ((∑ n ∈ Finset.Icc N0 N1, b n) * (((1 / (N1 : ℝ)) : ℝ) : ℂ))
  rw [sub_add_cancel, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg (by positivity)] at hsplit
  have hmul := mul_le_mul_of_nonneg_right hSN (show (0 : ℝ) ≤ 1 / (N1 : ℝ) by positivity)
  calc _ ≤ _ := hsplit
    _ ≤ B * (1 / (N0 : ℝ) - 1 / (N1 : ℝ)) + B * (1 / (N1 : ℝ)) := add_le_add hk hmul
    _ = B / N0 := by ring

end OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2

theorem OMA.solution : OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  intro X hX a t β hβ hS
  have hN0pos : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
    intro h0
    rw [Nat.ceil_eq_zero] at h0
    linarith)
  have hXN0 : X ≤ (⌈X⌉₊ : ℝ) := Nat.le_ceil X
  have hsplit : ∀ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊,
      a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I)) =
        a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I)) * (((1 / (n : ℝ)) : ℝ) : ℂ) := by
    intro n hn
    have hn1 : 1 ≤ n := hN0pos.trans (Finset.mem_Icc.mp hn).1
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    have hm1 : (n : ℂ) ^ (-1 : ℂ) = (((1 / (n : ℝ)) : ℝ) : ℂ) := by
      rw [Complex.cpow_neg, Complex.cpow_one]
      push_cast
      ring
    rw [show -(1 + (t : ℂ) * Complex.I) = -((t : ℂ) * Complex.I) + (-1) by ring,
      Complex.cpow_add _ _ hn0, hm1]
    ring
  rw [Finset.sum_congr rfl hsplit]
  have hab := OMA.P_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2.abel ⌈X⌉₊ ⌊2 * X⌋₊ hN0pos
    (fun n => a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))) (X * β) (by positivity) hS
  have hN0r : (0 : ℝ) < (⌈X⌉₊ : ℝ) := by exact_mod_cast (show 0 < ⌈X⌉₊ by omega)
  refine le_trans hab ?_
  rw [div_le_iff₀ hN0r]
  nlinarith [mul_le_mul_of_nonneg_right hXN0 hβ]
