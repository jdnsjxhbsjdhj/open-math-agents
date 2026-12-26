import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Pointwise Halasz bound for the sifted function: split into the unsifted Halasz
bound and a sieve count of the removed integers.

On the range [ceil X, m] with m <= floor (2X), the sifted function `kept` equals `f`
except at the integers that miss one of the prime intervals [P_j, Q_j]. We split:

* H1 (Halasz, twisted): for completely multiplicative 1-bounded `f` with the
  non-pretentiousness hypothesis, the partial sums of f(n) n^(-it), |t| <= 1, over
  [ceil X, m] are at most A X (exp(-M) M + (log X)^(-1/50)). This follows from the
  quantitative Halasz theorem (Montgomery-Tenenbaum) applied to g(n) = f(n) n^(-it).
* H2 (sieve): the number of n in [ceil X, floor (2X)] that have no prime factor in
  some interval [P_j, Q_j] with Q_j <= exp (sqrt (log X)) is at most
  A X log log h / log h. Each interval has log P_j / log Q_j = 480 log log h / (j^2 log h),
  so the upper-bound sieve and a union bound over j give this.

`main` bounds the removed part termwise by the H2 count (|f(n) n^(-it)| <= 1), adds
the two bounds, and squares.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Twisted Halasz bound for the partial sums of f(n) n^(-it) on [ceil X, m]. -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, ∀ X : ℝ, X₀ ≤ X →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) → ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    ∀ t : ℝ, |t| ≤ 1 → ∀ m : ℕ, ⌈X⌉₊ ≤ m → m ≤ ⌊2 * X⌋₊ →
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ m, f n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ≤
        A * X * (Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ))

/-- Sieve count of the integers in [ceil X, floor (2X)] removed by the sifting condition. -/
def H2 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ((((Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊).filter (fun n : ℕ => ¬ (∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j))))).card : ℕ) : ℝ) ≤
      A * X * (Real.log (Real.log h) / Real.log h)

set_option maxHeartbeats 1000000 in
theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1.H1 := by
  rintro ⟨A1, hA1, X1, h1⟩ ⟨A2, hA2, X2, h2⟩
  refine ⟨4 * (A1 + A2) ^ 2, by positivity, max (max X1 X2) (Real.exp 1), ?_⟩
  intro X h hX hh hhX f hf1 hmul hf M hM hd kept t ht m hm1 hm2
  have hX1 : X1 ≤ X := ((le_max_left _ _).trans (le_max_left _ _)).trans hX
  have hX2 : X2 ≤ X := ((le_max_right _ _).trans (le_max_left _ _)).trans hX
  have hXe : Real.exp 1 ≤ X := (le_max_right _ _).trans hX
  have hX0 : 0 < X := lt_of_lt_of_le (Real.exp_pos 1) hXe
  have hlogX : 1 ≤ Real.log X := by
    rw [← Real.log_exp 1]; exact Real.log_le_log (Real.exp_pos 1) hXe
  set w : ℕ → ℂ := fun n => (n : ℂ) ^ (-((t : ℂ) * Complex.I)) with hw
  set I := Finset.Icc ⌈X⌉₊ m with hI
  have hsplit : (∑ n ∈ I, kept n * w n) =
      (∑ n ∈ I, f n * w n) - ∑ n ∈ I, (f n - kept n) * w n := by
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun n _ => by ring
  have hb1 : ‖∑ n ∈ I, f n * w n‖ ≤
      A1 * X * (Real.exp (-M) * M + 1 / Real.log X ^ (1 / 50 : ℝ)) :=
    h1 X hX1 f hf1 hmul hf M hM hd t ht m hm1 hm2
  have hcard := h2 X h hX2 hh hhX
  have hw1 : ∀ n ∈ I, ‖w n‖ = 1 := by
    intro n hn
    have hn1 : 1 ≤ n := by
      have hc : ⌈X⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
      have : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        rw [Nat.ceil_eq_zero] at h0
        linarith)
      omega
    simp only [hw]
    rw [Complex.norm_natCast_cpow_of_pos (by omega)]
    simp
  have hpt : ∀ n ∈ I, ‖(f n - kept n) * w n‖ ≤
      (if ¬ (∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j))) then (1 : ℝ) else 0) := by
    intro n hn
    rw [norm_mul, hw1 n hn, mul_one]
    have hnI := Finset.mem_Icc.mp hn
    have hXn : X ≤ (n : ℝ) := (Nat.ceil_le.mp hnI.1)
    have hn2X : (n : ℝ) ≤ 2 * X := by
      have h3 : n ≤ ⌊2 * X⌋₊ := hnI.2.trans hm2
      exact (Nat.le_floor_iff (by linarith)).mp h3
    by_cases hc : (∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)))
    · rw [if_neg (not_not.mpr hc)]
      have hk : kept n = f n := if_pos ⟨hXn, hn2X, hc⟩
      rw [hk, sub_self, norm_zero]
    · rw [if_pos hc]
      have hk : kept n = 0 := if_neg (fun hh' => hc hh'.2.2)
      rw [hk, sub_zero]
      exact hf n
  have hb2 : ‖∑ n ∈ I, (f n - kept n) * w n‖ ≤
      A2 * X * (Real.log (Real.log h) / Real.log h) := by
    refine (norm_sum_le _ _).trans ((Finset.sum_le_sum hpt).trans ?_)
    rw [Finset.sum_boole]
    refine le_trans ?_ hcard
    exact_mod_cast Finset.card_le_card (Finset.filter_subset_filter _
      (Finset.Icc_subset_Icc_right hm2))
  set a := Real.exp (-M) * M with ha
  set L := 1 / Real.log X ^ (1 / 50 : ℝ) with hL
  set r := Real.log (Real.log h) / Real.log h with hr
  have ha0 : 0 ≤ a := by
    have : (0 : ℝ) ≤ M := by linarith
    positivity
  have ha1 : a ≤ 1 := by
    have h3 := Real.add_one_le_exp M
    have h4 : Real.exp (-M) * Real.exp M = 1 := by rw [← Real.exp_add]; simp
    have h5 : 0 < Real.exp (-M) := Real.exp_pos _
    nlinarith
  have hL0 : 0 ≤ L := by
    have : 0 ≤ Real.log X ^ (1 / 50 : ℝ) := Real.rpow_nonneg (by linarith) _
    positivity
  have hL1 : L ≤ 1 := by
    have : 1 ≤ Real.log X ^ (1 / 50 : ℝ) := Real.one_le_rpow hlogX (by norm_num)
    rw [hL, div_le_one (by linarith)]
    exact this
  set U := A1 * X * (a + L) with hU
  set V := A2 * X * r with hV
  have hS : ‖∑ n ∈ I, kept n * w n‖ ≤ U + V := by
    rw [hsplit]
    exact (norm_sub_le _ _).trans (add_le_add hb1 hb2)
  have hS2 : ‖∑ n ∈ I, kept n * w n‖ ^ 2 ≤ (U + V) ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg _) hS 2
  have hUV : (U + V) ^ 2 ≤ 2 * U ^ 2 + 2 * V ^ 2 := by nlinarith [sq_nonneg (U - V)]
  have hU2 : U ^ 2 ≤ 2 * A1 ^ 2 * X ^ 2 * (a + L) := by
    have hq : (a + L) ^ 2 ≤ 2 * (a + L) := by nlinarith
    have hc : 0 ≤ A1 ^ 2 * X ^ 2 := by positivity
    calc U ^ 2 = A1 ^ 2 * X ^ 2 * (a + L) ^ 2 := by rw [hU]; ring
      _ ≤ A1 ^ 2 * X ^ 2 * (2 * (a + L)) := mul_le_mul_of_nonneg_left hq hc
      _ = 2 * A1 ^ 2 * X ^ 2 * (a + L) := by ring
  have hV2 : V ^ 2 = A2 ^ 2 * X ^ 2 * r ^ 2 := by rw [hV]; ring
  have hA1s : A1 ^ 2 ≤ (A1 + A2) ^ 2 := by nlinarith
  have hA2s : A2 ^ 2 ≤ (A1 + A2) ^ 2 := by nlinarith
  have hX2' : 0 ≤ X ^ 2 := sq_nonneg X
  have hk1 : A1 ^ 2 * (X ^ 2 * (a + L)) ≤ (A1 + A2) ^ 2 * (X ^ 2 * (a + L)) :=
    mul_le_mul_of_nonneg_right hA1s (by positivity)
  have hk2 : A2 ^ 2 * (X ^ 2 * r ^ 2) ≤ (A1 + A2) ^ 2 * (X ^ 2 * r ^ 2) :=
    mul_le_mul_of_nonneg_right hA2s (by positivity)
  have hfin : X ^ 2 * (4 * (A1 + A2) ^ 2 * (a + r ^ 2 + L)) =
      4 * ((A1 + A2) ^ 2 * (X ^ 2 * (a + L))) + 4 * ((A1 + A2) ^ 2 * (X ^ 2 * r ^ 2)) := by ring
  have hr2 : 0 ≤ (A1 + A2) ^ 2 * (X ^ 2 * r ^ 2) := by positivity
  calc ‖∑ n ∈ I, kept n * w n‖ ^ 2 ≤ 2 * U ^ 2 + 2 * V ^ 2 := hS2.trans hUV
    _ ≤ X ^ 2 * (4 * (A1 + A2) ^ 2 * (a + r ^ 2 + L)) := by
      rw [hfin, hV2]
      nlinarith [hU2, hk1, hk2]

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1
