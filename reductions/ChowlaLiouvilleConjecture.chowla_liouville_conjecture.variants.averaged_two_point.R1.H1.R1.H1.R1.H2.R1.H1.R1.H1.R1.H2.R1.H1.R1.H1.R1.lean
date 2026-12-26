import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Central range |t| <= 1 of the sifted Dirichlet polynomial mean square: pointwise
Halasz bound plus Abel summation.

The parent leaf bounds the integral over [-1, 1] of the squared norm of
D(t) = sum kept n * n^(-1-it) over [X, 2X]. We split it into:

* H1 (arithmetic core, Halasz type): for |t| <= 1 every partial sum
  S(m) = sum over ceil X <= n <= m of kept n * n^(-it), with m <= floor (2X), satisfies
  norm (S m) ^ 2 <= X ^ 2 * A * (exp(-M) M + (log log h / log h) ^ 2 + (log X) ^ (-1/50)).
  This is the long-interval mean value of the sifted function twisted by n^(-it),
  which Halasz-type estimates control in MRT (arXiv:1503.05121, Appendix A).
* H2 (deterministic, Abel summation): if every partial sum S(m) of any sequence
  is bounded by X * beta, then the weighted sum with weights 1/n is bounded by beta.

main applies H2 with beta = sqrt (A * E) for each |t| <= 1, squares, and integrates
the constant bound over [-1, 1], which gives the constant 2 A.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Pointwise Halasz-type bound on the partial sums of the sifted function twisted by n^(-it). -/
def H1 : Prop :=
  ∃ A : ℝ, 0 < A ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) → ∀ M : ℝ, 1 ≤ M →
    (∀ t : ℝ, |t| ≤ X → M ≤ ∑ p ∈ (Finset.Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)) →
    let kept : ℕ → ℂ := (fun n : ℕ => @ite ℂ (X ≤ n ∧ (n : ℝ) ≤ 2 * X ∧
        ∀ j : ℕ, 1 ≤ j → (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)) ≤ Real.exp (Real.sqrt (Real.log X)) →
          ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ (if j = 1 then Real.log h ^ (480 : ℕ) else Real.exp ((j : ℝ) ^ (4 * j) * Real.log h ^ (j - 1) *
          Real.log (Real.log h ^ (480 : ℕ)))) ≤ p ∧
            (p : ℝ) ≤ (if j = 1 then h else Real.exp ((j : ℝ) ^ (4 * j + 2) * Real.log h ^ j)))
      (Classical.propDecidable _) (f n) 0)
    ∀ t : ℝ, |t| ≤ 1 → ∀ m : ℕ, ⌈X⌉₊ ≤ m → m ≤ ⌊2 * X⌋₊ →
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ m, kept n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2 ≤
        X ^ 2 * (A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
          1 / Real.log X ^ (1 / 50 : ℝ)))

/-- Abel summation from partial sums to the 1/n-weighted sum on [X, 2X]. -/
def H2 : Prop :=
  ∀ X : ℝ, 1 ≤ X → ∀ a : ℕ → ℂ, ∀ t β : ℝ, 0 ≤ β →
    (∀ m : ℕ, ⌈X⌉₊ ≤ m → m ≤ ⌊2 * X⌋₊ →
      ‖∑ n ∈ Finset.Icc ⌈X⌉₊ m, a n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ≤ X * β) →
    ‖∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))‖ ≤ β

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1.H1 := by
  rintro ⟨A, hA, X₁, h1⟩ habel
  refine ⟨2 * A, by positivity, max X₁ 3, ?_⟩
  intro X h hX hh hhX f hf1 hmul hf M hM hd kept D
  have hX1 : X₁ ≤ X := (le_max_left _ _).trans hX
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have hM0 : 0 ≤ Real.exp (-M) * M := by
    have : (0 : ℝ) ≤ M := by linarith
    positivity
  have hlogXp : 0 < Real.log X := Real.log_pos (by linarith)
  have hS0 : 0 ≤ 1 / Real.log X ^ (1 / 50 : ℝ) :=
    div_nonneg zero_le_one (Real.rpow_nonneg hlogXp.le _)
  have hE0 : 0 ≤ Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
      1 / Real.log X ^ (1 / 50 : ℝ) := by positivity
  have hAE : 0 ≤ A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
      1 / Real.log X ^ (1 / 50 : ℝ)) := mul_nonneg hA.le hE0
  have hpt : ∀ t : ℝ, |t| ≤ 1 → ‖D t‖ ^ 2 ≤
      A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ)) := by
    intro t ht
    have hS : ∀ m : ℕ, ⌈X⌉₊ ≤ m → m ≤ ⌊2 * X⌋₊ →
        ‖∑ n ∈ Finset.Icc ⌈X⌉₊ m, kept n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ≤
          X * Real.sqrt (A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
            1 / Real.log X ^ (1 / 50 : ℝ))) := by
      intro m hm1 hm2
      have hb : ‖∑ n ∈ Finset.Icc ⌈X⌉₊ m, kept n * (n : ℂ) ^ (-((t : ℂ) * Complex.I))‖ ^ 2 ≤
          X ^ 2 * (A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
            1 / Real.log X ^ (1 / 50 : ℝ))) :=
        h1 X h hX1 hh hhX f hf1 hmul hf M hM hd t ht m hm1 hm2
      have hsq := Real.sqrt_le_sqrt hb
      rwa [Real.sqrt_sq (norm_nonneg _), Real.sqrt_mul (sq_nonneg X),
        Real.sqrt_sq (by linarith)] at hsq
    have hD : ‖D t‖ ≤ Real.sqrt (A * (Real.exp (-M) * M +
        (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ))) :=
      habel X (by linarith) kept t _ (Real.sqrt_nonneg _) hS
    have h2 := pow_le_pow_left₀ (norm_nonneg _) hD 2
    rwa [Real.sq_sqrt hAE] at h2
  have hcont : Continuous fun t : ℝ => ‖D t‖ ^ 2 := by
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finsetSum
    intro n hn
    have hn1 : 1 ≤ n := by
      have hc : ⌈X⌉₊ ≤ n := (Finset.mem_Icc.mp hn).1
      have : 1 ≤ ⌈X⌉₊ := Nat.one_le_iff_ne_zero.mpr (by
        intro h0
        rw [Nat.ceil_eq_zero] at h0
        linarith)
      omega
    have hn0 : (n : ℂ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
    apply Continuous.mul continuous_const
    apply Continuous.const_cpow _ (Or.inl hn0)
    fun_prop
  have hint := intervalIntegral.integral_mono_on (show (-1 : ℝ) ≤ 1 by norm_num)
    (hcont.intervalIntegrable _ _)
    (intervalIntegrable_const (μ := volume) (c := A * (Real.exp (-M) * M +
      (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ))))
    (fun t ht => hpt t (abs_le.mpr ⟨ht.1, ht.2⟩))
  rw [intervalIntegral.integral_const, smul_eq_mul] at hint
  show (∫ t in (-1 : ℝ)..1, ‖D t‖ ^ 2) ≤ 2 * A * (Real.exp (-M) * M +
      (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ))
  have h2 : (1 - (-1 : ℝ)) * (A * (Real.exp (-M) * M +
      (Real.log (Real.log h) / Real.log h) ^ 2 + 1 / Real.log X ^ (1 / 50 : ℝ))) =
      2 * A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ)) := by ring
  linarith

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1
