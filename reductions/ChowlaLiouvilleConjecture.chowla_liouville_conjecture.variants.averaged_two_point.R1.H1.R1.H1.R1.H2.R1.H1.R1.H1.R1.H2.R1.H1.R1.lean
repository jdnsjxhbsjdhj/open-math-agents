import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Central / outer split of the low-frequency mean square.

The parent leaf bounds the integral of the squared norm of the sifted Dirichlet
polynomial `D` over `|t| <= X/h`. Following Matomaki-Radziwill-Tao (arXiv:1503.05121,
Appendix A), we split the range into two parts:

* `H1` (central range `|t| <= 1`): the Halasz part. Non-pretentiousness of `f`
  (the hypothesis with `M`) gives the `exp(-M) M` term here.
* `H2` (outer range `1 <= |t| <= X/h`): the Ramare-identity / large-values part,
  which gives the `(log log h / log h)^2` and `(log X)^(-1/50)` terms.

The integrand is nonnegative, so each part is a direct consequence of the parent
statement (for `X >= 3` we have `h <= exp (sqrt (log X)) <= X`, so `1 <= X/h`).
Hence neither hypothesis is false. `main` glues the three adjacent intervals.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Central range `|t| <= 1` of the sifted Dirichlet polynomial mean square. -/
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
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, kept n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    (∫ t in (-1 : ℝ)..1, ‖D t‖ ^ 2) ≤
      A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))

/-- Outer range `1 <= |t| <= X/h` of the sifted Dirichlet polynomial mean square. -/
def H2 : Prop :=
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
    let D : ℝ → ℂ := fun t =>
      ∑ n ∈ Finset.Icc ⌈X⌉₊ ⌊2 * X⌋₊, kept n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    (∫ t in (1 : ℝ)..(X / h), ‖D t‖ ^ 2) + (∫ t in (-(X / h))..(-1), ‖D t‖ ^ 2) ≤
      A * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ))

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
  rintro ⟨A1, hA1, X1, h1⟩ ⟨A2, hA2, X2, h2⟩
  refine ⟨A1 + A2, add_pos hA1 hA2, max (max X1 X2) 3, ?_⟩
  intro X h hX hh hhX f hf1 hmul hf M hM hd kept D
  have hX1 : X1 ≤ X := (le_max_left _ _).trans ((le_max_left _ _).trans hX)
  have hX2 : X2 ≤ X := (le_max_right _ _).trans ((le_max_left _ _).trans hX)
  have hX3 : 3 ≤ X := (le_max_right _ _).trans hX
  have l1 : (∫ t in (-1 : ℝ)..1, ‖D t‖ ^ 2) ≤
      A1 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ)) :=
    h1 X h hX1 hh hhX f hf1 hmul hf M hM hd
  have l2 : (∫ t in (1 : ℝ)..(X / h), ‖D t‖ ^ 2) + (∫ t in (-(X / h))..(-1), ‖D t‖ ^ 2) ≤
      A2 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ)) :=
    h2 X h hX2 hh hhX f hf1 hmul hf M hM hd
  have hcont : Continuous fun t : ℝ => ‖D t‖ ^ 2 := by
    apply Continuous.pow
    apply Continuous.norm
    apply continuous_finset_sum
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
  have hi : ∀ a b : ℝ, IntervalIntegrable (fun t : ℝ => ‖D t‖ ^ 2) volume a b :=
    fun a b => hcont.intervalIntegrable a b
  have hsplit : (∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) =
      (∫ t in (-(X / h))..(-1), ‖D t‖ ^ 2) + (∫ t in (-1 : ℝ)..1, ‖D t‖ ^ 2) +
        (∫ t in (1 : ℝ)..(X / h), ‖D t‖ ^ 2) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
      intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
  have hring : (A1 + A2) * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ)) =
      A1 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ)) +
      A2 * (Real.exp (-M) * M + (Real.log (Real.log h) / Real.log h) ^ 2 +
        1 / Real.log X ^ (1 / 50 : ℝ)) := by ring
  show (∫ t in (-(X / h))..(X / h), ‖D t‖ ^ 2) ≤ _
  rw [hsplit, hring]
  linarith

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1
