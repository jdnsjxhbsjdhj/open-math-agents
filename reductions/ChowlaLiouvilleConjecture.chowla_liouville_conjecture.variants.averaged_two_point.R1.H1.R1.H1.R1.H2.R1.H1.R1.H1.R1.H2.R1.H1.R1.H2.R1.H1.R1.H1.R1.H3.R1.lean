import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The far mean square estimate splits by the size of the minimal prime distance.
If the minimum is at least a constant multiple of the doubly iterated logarithm,
the excluded window is empty and every twist in the range is far: this is the
Halasz regime of Matomäki, Radziwiłł, and Tao, arXiv:1503.05121v3, Appendix A.
Otherwise the window around the minimizing twist is removed and only the
repulsion regime remains.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1

open Finset MeasureTheory
open scoped Classical

noncomputable section

/-- Every twist is far: the mean square over the whole low range. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    Real.log h ^ (480 : ℕ) ≤ h →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) →
    let d (t : ℝ) := ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    (∀ t ∈ Set.Icc (-X) X, Real.log (Real.log X) / 8 ≤ d t) →
    let P (j : ℕ) := if j = 1 then Real.log h ^ (480 : ℕ) else
      Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * Real.log (Real.log h ^ (480 : ℕ)))
    let Q (j : ℕ) := if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)
    let a (n : ℕ) := @ite ℂ
      (∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j)
      (Classical.propDecidable _) (f n) 0
    let F (t : ℝ) :=
      ∑ n ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    (∫ t in Set.Ioc 1 (Real.log X), ‖F t‖ ^ 2) ≤ C *
      ((1 + Real.log X * h / X) *
        (1 / Real.log h ^ (119 / 3 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ)))

/-- A close minimizing twist: the mean square away from its window. -/
def H2 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    Real.log h ^ (480 : ℕ) ≤ h →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) →
    let d (t : ℝ) := ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    ∀ c : ℝ, c ∈ Set.Icc (-X) X → IsMinOn d (Set.Icc (-X) X) c →
    let r := Real.log X ^ (1 / 16 : ℝ)
    let P (j : ℕ) := if j = 1 then Real.log h ^ (480 : ℕ) else
      Real.exp ((j : ℝ) ^ (4*j) * Real.log h ^ (j-1) * Real.log (Real.log h ^ (480 : ℕ)))
    let Q (j : ℕ) := if j = 1 then h else Real.exp ((j : ℝ) ^ (4*j+2) * Real.log h ^ j)
    let a (n : ℕ) := @ite ℂ
      (∀ j : ℕ, 1 ≤ j → Q j ≤ Real.exp (Real.sqrt (Real.log X)) →
        ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ P j ≤ p ∧ (p : ℝ) ≤ Q j)
      (Classical.propDecidable _) (f n) 0
    1 ≤ d c → d c < Real.log (Real.log X) / 8 →
    let F (t : ℝ) :=
      ∑ n ∈ Icc ⌈X⌉₊ ⌊2 * X⌋₊, a n * (n : ℂ) ^ (-(1 + (t : ℂ) * Complex.I))
    (∫ t in Set.Ioc 1 (Real.log X) \ Set.Icc (c - r) (c + r), ‖F t‖ ^ 2) ≤ C *
      ((1 + Real.log X * h / X) *
        (1 / Real.log h ^ (119 / 3 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ)))

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H3 := by
  rintro ⟨C₁, hC₁, X₁, h₁⟩ ⟨C₂, hC₂, X₂, h₂⟩
  refine ⟨C₁ + C₂, by positivity, max (max X₁ X₂) 3, ?_⟩
  intro X h hX hh hhX hbig f hf1 hmul hf d c hc hmin r P Q a hdc W F
  have hX3 : (3 : ℝ) ≤ X := (le_max_right _ _).trans hX
  have hXpos : 0 < X := by linarith
  have hlogX : 0 ≤ Real.log X := Real.log_nonneg (by linarith)
  have hlogh : 0 < Real.log h := Real.log_pos (by linarith)
  have hE : 0 ≤ (1 + Real.log X * h / X) *
      (1 / Real.log h ^ (119 / 3 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ)) := by
    apply mul_nonneg
    · exact add_nonneg zero_le_one (div_nonneg (mul_nonneg hlogX (by linarith)) hXpos.le)
    · exact add_nonneg (one_div_nonneg.mpr (Real.rpow_nonneg hlogh.le _))
        (one_div_nonneg.mpr (Real.rpow_nonneg hlogX _))
  by_cases hcase : d c < Real.log (Real.log X) / 8
  · have hW : W = Set.Icc (c - r) (c + r) := if_pos hcase
    have key : (∫ t in Set.Ioc 1 (Real.log X) \ Set.Icc (c - r) (c + r), ‖F t‖ ^ 2) ≤ C₂ *
        ((1 + Real.log X * h / X) *
          (1 / Real.log h ^ (119 / 3 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ))) :=
      h₂ X h ((le_max_right _ _).trans ((le_max_left _ _).trans hX)) hh hhX hbig f hf1 hmul hf
        c hc hmin hdc hcase
    show (∫ t in Set.Ioc 1 (Real.log X) \ W, ‖F t‖ ^ 2) ≤ _
    rw [hW]
    exact key.trans (mul_le_mul_of_nonneg_right (by linarith) hE)
  · have hW : W = ∅ := if_neg hcase
    have hall : ∀ t ∈ Set.Icc (-X) X, Real.log (Real.log X) / 8 ≤ d t := fun t ht =>
      (not_lt.mp hcase).trans (isMinOn_iff.mp hmin t ht)
    have key : (∫ t in Set.Ioc 1 (Real.log X), ‖F t‖ ^ 2) ≤ C₁ *
        ((1 + Real.log X * h / X) *
          (1 / Real.log h ^ (119 / 3 : ℝ) + 1 / Real.log X ^ (1 / 50 : ℝ))) :=
      h₁ X h ((le_max_left _ _).trans ((le_max_left _ _).trans hX)) hh hhX hbig f hf1 hmul hf
        hall
    show (∫ t in Set.Ioc 1 (Real.log X) \ W, ‖F t‖ ^ 2) ≤ _
    rw [hW, Set.diff_empty]
    exact key.trans (mul_le_mul_of_nonneg_right (by linarith) hE)

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H3_R1
