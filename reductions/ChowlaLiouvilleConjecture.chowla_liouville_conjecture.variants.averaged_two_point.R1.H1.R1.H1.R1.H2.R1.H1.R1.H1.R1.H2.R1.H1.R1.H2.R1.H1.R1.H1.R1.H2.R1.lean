import OMAReductions.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
The sifted sum at the minimizing twist is the full twisted sum minus the sum
over the integers that miss some sieve interval. The full sum is bounded by
the theorem of Halász (Montgomery-Tenenbaum form), since the minimal distance
on the window is at least M. The complement sum carries the sieve-specific
part of estimate A.9 in Matomäki, Radziwiłł, and Tao, arXiv:1503.05121v3.
The triangle inequality joins the two bounds.
-/

namespace OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1

open Finset
open scoped Classical

noncomputable section

/-- The Halász bound for the full twisted sum at the minimizing twist. -/
def H1 : Prop :=
  ∃ C : ℝ, 0 < C ∧ ∃ X₀ : ℝ, ∀ X h : ℝ,
    X₀ ≤ X → 10 ≤ h → h ≤ Real.exp (Real.sqrt (Real.log X)) →
    Real.log h ^ (480 : ℕ) ≤ h →
    ∀ f : ℕ → ℂ, f 1 = 1 → (∀ m n : ℕ, f (m * n) = f m * f n) →
    (∀ n : ℕ, ‖f n‖ ≤ 1) →
    let d (t : ℝ) := ∑ p ∈ (Icc 1 ⌊X⌋₊).filter Nat.Prime,
      (1 - (f p * Complex.exp (-Complex.I * t * Real.log (p : ℝ))).re) / (p : ℝ)
    ∀ c : ℝ, c ∈ Set.Icc (-X) X → IsMinOn d (Set.Icc (-X) X) c →
    let r := Real.log X ^ (1 / 16 : ℝ)
    ∀ M : ℝ, 1 ≤ M → M ≤ d c →
    d c < Real.log (Real.log X) / 8 →
    (∃ t ∈ Set.Ioc 1 (Real.log X), |t - c| ≤ r) →
    ∀ m : ℕ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ‖∑ n ∈ Icc 1 m, f n * (n : ℂ) ^ (-((c : ℂ) * Complex.I))‖ ≤
        C * (m : ℝ) * (Real.exp (-M / 2) + r⁻¹)

/-- The bound for the twisted sum over the integers outside the sieve set. -/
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
    ∀ M : ℝ, 1 ≤ M → M ≤ d c →
    d c < Real.log (Real.log X) / 8 →
    (∃ t ∈ Set.Ioc 1 (Real.log X), |t - c| ≤ r) →
    ∀ m : ℕ, X / 2 ≤ m → (m : ℝ) ≤ 2 * X →
      ‖∑ n ∈ Icc 1 m, (f n - a n) * (n : ℂ) ^ (-((c : ℂ) * Complex.I))‖ ≤
        C * (m : ℝ) * (Real.exp (-M / 2) + r⁻¹)

theorem main : H1 → H2 → OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1.H2 := by
  rintro ⟨C₁, hC₁, X₁, h₁⟩ ⟨C₂, hC₂, X₂, h₂⟩
  refine ⟨C₁ + C₂, by positivity, max X₁ X₂, ?_⟩
  intro X h hX hh hhX hbig f hf1 hmul hf d c hc hmin r P Q a S M hM hMd hdc hex m hm1 hm2
  have e1 : ‖∑ n ∈ Icc 1 m, f n * (n : ℂ) ^ (-((c : ℂ) * Complex.I))‖ ≤
      C₁ * (m : ℝ) * (Real.exp (-M / 2) + r⁻¹) :=
    h₁ X h ((le_max_left _ _).trans hX) hh hhX hbig f hf1 hmul hf c hc hmin M hM hMd hdc
      hex m hm1 hm2
  have e2 : ‖∑ n ∈ Icc 1 m, (f n - a n) * (n : ℂ) ^ (-((c : ℂ) * Complex.I))‖ ≤
      C₂ * (m : ℝ) * (Real.exp (-M / 2) + r⁻¹) :=
    h₂ X h ((le_max_right _ _).trans hX) hh hhX hbig f hf1 hmul hf c hc hmin M hM hMd hdc
      hex m hm1 hm2
  have hsplit : S c m = (∑ n ∈ Icc 1 m, f n * (n : ℂ) ^ (-((c : ℂ) * Complex.I))) -
      ∑ n ∈ Icc 1 m, (f n - a n) * (n : ℂ) ^ (-((c : ℂ) * Complex.I)) := by
    show (∑ n ∈ Icc 1 m, a n * (n : ℂ) ^ (-((c : ℂ) * Complex.I))) = _
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun n _ => ?_
    ring
  rw [hsplit]
  calc
    _ ≤ ‖∑ n ∈ Icc 1 m, f n * (n : ℂ) ^ (-((c : ℂ) * Complex.I))‖ +
        ‖∑ n ∈ Icc 1 m, (f n - a n) * (n : ℂ) ^ (-((c : ℂ) * Complex.I))‖ := norm_sub_le _ _
    _ ≤ C₁ * (m : ℝ) * (Real.exp (-M / 2) + r⁻¹) +
        C₂ * (m : ℝ) * (Real.exp (-M / 2) + r⁻¹) := add_le_add e1 e2
    _ = _ := by ring

end
end OMA.R_ChowlaLiouvilleConjecture_chowla_liouville_conjecture_variants_averaged_two_point_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1
