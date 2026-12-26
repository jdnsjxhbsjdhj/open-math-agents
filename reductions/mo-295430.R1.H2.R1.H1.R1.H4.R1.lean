import OMAReductions.R_mo_295430_R1_H2_R1_H1_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Integrality Split for Rational-Trace Diverging-Gap Case (`mo-295430.R1.H2.R1.H1.R1.H4`)

Decomposes `OMA.R_mo_295430_R1_H2_R1_H1_R1.H4` into two stages:
1. `H1`: Rational trace `2 * z.re ∈ ℚ` together with covering, regularity, and diverging
   imaginary gaps forces `z` to be a quadratic integer `z ^ 2 = a * z - n` (`a : ℤ`).
2. `H2`: The quadratic integer relation `z ^ 2 = a * z - n` together with covering and
   regularity forces a non-real additive period of the zero-last-digit region `U₀`.
-/

namespace OMA.R_mo_295430_R1_H2_R1_H1_R1_H4_R1

open OMA.S_mo_295430

def H1 : Prop :=
  ∀ (n : ℕ) (z : ℂ), 2 ≤ n → ‖z‖ ^ 2 = n → Covers n z →
    z.im ≠ 0 →
    0 < MeasureTheory.volume (tile n z) →
    (∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      MeasureTheory.volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖) →
    (0 : ℂ) ∈ interior (tile n z) →
    ((fun x => (n : ℂ) + x) ''
        (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)) =
      (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z) →
    (∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, 1 ≤ k → ∀ y ∈ integers n z, ∀ x : ℂ,
      |x.im| + (n : ℝ) < r * ‖z‖ ^ k →
      (x ∈ (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z) ↔
        z ^ k * y + x ∈ (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z))) →
    (∀ M : ℝ, 0 < M → ∃ K : ℕ, ∀ k ≥ K, ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
      (z ^ k * y₁).im ≠ (z ^ k * y₂).im → M < |(z ^ k * (y₁ - y₂)).im|) →
    (∃ q : ℚ, (q : ℝ) = 2 * z.re) →
    ∃ a : ℤ, z ^ 2 = (a : ℂ) * z - (n : ℂ)

def H2 : Prop :=
  ∀ (n : ℕ) (z : ℂ), 2 ≤ n → ‖z‖ ^ 2 = n → Covers n z →
    z.im ≠ 0 →
    0 < MeasureTheory.volume (tile n z) →
    (∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      MeasureTheory.volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖) →
    (0 : ℂ) ∈ interior (tile n z) →
    ((fun x => (n : ℂ) + x) ''
        (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)) =
      (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z) →
    (∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, 1 ≤ k → ∀ y ∈ integers n z, ∀ x : ℂ,
      |x.im| + (n : ℝ) < r * ‖z‖ ^ k →
      (x ∈ (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z) ↔
        z ^ k * y + x ∈ (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z))) →
    (∀ M : ℝ, 0 < M → ∃ K : ℕ, ∀ k ≥ K, ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
      (z ^ k * y₁).im ≠ (z ^ k * y₂).im → M < |(z ^ k * (y₁ - y₂)).im|) →
    (∃ q : ℚ, (q : ℝ) = 2 * z.re) →
    (∃ a : ℤ, z ^ 2 = (a : ℂ) * z - (n : ℂ)) →
    ∃ v : ℂ, v.im ≠ 0 ∧
      ((fun x => v + x) ''
        (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)) =
      (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)

theorem main : H1 → H2 → OMA.R_mo_295430_R1_H2_R1_H1_R1.H4 := by
  intro h1 h2 n z hn hz hc him hvol hdisj hsep hzero hper hloc hB hrat
  exact h2 n z hn hz hc him hvol hdisj hsep hzero hper hloc hB hrat
    (h1 n z hn hz hc him hvol hdisj hsep hzero hper hloc hB hrat)

end OMA.R_mo_295430_R1_H2_R1_H1_R1_H4_R1
