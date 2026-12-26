import OMAReductions.R_mo_295430_R1_H2_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Dichotomy Sub-Reduction for Non-Real Periodicity (`mo-295430.R1.H2.R1.H1`)

Decomposes `OMA.R_mo_295430_R1_H2_R1.H1` into four clean stages:
1. `H1`: Strip local periodicity of the zero-last-digit region `U₀` under shifts `z ^ k * y`
   (`y ∈ integers n z`), derived from `0 ∈ interior (tile n z)` and `n`-periodicity of `U₀`.
2. `H2`: Small-imaginary-gap case: if arbitrarily large `k` admit `y₁, y₂ ∈ integers n z` with
   `0 < |(z ^ k * (y₁ - y₂)).im| ≤ M`, then scaling, reducing mod `n`, and taking a limit point
   produces a non-real global period of `U₀`.
3. `H3`: Diverging-imaginary-gap case forces `2 * z.re` to be rational (via horizontal-line
   rationality and a 3-direction incidence argument).
4. `H4`: Diverging-imaginary-gap case together with rational `2 * z.re` forces a non-real
   global period of `U₀`.
-/

namespace OMA.R_mo_295430_R1_H2_R1_H1_R1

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
    ∃ r : ℝ, 0 < r ∧ ∀ k : ℕ, 1 ≤ k → ∀ y ∈ integers n z, ∀ x : ℂ,
      |x.im| + (n : ℝ) < r * ‖z‖ ^ k →
      (x ∈ (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z) ↔
        z ^ k * y + x ∈ (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z))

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
    (∃ M : ℝ, 0 < M ∧ ∀ K : ℕ, ∃ k ≥ K, ∃ y₁ ∈ integers n z, ∃ y₂ ∈ integers n z,
      0 < |(z ^ k * (y₁ - y₂)).im| ∧ |(z ^ k * (y₁ - y₂)).im| ≤ M) →
    ∃ v : ℂ, v.im ≠ 0 ∧
      ((fun x => v + x) ''
        (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)) =
      (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)

def H3 : Prop :=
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
    ∃ q : ℚ, (q : ℝ) = 2 * z.re

def H4 : Prop :=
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
    ∃ v : ℂ, v.im ≠ 0 ∧
      ((fun x => v + x) ''
        (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)) =
      (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)

theorem main : H1 → H2 → H3 → H4 → OMA.R_mo_295430_R1_H2_R1.H1 := by
  intro h1 h2 h3 h4 n z hn hz hc him hvol hdisj hsep hzero hper
  have hloc := h1 n z hn hz hc him hvol hdisj hsep hzero hper
  by_cases hA : ∃ M : ℝ, 0 < M ∧ ∀ K : ℕ, ∃ k ≥ K, ∃ y₁ ∈ integers n z, ∃ y₂ ∈ integers n z,
      0 < |(z ^ k * (y₁ - y₂)).im| ∧ |(z ^ k * (y₁ - y₂)).im| ≤ M
  · exact h2 n z hn hz hc him hvol hdisj hsep hzero hper hloc hA
  · push_neg at hA
    have hB : ∀ M : ℝ, 0 < M → ∃ K : ℕ, ∀ k ≥ K, ∀ y₁ ∈ integers n z, ∀ y₂ ∈ integers n z,
        (z ^ k * y₁).im ≠ (z ^ k * y₂).im → M < |(z ^ k * (y₁ - y₂)).im| := by
      intro M hM
      obtain ⟨K, hK⟩ := hA M hM
      refine ⟨K, fun k hk y₁ hy₁ y₂ hy₂ hne => hK k hk y₁ hy₁ y₂ hy₂ ?_⟩
      have hsub : (z ^ k * (y₁ - y₂)).im = (z ^ k * y₁).im - (z ^ k * y₂).im := by
        rw [mul_sub, Complex.sub_im]
      rw [hsub]
      exact abs_pos.mpr (sub_ne_zero.mpr hne)
    have hrat := h3 n z hn hz hc him hvol hdisj hsep hzero hper hloc hB
    exact h4 n z hn hz hc him hvol hdisj hsep hzero hper hloc hB hrat

end OMA.R_mo_295430_R1_H2_R1_H1_R1
