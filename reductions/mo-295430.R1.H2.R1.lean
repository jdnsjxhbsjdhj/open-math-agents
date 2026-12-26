import OMAReductions.R_mo_295430_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Sub-Reduction for Periodicity of Complex-Base Plane Coverings (`mo-295430.R1.H2`)

Decomposes `OMA.R_mo_295430_R1.H2` into three stages:
1. `H1`: Regularity and `n`-periodicity of the zero-last-digit region force a non-real
   additive period of that region.
2. `H2`: A non-real additive period of the zero-last-digit region, together with regularity,
   forces the quadratic integer relation `z ^ 2 = a * z - n` for some `a : ℤ`.
3. `H3`: The quadratic integer relation `z ^ 2 = a * z - n`, together with regularity, forces a
   nonzero additive period of `integers n z`.
-/

namespace OMA.R_mo_295430_R1_H2_R1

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
    ∃ v : ℂ, v.im ≠ 0 ∧
      ((fun x => v + x) ''
        (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)) =
      (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)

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
    (∃ v : ℂ, v.im ≠ 0 ∧
      ((fun x => v + x) ''
        (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)) =
      (⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z)) →
    ∃ a : ℤ, z ^ 2 = a * z - n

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
    (∃ a : ℤ, z ^ 2 = a * z - n) →
    ∃ v : ℂ, v ≠ 0 ∧ ∀ w ∈ integers n z, w + v ∈ integers n z

theorem main : H1 → H2 → H3 → OMA.R_mo_295430_R1.H2 := by
  intro h1 h2 h3 n z hn hz hc him hvol hdisj hsep hzero hper
  exact h3 n z hn hz hc him hvol hdisj hsep hzero hper
    (h2 n z hn hz hc him hvol hdisj hsep hzero hper
      (h1 n z hn hz hc him hvol hdisj hsep hzero hper))

end OMA.R_mo_295430_R1_H2_R1
