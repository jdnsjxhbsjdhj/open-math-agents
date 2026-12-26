import OMAStatements.S_mo_295430
import Mathlib

-- Credit: @bigdegenenergy

/-!
# Periodicity Reduction for Complex-Base Plane Coverings (`mo-295430`)

Decomposes `OMA.S_mo_295430.main` into three clean stages:
1. `H1`: Measure-theoretic and topological regularity of any covering complex base:
   `z.im ≠ 0`, positive tile measure, pairwise a.e. disjoint translates, uniform
   discreteness of `integers n z`, `0 ∈ interior (tile n z)`, and exact `n`-periodicity
   of the zero-last-digit region `⋃ w ∈ (fun y => z * y) '' integers n z, (fun t => w + t) '' tile n z`.
2. `H2`: Covering and regularity force a nonzero additive period of `integers n z`.
3. `H3`: A nonzero additive period of `integers n z`, together with regularity, forces
   the quadratic integer relation `z ^ 2 = a * z - n` for some `a : ℤ`.
-/

namespace OMA.R_mo_295430_R1

open OMA.S_mo_295430

def H1 : Prop :=
  ∀ (n : ℕ) (z : ℂ), 2 ≤ n → ‖z‖ ^ 2 = n → Covers n z →
    z.im ≠ 0 ∧
    0 < MeasureTheory.volume (tile n z) ∧
    (∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      MeasureTheory.volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0) ∧
    (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖) ∧
    (0 : ℂ) ∈ interior (tile n z) ∧
    ((fun x => (n : ℂ) + x) ''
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
    ∃ v : ℂ, v ≠ 0 ∧ ∀ w ∈ integers n z, w + v ∈ integers n z

def H3 : Prop :=
  ∀ (n : ℕ) (z : ℂ), 2 ≤ n → ‖z‖ ^ 2 = n → Covers n z →
    z.im ≠ 0 →
    0 < MeasureTheory.volume (tile n z) →
    (∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b →
      MeasureTheory.volume (((fun t => a + t) '' tile n z) ∩ ((fun t => b + t) '' tile n z)) = 0) →
    (∃ δ : ℝ, 0 < δ ∧ ∀ a ∈ integers n z, ∀ b ∈ integers n z, a ≠ b → δ ≤ ‖a - b‖) →
    (∃ v : ℂ, v ≠ 0 ∧ ∀ w ∈ integers n z, w + v ∈ integers n z) →
      ∃ a : ℤ, z ^ 2 = a * z - n

theorem main : H1 → H2 → H3 → type_of% @OMA.S_mo_295430.main := by
  intro h1 h2 h3 n z hn hz hc
  obtain ⟨him, hvol, hdisj, hsep, hzero, hper⟩ := h1 n z hn hz hc
  exact h3 n z hn hz hc him hvol hdisj hsep (h2 n z hn hz hc him hvol hdisj hsep hzero hper)

end OMA.R_mo_295430_R1
