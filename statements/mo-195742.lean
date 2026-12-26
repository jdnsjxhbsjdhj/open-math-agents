import Mathlib

/-!
# Donaldson–Futaki Invariant and Weighted Barycenter Criterion for `K`-Stability

Source: https://mathoverflow.net/questions/195742 (question body asking for an
algebraic equivalence for `K`-stability of spherical varieties).

Algebraic core of the Donaldson–Futaki invariant and the moment-polytope
barycenter criterion (Wang–Zhu for toric Fano varieties, Delcroix for spherical
Fano varieties):
1. For a test configuration with leading Hilbert-polynomial coefficients
   `(a₀, a₁)` (`a₀ ≠ 0`) and leading weight-polynomial coefficients `(b₀, b₁)`,
   define `DF(a₀, a₁, b₀, b₁) := (a₁ * b₀ - a₀ * b₁) / a₀²`.
   - Linearization shift invariance: shifting `w(k) ↦ w(k) + c * k * P(k)`
     sends `(b₀, b₁) ↦ (b₀ + c * a₀, b₁ + c * a₁)` and leaves `DF` invariant.
   - Additivity in weight coefficients `(b₀, b₁)`.
   - Product test configurations: `DF` negates under `(b₀, b₁) ↦ (-b₀, -b₁)`,
     so `K`-semistability (`DF ≥ 0` for both directions) forces `DF = 0`.
2. Weighted barycenter criterion: for a finite index set `s`, positive weights
   `μ : ι → ℝ` (`0 < ∑_{i ∈ s} μ i`), and positions `x : ι → ℝ`, there is a
   unique `b : ℝ` with `∑_{i ∈ s} μ i * (x i - b) = 0`, namely
   `b = (∑_{i ∈ s} μ i * x i) / (∑_{i ∈ s} μ i)`; in particular, the linear
   Futaki functional vanishes iff `b = 0`.

What is not formalized: defining spherical varieties `G/H`, test configurations
as flat `ℂ^*`-equivariant degenerations, or Delcroix's K-stability theorem.

Credit: @yhay81
-/

namespace OMA.S_mo_195742

theorem main : (let DF : ℝ → ℝ → ℝ → ℝ → ℝ := fun a0 a1 b0 b1 ↦ (a1 * b0 - a0 * b1) / a0 ^ 2; ∀ a0 a1 b0 b1 b0' b1' c : ℝ, a0 ≠ 0 → DF a0 a1 (b0 + c * a0) (b1 + c * a1) = DF a0 a1 b0 b1 ∧ DF a0 a1 (b0 + b0') (b1 + b1') = DF a0 a1 b0 b1 + DF a0 a1 b0' b1' ∧ DF a0 a1 (-b0) (-b1) = -DF a0 a1 b0 b1 ∧ (0 ≤ DF a0 a1 b0 b1 → 0 ≤ DF a0 a1 (-b0) (-b1) → DF a0 a1 b0 b1 = 0)) ∧ (∀ (ι : Type) (s : Finset ι) (μ x : ι → ℝ), 0 < ∑ i ∈ s, μ i → (∃! b : ℝ, ∑ i ∈ s, μ i * (x i - b) = 0) ∧ ((∑ i ∈ s, μ i * x i = 0) ↔ (∑ i ∈ s, μ i * x i) / (∑ i ∈ s, μ i) = 0)) := by sorry

end OMA.S_mo_195742
