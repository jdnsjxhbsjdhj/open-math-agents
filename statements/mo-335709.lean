import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Typeclasses.Probability
import Mathlib.Analysis.Real.Sqrt

/-!
# A joint zero-noise and zero-viscosity example on the line
Source: https://mathoverflow.net/questions/335709

Take constant advection speed a, scalar Lipschitz initial data f and
additive spatially constant noise. Use the mild solution formula:
average f(x-at+√(2νt) Z) over a standard normal Z, then add ε B(t)
since the heat and transport semigroups preserve constants. The limit
is the inviscid transport solution. The estimate is uniform over the
whole line and a compact time interval for each bounded noise path,
so it applies pathwise to continuous Brownian paths.

We work directly with the mild formula. The proof uses only a finite
first absolute moment of the kernel and assumes integrability of the
translations. In particular no relation between the two rates is needed.
-/

open Filter MeasureTheory
open scoped Topology

namespace OMA.S_mo_335709

theorem main : ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (f B : ℝ → ℝ) (a T L M : ℝ)
    (ν ε : ℕ → ℝ),
    0 ≤ L → Integrable Z P →
    (∀ x y, |f x - f y| ≤ L * |x - y|) →
    (∀ t ∈ Set.Icc 0 T, |B t| ≤ M) →
    (∀ n, 0 ≤ ν n) → Tendsto ν atTop (𝓝 0) → Tendsto ε atTop (𝓝 0) →
    (∀ n t, t ∈ Set.Icc 0 T → ∀ x : ℝ,
      Integrable (fun ω => f (x-a*t + Real.sqrt (2*ν n*t) * Z ω)) P) →
    let u := fun n x t =>
      (∫ ω, f (x-a*t + Real.sqrt (2*ν n*t) * Z ω) ∂P) + ε n * B t
    let r := fun n => L * Real.sqrt (2*ν n*T) * (∫ ω, |Z ω| ∂P) + |ε n| * M
    (∀ n x t, t ∈ Set.Icc 0 T → |u n x t - f (x-a*t)| ≤ r n) ∧
      ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ x t, t ∈ Set.Icc 0 T →
        |u n x t - f (x-a*t)| < δ := by
  sorry

end OMA.S_mo_335709
