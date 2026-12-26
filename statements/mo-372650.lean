import Mathlib

/- Dolbeault versus L2 cohomology on the Stein manifold C with its flat metric, in bidegree
   (0,1). There is a smooth compactly supported function f such that the form f dzbar is
   dbar exact in the smooth category (its Dolbeault class vanishes) but has no primitive which
   is square integrable. So the comparison map from L2 cohomology to Dolbeault cohomology has a
   nonzero kernel. The obstruction is the total integral of f: every compactly supported
   continuous f with nonzero integral has no continuously differentiable L2 solution. -/
namespace OMA.S_mo_372650

open MeasureTheory

/-- The dbar derivative of a function on C. -/
noncomputable def dbar (u : ℂ → ℂ) (z : ℂ) : ℂ :=
  (fderiv ℝ u z 1 + Complex.I * fderiv ℝ u z Complex.I) / 2

theorem main :
    (∀ u : ℂ → ℂ, ContDiff ℝ 1 u → HasCompactSupport (dbar u) → ∫ z, dbar u z ≠ 0 →
      ¬ MemLp u 2 volume) ∧
    (∃ f u₀ : ℂ → ℂ, ContDiff ℝ (⊤ : ℕ∞) f ∧ HasCompactSupport f ∧ ∫ z, f z ≠ 0 ∧
      ContDiff ℝ (⊤ : ℕ∞) u₀ ∧ (∀ z, dbar u₀ z = f z) ∧
      ∀ u : ℂ → ℂ, ContDiff ℝ 1 u → (∀ z, dbar u z = f z) → ¬ MemLp u 2 volume) := by
  sorry

end OMA.S_mo_372650
