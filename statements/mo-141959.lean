import Mathlib

open Complex

namespace OMA.S_mo_141959

/-- Four times the Levi form of u at p in direction v: the J-invariant part of the real Hessian. -/
noncomputable def levi {n : ℕ} (u : (Fin n → ℂ) → ℝ) (p v : Fin n → ℂ) : ℝ :=
  fderiv ℝ (fderiv ℝ u) p v v + fderiv ℝ (fderiv ℝ u) p (I • v) (I • v)

theorem main : (∀ (n : ℕ) (u : (Fin n → ℂ) → ℝ), ContDiff ℝ 2 u → ConvexOn ℝ Set.univ u →
      ∀ p v, 0 ≤ levi u p v) ∧
    (∃ u : (Fin 1 → ℂ) → ℝ, ContDiff ℝ 2 u ∧ (∀ p v, v ≠ 0 → 0 < levi u p v) ∧
      ¬ ConvexOn ℝ Set.univ u) := by
  sorry

end OMA.S_mo_141959
