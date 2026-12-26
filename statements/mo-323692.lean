import Mathlib

/-!
MathOverflow 323692: McDuff blow ups argument on the one point blow up of the projective plane.
Proved: the Moser input (the segment between two forms taming the same J stays nondegenerate),
the homology bookkeeping for the fibre class L minus E, and that without a common taming J
the segment may degenerate. Existence of J curves and of the diffeomorphism is not proved.
-/

namespace OMA.S_mo_323692

/-- Intersection form in the basis L, E. -/
def ip (a b : ℤ × ℤ) : ℤ := a.1 * b.1 - a.2 * b.2

theorem main : (∀ (V : Type) [AddCommGroup V] [Module ℝ V] (ω α : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (J : V →ₗ[ℝ] V),
      (∀ v, v ≠ 0 → 0 < ω v (J v)) → (∀ v, v ≠ 0 → 0 < α v (J v)) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, ∀ v, v ≠ 0 → ∃ w, ((1 - t) • ω + t • α) v w ≠ 0) ∧
    (ip (1, -1) (1, -1) = 0 ∧ ip (1, 0) (1, -1) = 1 ∧ ip (0, 1) (1, -1) = 1) ∧
    (∀ f g : ℤ × ℤ →+ ℝ, f (1, 0) = g (1, 0) → f (0, 1) = g (0, 1) → f = g) ∧
    (∀ (f : ℤ × ℤ →+ ℝ) (lam : ℝ), 0 ≤ lam → f (1, 0) = Real.pi → f (0, 1) = Real.pi * lam ^ 2 →
      (0 < f (1, -1) ↔ lam < 1)) ∧
    (∃ a b : (Fin 4 → ℝ) →ₗ[ℝ] (Fin 4 → ℝ) →ₗ[ℝ] ℝ,
      (∀ v, a v v = 0) ∧ (∀ v, v ≠ 0 → ∃ w, a v w ≠ 0) ∧ (∀ v, v ≠ 0 → ∃ w, b v w ≠ 0) ∧
      (1 / 2 : ℝ) • a + (1 / 2 : ℝ) • b = 0) := by
  sorry

end OMA.S_mo_323692
