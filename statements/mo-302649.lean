import Mathlib

/- Numerical obstruction for a partial flop. Given two curve degree functionals positive on one common class, the sign pattern after reversing one ray is feasible exactly when they are not positively proportional. No hyperkahler scheme or flop is constructed. -/
namespace OMA.S_mo_302649

theorem main : ∀ (V : Type) [AddCommGroup V] [Module ℚ V] (a b : V →ₗ[ℚ] ℚ)
    (h : V), 0 < a h → 0 < b h →
    ((∃ d : V, 0 < a d ∧ b d < 0) ↔
      ¬ ∃ c : ℚ, 0 < c ∧ ∀ d : V, b d = c * a d) := by
  sorry

end OMA.S_mo_302649
