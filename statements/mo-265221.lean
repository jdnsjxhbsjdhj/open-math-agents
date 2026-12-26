import Mathlib

/- Lagrangian subgroups for rank one abelian Chern-Simons theory. The discriminant group of the form (N) is Z/N with linking pairing x y / N mod 1, and its subgroups are d Z / N Z for d dividing N. Such a subgroup is Lagrangian, meaning isotropic and equal to its own orthogonal, for some d exactly when N is a perfect square. This is the bilinear criterion for a topological boundary condition. The quadratic refinement and the extended field theory are not formalized. -/
namespace OMA.S_mo_265221

theorem main : ∀ N : ℕ, 0 < N →
    ((∃ d : ℕ, d ∣ N ∧ (∀ x y : ℕ, d ∣ x → d ∣ y → N ∣ x * y) ∧
        (∀ x : ℕ, (∀ y : ℕ, d ∣ y → N ∣ x * y) → d ∣ x)) ↔ IsSquare N) := by
  sorry

end OMA.S_mo_265221
