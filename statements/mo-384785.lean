import Mathlib

namespace OMA.S_mo_384785

/- Rational Adams splitting for two successive weights. On an extension with scalar action a on the quotient and b on the kernel, distinct scalars give unique weight-a lifts. This applies to the two-step filtration model only and does not establish purity or degeneration for a scheme. -/

theorem main :
    ∀ (V W : Type) [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
      (π : V →ₗ[ℚ] W) (ψ : V →ₗ[ℚ] V) (a b : ℚ),
      Function.Surjective π → a ≠ b →
      (∀ x, π (ψ x) = a • π x) →
      (∀ x, π x = 0 → ψ x = b • x) →
      ∀ w, ∃! x, π x = w ∧ ψ x = a • x := by
  sorry

end OMA.S_mo_384785
