import Mathlib

namespace OMA.S_mo_359710

/- Degree-zero linear shadow of symplectic self-duality. For a three-term complex with skew middle pairing and adjoint differentials, a skew isomorphism on the middle term induces a nondegenerate pairing on cycles modulo boundaries, assuming the right differential has a section. No closed derived form, stack comparison or K3 geometry is asserted. -/
theorem main :
    ∀ (K U V : Type) [Field K] [AddCommGroup U] [Module K U]
      [AddCommGroup V] [Module K V] (B : V ≃ₗ[K] (V →ₗ[K] K))
      (d : V →ₗ[K] U) (s : U →ₗ[K] V) (i : (U →ₗ[K] K) →ₗ[K] V),
      (∀ x y, B x y = -B y x) → (∀ u, d (s u) = u) →
      (∀ f, d (i f) = 0) → (∀ f x, B (i f) x = f (d x)) →
      (∀ x y, d x = 0 → d y = 0 → ∀ f g, B (x + i f) (y + i g) = B x y) ∧
      (∀ x, (∀ y, d y = 0 → B x y = 0) ↔ ∃ f, i f = x) := by
  sorry

end OMA.S_mo_359710
