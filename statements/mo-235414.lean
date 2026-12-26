import Mathlib

namespace OMA.S_mo_235414

-- Sufficient block criterion over any ring. Right modules use the opposite ring.
variable {R U V W : Type} [Ring R] [AddCommGroup U] [AddCommGroup V]
  [AddCommGroup W] [Module R U] [Module R V] [Module R W]

def system (A : U ≃ₗ[R] W) (B : V →ₗ[R] W) : U × V →ₗ[R] W :=
  A.toLinearMap.coprod B

theorem main :
    ∀ (R U V W : Type) [Ring R] [AddCommGroup U] [AddCommGroup V]
      [AddCommGroup W] [Module R U] [Module R V] [Module R W]
      (A : U ≃ₗ[R] W) (B : V →ₗ[R] W),
      Nonempty (LinearMap.ker (system A B) ≃ₗ[R] V) := by
  sorry

end OMA.S_mo_235414
