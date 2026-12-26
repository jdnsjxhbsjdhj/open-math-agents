import Mathlib

/-!
Source: https://mathoverflow.net/questions/231137
Credit: @Kay0k1

Conditional Chern comparison in one degree. Perfect pairings identify both homologies with full complex linear duals. Pairing compatibility and a cohomological equivalence imply homological bijectivity. No assertion of perfectness for general Frechet algebras.
-/

namespace OMA.S_mo_231137

theorem main :
  ∀ (A B C D : Type) [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
    [AddCommGroup C] [Module ℂ C] [AddCommGroup D] [Module ℂ D]
    (e : A ≃ₗ[ℂ] B) (u : C ≃ₗ[ℂ] (A →ₗ[ℂ] ℂ)) (v : D ≃ₗ[ℂ] (B →ₗ[ℂ] ℂ))
    (f : C →ₗ[ℂ] D), (∀ x y, v (f x) (e y) = u x y) → Function.Bijective f := by
  sorry

end OMA.S_mo_231137
