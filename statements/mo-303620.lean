import Mathlib

/- Unitary two dimensional TQFTs, modelled as finite dimensional commutative complex star algebras with a positive definite counit. Every such theory is a direct sum of one point theories with positive weights, the genus g invariant is the sum of the weights to the power 1 - g, all positive weights occur, and one point theories with different weights are not isomorphic. Hence there is a continuum of unitary theories with a single state on the circle. -/
namespace OMA.S_mo_303620

theorem main :
    (∀ (A : Type) [CommRing A] [Algebra ℂ A] [FiniteDimensional ℂ A] [StarRing A] [StarModule ℂ A]
      (ε : A →ₗ[ℂ] ℂ),
      (∀ a : A, a ≠ 0 → 0 < (ε (star a * a)).re ∧ (ε (star a * a)).im = 0) →
      ∃ (n : ℕ) (φ : A ≃ₐ[ℂ] (Fin n → ℂ)) (w : Fin n → ℝ),
        (∀ i, 0 < w i) ∧
        (∀ a, ε a = ∑ i, (w i : ℂ) * φ a i) ∧
        (∀ a, φ (star a) = star (φ a)) ∧
        (∃ H : A, ∀ a, ε (H * a) = LinearMap.trace ℂ A (LinearMap.mulLeft ℂ a)) ∧
        (∀ H : A, (∀ a, ε (H * a) = LinearMap.trace ℂ A (LinearMap.mulLeft ℂ a)) →
          ∀ g : ℕ, ε (H ^ g) = ∑ i, (w i : ℂ) ^ (1 - (g : ℤ)))) ∧
    (∀ (n : ℕ) (w : Fin n → ℝ), (∀ i, 0 < w i) →
      ∃ ε : (Fin n → ℂ) →ₗ[ℂ] ℂ, (∀ a, ε a = ∑ i, (w i : ℂ) * a i) ∧
        ∀ a : Fin n → ℂ, a ≠ 0 → 0 < (ε (star a * a)).re ∧ (ε (star a * a)).im = 0) ∧
    (∀ w w' : ℝ, (∃ φ : ℂ ≃ₐ[ℂ] ℂ, ∀ a, (w' : ℂ) * φ a = (w : ℂ) * a) → w = w') := by
  sorry

end OMA.S_mo_303620
