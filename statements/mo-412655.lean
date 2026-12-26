import Mathlib

/- Algebraic part of the modular expectation criterion. For a faithful functional and a state-preserving left module projection onto a star subalgebra, invariance under a state-preserving star automorphism is equivalent to commutation with the projection. Apply separately at each modular time. Existence of the expectation and reduction of factor types are outside the scope. -/
namespace OMA.S_mo_412655

theorem main : ∀ (M : Type) [Ring M] [StarRing M] (N : Set M)
    (φ : M → ℂ) (E σ : M → M), (∀ x y, φ (x-y) = φ x - φ y) →
    (∀ x, φ (star x * x) = 0 → x = 0) →
    (∀ x y, x ∈ N → y ∈ N → x-y ∈ N) → (∀ x ∈ N, star x ∈ N) →
    (∀ x, E x ∈ N) → (∀ x ∈ N, E x = x) →
    (∀ n ∈ N, ∀ x, E (n*x) = n*E x) → (∀ x, φ (E x) = φ x) →
    Function.Surjective σ → (∀ x y, σ (x*y) = σ x * σ y) → (∀ x, φ (σ x) = φ x) →
    (σ '' N = N ↔ ∀ x, E (σ x) = σ (E x)) := by sorry

end OMA.S_mo_412655
