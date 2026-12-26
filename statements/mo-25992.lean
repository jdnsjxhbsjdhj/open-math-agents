import Mathlib

/-!
# Curvature `A`-Linearity for Connections Along Commuting Derivations

Source: https://mathoverflow.net/questions/25992 (question body on the
integrable Gauss–Manin connection on de Rham cohomology `H^i_{dR}(X/S)` and
de Rham realizations of motives `T_{dR}(M/S)`).

Let `A` be a commutative `K`-algebra, `D₁, D₂ : Derivation K A A` commuting
derivations (`∀ a, D₁ (D₂ a) = D₂ (D₁ a)`), and `M` an `A`-module equipped
with additive operators `∇₁, ∇₂ : M →+ M` satisfying the Leibniz rules
`∇ᵢ(a • m) = Dᵢ(a) • m + a • ∇ᵢ(m)`. Then the curvature operator
`R(m) := ∇₁(∇₂ m) - ∇₂(∇₁ m)` is **`A`-linear** (`R(a • m) = a • R(m)`), and
in fact `R : M →ₗ[A] M`!

What is not formalized: constructing the Gauss–Manin connection on the de Rham
realization `T_{dR}(M/S)` of a motive or `1`-motive over an arbitrary base `S`.

Credit: @yhay81
-/

namespace OMA.S_mo_25992

theorem main : ∀ (K A M : Type) [CommRing K] [CommRing A] [Algebra K A] [AddCommGroup M] [Module A M] (D₁ D₂ : Derivation K A A) (L₁ L₂ : M →+ M), (∀ a : A, D₁ (D₂ a) = D₂ (D₁ a)) → (∀ (a : A) (m : M), L₁ (a • m) = D₁ a • m + a • L₁ m) → (∀ (a : A) (m : M), L₂ (a • m) = D₂ a • m + a • L₂ m) → ∀ (a : A) (m : M), L₁ (L₂ (a • m)) - L₂ (L₁ (a • m)) = a • (L₁ (L₂ m) - L₂ (L₁ m)) := by sorry

end OMA.S_mo_25992
