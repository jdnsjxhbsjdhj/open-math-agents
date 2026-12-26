import Mathlib

/-!
# Rank-`1` Local Systems on an Elliptic Curve: `Hom(ℤ², A) ≃* A × A`

Source: https://mathoverflow.net/questions/129072 (question body noting that
the group `LS(E)` of line bundles with flat connection on an elliptic curve is
analytically the space of `1`-dimensional representations of `π_1(E) ≅ ℤ²`,
i.e., `LS(E) ≅ ℂˣ × ℂˣ`).

This statement formalizes two exact group-theoretic pillars:
1. **Canonical isomorphism `Hom(π_1(E), A) ≃* A × A`:** for every commutative
   group `A` (in particular `A = ℂˣ`), evaluating a monoid homomorphism
   `φ : Multiplicative (ℤ × ℤ) →* A` on the two generators `(1, 0)` and `(0, 1)`
   defines a multiplicative group isomorphism
   `(Multiplicative (ℤ × ℤ) →* A) ≃* A × A` (with inverse sending `(u, v)` to
   `⟨(m, n)⟩ ↦ u ^ m * v ^ n`).
2. **Unitary subgroup in `ℂˣ × ℂˣ`:** the subset of pairs `(u, v) : ℂˣ × ℂˣ`
   satisfying `‖(u : ℂ)‖ = 1 ∧ ‖(v : ℂ)‖ = 1` contains `(1, 1)` and is closed
   under multiplication and inversion, and any corresponding character `φ` maps
   every element of `Multiplicative (ℤ × ℤ)` into the unit circle.

What is not formalized: the Riemann–Hilbert correspondence, universal vector
extensions, or rigid analytic models over `ℚ_p`.

Credit: @yhay81
-/

namespace OMA.S_mo_129072

theorem main : (∀ (A : Type) [CommGroup A], Nonempty ((Multiplicative (ℤ × ℤ) →* A) ≃* A × A) ∧ (∀ φ ψ : Multiplicative (ℤ × ℤ) →* A, (φ (Multiplicative.ofAdd (1, 0)), φ (Multiplicative.ofAdd (0, 1))) = (ψ (Multiplicative.ofAdd (1, 0)), ψ (Multiplicative.ofAdd (0, 1))) → φ = ψ)) ∧ ((‖((1 : ℂˣ) : ℂ)‖ = 1 ∧ ‖((1 : ℂˣ) : ℂ)‖ = 1) ∧ ∀ (u v : ℂˣ) (m n : ℤ), ‖(u : ℂ)‖ = 1 → ‖(v : ℂ)‖ = 1 → ‖((u ^ m * v ^ n : ℂˣ) : ℂ)‖ = 1 ∧ ‖((u⁻¹ : ℂˣ) : ℂ)‖ = 1) := by sorry

end OMA.S_mo_129072
