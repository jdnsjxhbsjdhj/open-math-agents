import Mathlib

/-!
# Mukai–Hodge Weights and Integral Descent of Rational Lattice Isomorphisms

Source: https://mathoverflow.net/questions/225763 (question body defining
`H̃^0(X) = ⊕ H^{2i}(X)(i)` and `H̃^1(X) = ⊕ H^{2i+1}(X)(i)` and asking whether
a rational Hodge isomorphism `Φ : H̃^*_ℚ(X) ≃ H̃^*_ℚ(Y)` always descends to an
integral isomorphism `H̃^*(X) ≃ H̃^*(Y)`).

This statement formalizes:
1. Tate-twist weight parity: for all `i : ℕ`, `2 * i - 2 * i = 0` (even Mukai
   degree has weight `0`) and `(2 * i + 1) - 2 * i = 1` (odd Mukai degree has
   weight `1`).
2. Integral descent criterion: for `ℤ`-modules `L₁, L₂` embedded injectively
   into `ℚ`-vector spaces `V₁, V₂` via `ι₁, ι₂` and a `ℚ`-linear equivalence
   `Φ : V₁ ≃ₗ[ℚ] V₂`, there exists a `ℤ`-linear equivalence `ψ : L₁ ≃ₗ[ℤ] L₂`
   with `ι₂ (ψ x) = Φ (ι₁ x)` iff `Φ(ι₁(L₁)) ⊆ ι₂(L₂)` and
   `Φ⁻¹(ι₂(L₂)) ⊆ ι₁(L₁)`.
3. Explicit failure of integral descent: the `ℚ`-linear automorphism
   `Φ(x₀, x₁) = (x₀ + x₁, x₀ - x₁)` of `ℚ²` preserves `ℤ²` forward and scales
   the Euclidean quadratic form by `2`, yet does not descend to `ℤ² ≃ₗ[ℤ] ℤ²`
   because `Φ⁻¹(1, 0) = (1/2, 1/2) ∉ ℤ²`.

What is not formalized: derived equivalences of smooth projective complex
varieties or integral Mukai–Hodge structures on `D^b(X)`.

Credit: @yhay81
-/

namespace OMA.S_mo_225763

theorem main : (∀ i : ℕ, (2 * i : ℤ) - 2 * i = 0 ∧ (2 * i + 1 : ℤ) - 2 * i = 1) ∧ (∀ (L₁ L₂ V₁ V₂ : Type) [AddCommGroup L₁] [AddCommGroup L₂] [AddCommGroup V₁] [Module ℚ V₁] [AddCommGroup V₂] [Module ℚ V₂] (ι₁ : L₁ →ₗ[ℤ] V₁) (ι₂ : L₂ →ₗ[ℤ] V₂) (Φ : V₁ ≃ₗ[ℚ] V₂), Function.Injective ι₁ → Function.Injective ι₂ → ((∃ ψ : L₁ ≃ₗ[ℤ] L₂, ∀ x : L₁, ι₂ (ψ x) = Φ (ι₁ x)) ↔ (∀ x : L₁, Φ (ι₁ x) ∈ Set.range ι₂) ∧ (∀ y : L₂, Φ.symm (ι₂ y) ∈ Set.range ι₁))) ∧ (∃ Φ : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ), (∀ v : Fin 2 → ℚ, Φ v 0 ^ 2 + Φ v 1 ^ 2 = 2 * (v 0 ^ 2 + v 1 ^ 2)) ∧ (∀ x : Fin 2 → ℤ, (fun i ↦ (Φ (fun j ↦ (x j : ℚ)) i)) ∈ Set.range (fun (y : Fin 2 → ℤ) i ↦ (y i : ℚ))) ∧ ¬ ∃ ψ : (Fin 2 → ℤ) ≃ₗ[ℤ] (Fin 2 → ℤ), ∀ x : Fin 2 → ℤ, (fun i ↦ ((ψ x i : ℤ) : ℚ)) = Φ (fun j ↦ (x j : ℚ))) := by sorry

end OMA.S_mo_225763
