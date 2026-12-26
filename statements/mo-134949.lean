import Mathlib

/-!
# Inverting `2`: Vanishing of `2`-Power Torsion and `ℚ`-Tensor Isomorphisms

Source: https://mathoverflow.net/questions/134949 (question body on the Chow
ring of a `μ₂`-gerbe `Y → X`, noting they become isomorphic after inverting `2`).

1. For any additive abelian group `A` and any `2`-power torsion element `a : A`
   (`∃ k : ℕ, 2 ^ k • a = 0`), its image `(1 : ℚ) ⊗ₜ[ℤ] a` in
   `TensorProduct ℤ ℚ A` equals `0`.
2. For any `ℤ`-linear map `f : B →ₗ[ℤ] A` whose kernel and cokernel are
   `2`-power torsion (`∀ b, f b = 0 → ∃ k, 2 ^ k • b = 0` and
   `∀ a, ∃ k b, 2 ^ k • a = f b`), the induced map
   `LinearMap.lTensor ℚ f : TensorProduct ℤ ℚ B →ₗ[ℤ] TensorProduct ℤ ℚ A` is
   **bijective**!

What is not formalized: comparing integral Chow rings of a stack `X` and a
`μ₂`-gerbe `Y → X` at the prime `2`.

Credit: @yhay81
-/

namespace OMA.S_mo_134949

theorem main : (∀ (A : Type) [AddCommGroup A] (a : A), (∃ k : ℕ, (2 ^ k) • a = 0) → TensorProduct.tmul ℤ (1 : ℚ) a = 0) ∧ (∀ (B A : Type) [AddCommGroup B] [AddCommGroup A] (f : B →ₗ[ℤ] A), (∀ b : B, f b = 0 → ∃ k : ℕ, (2 ^ k) • b = 0) → (∀ a : A, ∃ (k : ℕ) (b : B), (2 ^ k) • a = f b) → Function.Bijective (LinearMap.lTensor ℚ f)) := by sorry

end OMA.S_mo_134949
