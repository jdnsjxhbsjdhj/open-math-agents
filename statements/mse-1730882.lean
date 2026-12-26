import Mathlib

/-!
# Fundamental Theorem of Galois Theory for Finite Galois Extensions

Source: https://math.stackexchange.com/questions/1730882/open-problems-in-galois-theory-other-than-the-igp
(title only; thread body is not cached locally; formalizes the foundational
theorem of finite Galois theory).

For any finite-dimensional Galois extension `E / F`:
1. Order equality: `Nat.card (E ≃ₐ[F] E) = Module.finrank F E`.
2. Order-reversing Galois correspondence:
   `Nonempty (IntermediateField F E ≃o (Subgroup (E ≃ₐ[F] E))ᵒᵈ)`.
3. Double-dual closures:
   - `IntermediateField.fixedField K.fixingSubgroup = K` for every `K : IntermediateField F E`,
   - `(IntermediateField.fixedField H).fixingSubgroup = H` for every `H : Subgroup (E ≃ₐ[F] E)`.

What is not formalized: the Inverse Galois Problem or open problems in Galois
theory beyond the fundamental theorem.

Credit: @yhay81
-/

namespace OMA.S_mse_1730882

theorem main : ∀ (F E : Type) [Field F] [Field E] [Algebra F E] [FiniteDimensional F E] [IsGalois F E], Nat.card (E ≃ₐ[F] E) = Module.finrank F E ∧ Nonempty (IntermediateField F E ≃o (Subgroup (E ≃ₐ[F] E))ᵒᵈ) ∧ (∀ K : IntermediateField F E, IntermediateField.fixedField K.fixingSubgroup = K) ∧ (∀ H : Subgroup (E ≃ₐ[F] E), (IntermediateField.fixedField H).fixingSubgroup = H) := by sorry

end OMA.S_mse_1730882
