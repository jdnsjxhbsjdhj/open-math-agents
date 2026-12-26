import Mathlib

/-!
# Tensor Products of Free Modules and Rank Multiplicativity

Source: https://mathoverflow.net/questions/358656 (question body on Theorem 7.4
of the patching / `p`-adic Langlands paper, where completed homology is a tensor
product of a free module with the Galois representation over a local deformation
ring `R`).

This statement formalizes three exact commutative-algebra facts for any
commutative ring `R`:
1. **Tensoring a finite free module `R^r` with any `R`-module `P`:** for any
   `R`-module `M` with a basis `b : Module.Basis (Fin r) R M` and any `R`-module
   `P`, there is an `R`-linear equivalence `TensorProduct R M P ≃ₗ[R] (Fin r → P)`.
2. **Freeness and rank multiplicativity:** if `M` has basis `Fin r` and `N` has
   basis `Fin s` over `R`, then `TensorProduct R M N` admits a basis indexed by
   `Fin (r * s)`.
3. **Additivity of free rank for direct sums:** if `M` has basis `Fin r` and `N`
   has basis `Fin s` over `R`, then `M × N` admits a basis indexed by
   `Fin (r + s)`.

What is not formalized: completed homology, universal deformation rings,
formally smooth local deformation rings, or Banach representations of `GL_2(ℚ_p)`.

Credit: @yhay81
-/

namespace OMA.S_mo_358656

theorem main : (∀ (R M P : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup P] [Module R P] (r : ℕ), Module.Basis (Fin r) R M → Nonempty (TensorProduct R M P ≃ₗ[R] (Fin r → P))) ∧ (∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (r s : ℕ), Module.Basis (Fin r) R M → Module.Basis (Fin s) R N → Nonempty (Module.Basis (Fin (r * s)) R (TensorProduct R M N)) ∧ Nonempty (Module.Basis (Fin (r + s)) R (M × N))) := by sorry

end OMA.S_mo_358656
