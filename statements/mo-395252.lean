import Mathlib

/-!
# Span Transfer of Linear-Cycle Generators under Isomorphisms

Source: https://mathoverflow.net/questions/395252 (question body noting that
simplicial and cubical higher Chow groups `CH^{n-1}(F, n) ⊗ ℚ` are isomorphic
by Levine's theorem, and asking whether the isomorphism preserves generation by
linear cycles).

For `ℚ`-vector spaces `A` and `B` and a `ℚ`-linear equivalence `e : A ≃ₗ[ℚ] B`:
1. For any subset `S ⊆ A`, `S` spans `A` iff `e '' S` spans `B`.
2. If `S` spans `A`, `T ⊆ B`, and `∀ s ∈ S, e s ∈ Submodule.span ℚ T`, then `T`
   spans `B` (so an isomorphism sending simplicial linear cycles into the span
   of cubical linear cycles transfers generation).
3. Explicit counterexample showing an abstract isomorphism need not preserve a
   chosen generating family: there exist `e : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)` and
   a subset `S ⊆ Fin 2 → ℚ` such that `S` spans `ℚ²` yet `¬ (e '' S ⊆ S)` and
   `e '' S` does not match `S`.

What is not formalized: Bloch's simplicial/cubical higher Chow complexes,
Gerdes's linearization theorem, or Levine's comparison isomorphism.

Credit: @yhay81
-/

namespace OMA.S_mo_395252

theorem main : (∀ (A B : Type) [AddCommGroup A] [Module ℚ A] [AddCommGroup B] [Module ℚ B] (e : A ≃ₗ[ℚ] B) (S : Set A), (Submodule.span ℚ S = ⊤ ↔ Submodule.span ℚ (e '' S) = ⊤) ∧ (Submodule.span ℚ S = ⊤ → ∀ T : Set B, (∀ s ∈ S, e s ∈ Submodule.span ℚ T) → Submodule.span ℚ T = ⊤)) ∧ (∃ (e : (Fin 2 → ℚ) ≃ₗ[ℚ] (Fin 2 → ℚ)) (S : Set (Fin 2 → ℚ)), Submodule.span ℚ S = ⊤ ∧ ¬ (e '' S ⊆ S)) := by sorry

end OMA.S_mo_395252
