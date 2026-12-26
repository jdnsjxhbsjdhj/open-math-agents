import Mathlib

/-!
# Compact Objects in Module Categories (Model for Voevodsky Motives)

Source: https://mathoverflow.net/questions/427893 (question body on compact
generation and compact objects of `DM(k, ℚ)`).

As a concrete algebraic model for compact objects in an additive category with
coproducts, call an `R`-module `M` compact if every `R`-linear map
`f : M →ₗ[R] DirectSum ι N` into an arbitrary direct sum of `R`-modules lands
in a finite subsum (i.e., there exists `s : Finset ι` such that for all `m : M`
and `i ∉ s`, `f m i = 0`). This statement proves:
1. Every finitely generated `R`-module (`Module.Finite R M`) is compact.
2. The zero module `PUnit` is compact.
3. Compactness is closed under finite direct sums (`M₁ × M₂`).
4. Compactness is closed under direct summands (retracts: if `p ∘ₗ i = id` on `M`
   and `N` is compact, then `M` is compact).

What is not formalized: the triangulated category `DM(k, ℚ)` of Voevodsky
motives or whether `DM(k, ℚ)` is compactly generated.

Credit: @yhay81
-/

namespace OMA.S_mo_427893

theorem main : ∀ (R : Type) [CommRing R], let isC := fun (M : Type) [AddCommGroup M] [Module R M] ↦ ∀ (ι : Type) (N : ι → Type) [∀ i, AddCommGroup (N i)] [∀ i, Module R (N i)] (f : M →ₗ[R] DirectSum ι N), ∃ s : Finset ι, ∀ (m : M) (i : ι), i ∉ s → f m i = 0; (∀ (M : Type) [AddCommGroup M] [Module R M] [Module.Finite R M], isC M) ∧ isC PUnit ∧ (∀ (M₁ M₂ : Type) [AddCommGroup M₁] [Module R M₁] [AddCommGroup M₂] [Module R M₂], isC M₁ → isC M₂ → isC (M₁ × M₂)) ∧ (∀ (M N : Type) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (incl : M →ₗ[R] N) (proj : N →ₗ[R] M), proj.comp incl = LinearMap.id → isC N → isC M) := by sorry

end OMA.S_mo_427893
