import Mathlib

/-!
# Functoriality and Divisibility Vanishing of `ℓ`-adic Completions

Source: https://mathoverflow.net/questions/430428 (question body asking for a
natural specialization map on `ℓ`-adic completions of étale `K`-theory
`K^{ét}(X_s̄)^∧_ℓ → K^{ét}(X_t̄)^∧_ℓ` when `ℓ` is invertible on `S`).

Abstracting the `ℓ`-adic completion of an abelian group (`ℤ`-module) `M` via
Mathlib's `AdicCompletion (Ideal.span {(ℓ : ℤ)}) M`:
1. Every homomorphism `f : M →ₗ[ℤ] N` induces a functorial map on `ℓ`-adic
   completions `AdicCompletion.map I f`, preserving identities and compositions.
2. Naturality: `AdicCompletion.map I f` commutes with the canonical map
   `AdicCompletion.of I`.
3. `ℓ`-divisibility vanishing: if `ℓ` acts surjectively on `M` (for instance,
   an `ℓ`-divisible `K`-theory group), then `AdicCompletion I M` is trivial
   (subsingleton).
4. Kernel/injectivity: `AdicCompletion.of I M` is injective iff `M` is
   `I`-adically Hausdorff.

What is not formalized: constructing étale `K`-theory of schemes or the
specialization morphism on `K^{ét}(X_s̄)`.

Credit: @yhay81
-/

namespace OMA.S_mo_430428

theorem main : ∀ (ℓ : ℕ), let I : Ideal ℤ := Ideal.span {(ℓ : ℤ)}; (∀ (M : Type) [AddCommGroup M] [Module ℤ M], (∀ x : AdicCompletion I M, AdicCompletion.map I (LinearMap.id : M →ₗ[ℤ] M) x = x) ∧ (Function.Injective (AdicCompletion.of I M) ↔ IsHausdorff I M) ∧ ((∀ m : M, ∃ y : M, (ℓ : ℤ) • y = m) → Subsingleton (AdicCompletion I M))) ∧ (∀ (M N P : Type) [AddCommGroup M] [Module ℤ M] [AddCommGroup N] [Module ℤ N] [AddCommGroup P] [Module ℤ P] (f : M →ₗ[ℤ] N) (g : N →ₗ[ℤ] P), (∀ x : AdicCompletion I M, AdicCompletion.map I (g.comp f) x = AdicCompletion.map I g (AdicCompletion.map I f x)) ∧ (∀ m : M, AdicCompletion.map I f (AdicCompletion.of I M m) = AdicCompletion.of I N (f m))) := by sorry

end OMA.S_mo_430428
