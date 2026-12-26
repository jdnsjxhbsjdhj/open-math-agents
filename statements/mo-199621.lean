import Mathlib

/-!
# Ideal-Weighted Submodules `I • M` and Equivalence of Cuspidal Filtrations

Source: https://mathoverflow.net/questions/199621 (question body on Skinner and
Urban's "The Main Conjecture for `GL(2)`", Section 5.5.3, identifying the
cuspidal forms `M_k^{n,0}` on a toroidal compactification with
`H⁰(X*, π_* ω_k ⊗ I⁰)` on the minimal compactification).

This statement formalizes three exact module-theoretic facts underlying the
identification of boundary-vanishing sections under pushforward `π_*`:
1. **Linear maps preserve `I • M`:** for any commutative ring `R`, ideal
   `I : Ideal R`, `R`-modules `M, N`, and `R`-linear map `φ : M →ₗ[R] N`,
   we have `Submodule.map φ (I • ⊤) ≤ I • ⊤` (equivalently
   `I • (⊤ : Submodule R M) ≤ (I • ⊤).comap φ`).
2. **Exactness under injective pushforward (`H⁰(X̄, ω) ↪ H⁰(X*, π_* ω)`):** if
   `φ : M →ₗ[R] N` is injective and `∀ n ∈ (I • ⊤ : Submodule R N), n ∈ LinearMap.range φ → ∃ m ∈ (I • ⊤ : Submodule R M), φ m = n`,
   then `φ` restricts to an `R`-linear equivalence
   `(I • ⊤ : Submodule R M) ≃ₗ[R] (LinearMap.range φ ⊓ (I • ⊤ : Submodule R N) : Submodule R N)`.
3. **Boundary-vanishing kernel on sections over a product ring:** for a ring
   `A` and ideal `I : Ideal A` (the boundary ideal of `X*`), the kernel of the
   canonical restriction `A →+* A ⧸ I` is exactly `I`, and for any `A`-module
   `M` the submodule `I • (⊤ : Submodule A M)` vanishes modulo `I`
   (`∀ m ∈ I • ⊤, (Submodule.Quotient.mk m : M ⧸ (I • (⊤ : Submodule A M))) = 0`).

What is not formalized: toroidal/minimal compactifications of unitary Shimura
varieties, coherent sheaves `π_* ω_k`, or Koecher's principle.

Credit: @yhay81
-/

namespace OMA.S_mo_199621

theorem main : (∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (I : Ideal R) (φ : M →ₗ[R] N), Submodule.map φ (I • ⊤) ≤ I • ⊤) ∧ (∀ (R M N : Type) [CommRing R] [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (I : Ideal R) (φ : M →ₗ[R] N), Function.Injective φ → (∀ n ∈ (I • ⊤ : Submodule R N), n ∈ LinearMap.range φ → ∃ m ∈ (I • ⊤ : Submodule R M), φ m = n) → Nonempty ((I • ⊤ : Submodule R M) ≃ₗ[R] (LinearMap.range φ ⊓ (I • ⊤ : Submodule R N) : Submodule R N))) ∧ (∀ (A M : Type) [CommRing A] [AddCommGroup M] [Module A M] (I : Ideal A), RingHom.ker (Ideal.Quotient.mk I) = I ∧ ∀ m ∈ (I • ⊤ : Submodule A M), (Submodule.Quotient.mk m : M ⧸ (I • (⊤ : Submodule A M))) = 0) := by sorry

end OMA.S_mo_199621
