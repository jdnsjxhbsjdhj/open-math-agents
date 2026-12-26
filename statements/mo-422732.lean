import Mathlib

/-!
# Formal functions: completion of cohomology against the limit of the reductions

Source: https://mathoverflow.net/questions/422732
Credit: @Kay0k1

For a three term complex M, N, P over a Noetherian ring with N and P finite, and any ideal I, the
I-adic completion of the middle cohomology is the inverse limit of the middle cohomologies of the
reductions modulo the powers of I.
-/

namespace OMA.S_mo_422732

theorem main :
    ∀ (A : Type) [CommRing A] [IsNoetherianRing A] (I : Ideal A)
      (M N P : Type) [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N]
      [AddCommGroup P] [Module A P] [Module.Finite A N] [Module.Finite A P]
      (f : M →ₗ[A] N) (g : N →ₗ[A] P), g.comp f = 0 →
      (∃ c : ℕ, ∀ (n : ℕ) (x : N), g x ∈ (I ^ (n + c) • ⊤ : Submodule A P) →
        ∃ y : N, g y = 0 ∧ x - y ∈ (I ^ n • ⊤ : Submodule A N)) ∧
      (∃ c : ℕ, ∀ (n : ℕ) (x : N), g x = 0 →
        x ∈ LinearMap.range f ⊔ (I ^ (n + c) • ⊤ : Submodule A N) →
        x ∈ LinearMap.range f ⊔ I ^ n • LinearMap.ker g) ∧
      (∀ x : ℕ → N, (∀ n, g (x n) ∈ (I ^ n • ⊤ : Submodule A P)) →
        (∀ n, x (n + 1) - x n ∈ LinearMap.range f ⊔ (I ^ n • ⊤ : Submodule A N)) →
        ∃ z : ℕ → N, (∀ n, g (z n) = 0) ∧
          (∀ n, z (n + 1) - z n ∈ LinearMap.range f ⊔ I ^ n • LinearMap.ker g) ∧
          (∀ n, z n - x n ∈ LinearMap.range f ⊔ (I ^ n • ⊤ : Submodule A N))) ∧
      (∀ z : ℕ → N, (∀ n, g (z n) = 0) →
        (∀ n, z (n + 1) - z n ∈ LinearMap.range f ⊔ I ^ n • LinearMap.ker g) →
        (∀ n, z n ∈ LinearMap.range f ⊔ (I ^ n • ⊤ : Submodule A N)) →
        ∀ n, z n ∈ LinearMap.range f ⊔ I ^ n • LinearMap.ker g) := by
  sorry

end OMA.S_mo_422732
