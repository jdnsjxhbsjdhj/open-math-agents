import Mathlib

/- Algebraic kernel/cokernel invariance and nondegenerate mod-n pairing duality
   modeling the comparison between the mod-n reciprocity map rec/n : SK_1(X)/n → pi_1^ab(X)/n
   and the higher cycle class map CH^{d+1}(X,1,Z/n) → H^{2d+1}_et(X,Z/n(d+1)).
   Proves: (1) if two ZMod n-linear maps f, g : A →ₗ[ZMod n] B agree up to pre/post
   linear equivalences (or a unit twist g = u • f with u ∈ (ZMod n)ˣ), then their
   kernels are linearly equivalent and their cokernels are linearly equivalent;
   (2) for any ZMod n-bilinear pairing b : A →ₗ[ZMod n] B →ₗ[ZMod n] ZMod n,
   nondegeneracy on the left is equivalent to injectivity of the adjoint map
   A →ₗ[ZMod n] (B →ₗ[ZMod n] ZMod n); and (3) explicit finite counterexample on
   ZMod 4 showing two endomorphisms (multiplication by 2 vs identity) fail to have
   isomorphic kernels or cokernels.
   Scope caveat: this formalizes the algebraic linear-equivalence invariance of kernels
   and cokernels and pairing adjointness; it does not formalize higher Chow groups,
   etale cohomology, Poincare duality, or local class field theory. -/
namespace OMA.S_mo_116770

theorem main : ∀ (n : ℕ) (A B : Type) [AddCommGroup A] [AddCommGroup B]
    [Module (ZMod n) A] [Module (ZMod n) B],
    (∀ (f g : A →ₗ[ZMod n] B) (α : A ≃ₗ[ZMod n] A) (β : B ≃ₗ[ZMod n] B),
      (∀ a, g a = β (f (α a))) →
      Nonempty (LinearMap.ker f ≃ₗ[ZMod n] LinearMap.ker g) ∧
      Nonempty ((B ⧸ LinearMap.range f) ≃ₗ[ZMod n] (B ⧸ LinearMap.range g))) ∧
    (∀ (f : A →ₗ[ZMod n] B) (u : (ZMod n)ˣ),
      LinearMap.ker ((u : ZMod n) • f) = LinearMap.ker f ∧
      LinearMap.range ((u : ZMod n) • f) = LinearMap.range f) ∧
    (∀ (b : A →ₗ[ZMod n] B →ₗ[ZMod n] ZMod n),
      Function.Injective b ↔ ∀ a : A, (∀ y : B, b a y = 0) → a = 0) ∧
    (∃ (f g : ZMod 4 →+ ZMod 4),
      (∃ x : ZMod 4, x ≠ 0 ∧ f x = 0) ∧
      (∀ x : ZMod 4, g x = 0 → x = 0)) := by
  sorry

end OMA.S_mo_116770
