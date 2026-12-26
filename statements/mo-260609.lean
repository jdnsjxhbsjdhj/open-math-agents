import Mathlib

namespace OMA.S_mo_260609

/-- Naturality of a family of permutations of the fibre functor A ↦ Hom_K(A, Ω) on finite
K-algebras: for every K-algebra map f : A → B the square with precomposition by f commutes. -/
def IsNatural (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω]
    (T : ∀ (A : Type) [CommRing A] [Algebra K A] [Module.Finite K A], Equiv.Perm (A →ₐ[K] Ω)) :
    Prop :=
  ∀ (A B : Type) [CommRing A] [Algebra K A] [Module.Finite K A]
    [CommRing B] [Algebra K B] [Module.Finite K B] (f : A →ₐ[K] B) (φ : B →ₐ[K] Ω),
    T A (φ.comp f) = (T B φ).comp f

/-- Galois groups as automorphisms of a fibre functor. For an algebraic extension Ω / K
(for instance a separable closure, giving the absolute Galois group), natural automorphisms of
the fibre functor A ↦ Hom_K(A, Ω) on finite commutative K-algebras correspond bijectively to
K-automorphisms of Ω acting by postcomposition. -/
theorem main : ∀ (K Ω : Type) [Field K] [Field Ω] [Algebra K Ω] [Algebra.IsAlgebraic K Ω]
    (T : ∀ (A : Type) [CommRing A] [Algebra K A] [Module.Finite K A], Equiv.Perm (A →ₐ[K] Ω)),
    IsNatural K Ω T ↔
      ∃! σ : Ω ≃ₐ[K] Ω, ∀ (A : Type) [CommRing A] [Algebra K A] [Module.Finite K A]
        (φ : A →ₐ[K] Ω), T A φ = (σ : Ω →ₐ[K] Ω).comp φ := by
  sorry

end OMA.S_mo_260609
