import Mathlib

/-!
# Fock algebras for distinguishable particles versus complex combinations of particle mixes

Source: https://mathoverflow.net/questions/334799

The post proposes building a Fock space for distinguishable particles as a tensor product of
complex vector spaces with N-modules, i.e. complex combinations of particle mixes, and asks
whether this route can give a Fock space. Fix a set I of particle species (modes). The
algebraic Fock space for distinguishable particles is the tensor algebra T(C^(I)), the direct
sum of all tensor powers of the one-particle space C^(I). Complex combinations of particle
mixes (multisets of species, i.e. finitely supported I to N) form MvPolynomial I C, which by
definition is the monoid algebra of the additive monoid of multisets. main states:
(1) T(C^(I)) is isomorphic, as a C-algebra, to the monoid algebra of the free monoid on I
(complex combinations of ORDERED words of particles);
(2) there is a surjective algebra map from T(C^(I)) onto the multiset algebra (forgetting
order: this is the bosonic, symmetric Fock algebra);
(3) as soon as I has two distinct species, there is no injective ring map at all from
T(C^(I)) into the multiset algebra, so complex combinations of particle mixes can never
model distinguishable particles.
-/

namespace OMA.S_mo_334799

theorem main : ∀ (I : Type),
    Nonempty (TensorAlgebra ℂ (I →₀ ℂ) ≃ₐ[ℂ] MonoidAlgebra ℂ (FreeMonoid I)) ∧
    (∃ f : TensorAlgebra ℂ (I →₀ ℂ) →ₐ[ℂ] MvPolynomial I ℂ, Function.Surjective f) ∧
    (∀ i j : I, i ≠ j →
      ¬ ∃ f : TensorAlgebra ℂ (I →₀ ℂ) →+* MvPolynomial I ℂ, Function.Injective f) := by
  sorry

end OMA.S_mo_334799
