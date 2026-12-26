import Mathlib

/-!
# Generalized eigenspace equals eigenspace: the semisimplicity criterion

Source: https://mathoverflow.net/questions/292242
Credit: @Kay0k1

The post asks whether the implication from the Tate conjecture to the semisimplicity of
the Galois action, proved by Moonen in characteristic zero, is known in positive
characteristic. In the finite field setting the relevant statement (often called S) is
that for N = Frobenius - 1 on cohomology the generalized eigenspace for eigenvalue 1 equals
the eigenspace, and the classical argument of Tate and Milne deriving it from the Tate
conjecture runs through the following linear algebra, which is what main proves for an
arbitrary endomorphism N of a vector space: (1) ker N and im N meet trivially if and only
if ker N^2 = ker N; (2) in finite dimension, ker N^2 = ker N forces the space to split as
ker N direct sum im N, so N acts semisimply at the eigenvalue 0. In the application the
trivial intersection of ker N and im N comes from the nondegeneracy of the pairing between
Tate classes supplied by the Tate conjecture together with numerical versus homological
equivalence.
Scope: this linear algebra step only. Cycle class maps, l-adic cohomology, the Tate
conjecture and the full semisimplicity of the Galois representation are not formalized,
and the characteristic p question is not decided. Weak fit, flagged.
-/

namespace OMA.S_mo_292242

theorem main :
    ∀ (K V : Type) [Field K] [AddCommGroup V] [Module K V] (f : V →ₗ[K] V),
      (LinearMap.ker f ⊓ LinearMap.range f = ⊥ ↔ LinearMap.ker (f * f) = LinearMap.ker f) ∧
      (FiniteDimensional K V → LinearMap.ker (f * f) = LinearMap.ker f →
        IsCompl (LinearMap.ker f) (LinearMap.range f)) := by
  sorry

end OMA.S_mo_292242
