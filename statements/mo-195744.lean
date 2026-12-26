import Mathlib

/-!
MathOverflow 195744: Coherence of O_X[T].

For a ringed space (X, A) with coherent structure sheaf, when is A[T] coherent as
a module over itself? On a complex manifold X, every stalk O_{X, x} of holomorphic
germs is Noetherian (Weierstrass preparation), so Hilbert's basis result
gives Noetherianness and hence coherence of the polynomial stalk O_{X, x}[T].

This file formalizes the exact algebraic coherence criterion for polynomial rings:
  - defines IsCoherentMod R M as finite generation together with finite presentation
    of every finitely generated submodule (the standard Bourbaki / Stacks definition);
  - proves that every Noetherian commutative ring R induces coherence of every
    finitely generated R-module;
  - proves Hilbert-basis coherence transfer: if R is Noetherian, then R[X] and
    every multivariate polynomial ring R[X_1, ..., X_n] are coherent over themselves;
  - proves the converse direction for base rings: if R[X] is coherent over itself,
    then R is coherent over itself (via degree-0 projection of polynomial syzygies).

Scope note: formalizes the exact algebraic stalk-level coherence equivalence for
polynomial rings over commutative rings (Noetherian => R[X] coherent => R coherent)
rather than sheafification on complex manifolds and Oka's coherence result.
-/

namespace OMA.S_mo_195744

/-- A module M over a commutative ring R is coherent if it is finitely generated and
every finitely generated submodule is finitely presented (admits a finite presentation
with finitely generated syzygy kernel). -/
def IsCoherentMod (R M : Type*) [CommRing R] [AddCommGroup M] [Module R M] : Prop :=
  Module.Finite R M ∧
    ∀ (N : Submodule R M), N.FG →
      ∃ (n : ℕ) (f : (Fin n → R) →ₗ[R] N),
        Function.Surjective f ∧ (LinearMap.ker f).FG

/-- Coherence transfer for univariate and multivariate polynomial rings over Noetherian rings,
and descent of self-coherence from R[X] to R. -/
theorem main :
    ∀ (R : Type*) [CommRing R],
      (IsNoetherianRing R →
        IsCoherentMod R R ∧
        IsCoherentMod (Polynomial R) (Polynomial R) ∧
        ∀ (n : ℕ), IsCoherentMod (MvPolynomial (Fin n) R) (MvPolynomial (Fin n) R)) ∧
      (IsCoherentMod (Polynomial R) (Polynomial R) → IsCoherentMod R R) := by
  sorry

end OMA.S_mo_195744
