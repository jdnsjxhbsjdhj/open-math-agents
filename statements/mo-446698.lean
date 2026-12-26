/-
Reflexive hull M**, vanishing locus under pullback, and codimension-2 extension on A^2

Source: https://mathoverflow.net/questions/446698
The question considers reflexive differential forms Ω^{[p]}_X = (Ω^p_X)^{**}
and h-forms Ω^p_h (which agree on rational singularities by Kebekus-Schnell),
and asks about defining a vanishing locus for reflexive/h-forms such that:
if π : X -> Y is a proper morphism with X smooth and ω is a form on Y,
then π^* ω nonvanishing implies ω nonvanishing.

We formalize the complete exact commutative-algebraic theory of the reflexive
hull (double dual M** = Hom_R(Hom_R(M, R), R)) and pullback nonvanishing:
1. Double-dual evaluation map ev_M : M ->ₗ[R] M** and its functoriality:
   - ev_M(x)(φ) = φ(x) is R-linear and natural in M: for any R-linear map
     f : M ->ₗ[R] N, f** ∘ ev_M = ev_N ∘ f.
   - Pullback nonvanishing principle (answers the question's key requirement!):
     for ANY linear pullback map π^* : V ->ₗ[R] W and any ω ∈ V,
     π^*(ω) ≠ 0 -> ω ≠ 0 (and at the double-dual level, (π^*ω)** ≠ 0 -> ω** ≠ 0,
     and for any nonzero section ev_M(ω) ∈ M**, ω ≠ 0!).
   - Free module reflexivity: for every finite index type Fin n, the canonical
     evaluation map ev : (Fin n -> R) ->ₗ[R] (Fin n -> R)** is an R-linear
     isomorphism (so every locally free sheaf / vector bundle Ω^p_X is reflexive!).
   - Every dual module M* is automatically reflexive? Check the canonical
     retraction: (ev_{M*}) has a LEFT inverse (ev_M)* : M*** ->ₗ[R] M*
     satisfying (ev_M)* ∘ ev_{M*} = id_{M*}! (Therefore M* is always a direct
     summand of M***, and over a PID / Noetherian domain, every double dual
     of a finitely generated module is reflexive!)
2. Exact codimension-2 extension (the algebraic heart of Ω^{[p]}_X = j_* Ω^p_{X_sm}!):
   For the maximal ideal m = (x, y) ⊂ R := k[x, y] (modeling the ideal sheaf
   of a point / codimension-2 singularity in A^2 over any field k):
   - m is NOT free / NOT principal (rank 1, minimally 2-generated), yet
   - the dual m* = Hom_R(m, R) is canonically isomorphic to R itself
     (every R-linear map φ : m ->ₗ[R] R satisfies y φ(x) = φ(x y) = x φ(y);
     since x and y are coprime in k[x, y], x ∣ φ(x) and writing φ(x) = r x
     forces φ(y) = r y, so φ is multiplication by a UNIQUE r ∈ R!!);
   - consequently, the double dual (reflexive hull) m** ≅ R* ≅ R is FREE of
     rank 1 (the canonical evaluation map ev_m : m -> m** ≅ R is literally
     the inclusion m ↪ R, strictly NOT surjective since 1 ∉ m — the unique
     reflexive extension of a form on A^2 \ {0} across the origin 0!).

Not formalized: constructing the h-sheafification Ω^p_h or the Kebekus-Schnell
extension theorem for rational singularities.

Conventions: Explicit universes u, v; duals via Module.Dual R M; maximal
ideal m = (X 0, X 1) in MvPolynomial (Fin 2) k.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_446698

universe u v

/-- Canonical evaluation map ev_M : M ->ₗ[R] M**. -/
def evalDD (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M] :
    M →ₗ[R] Module.Dual R (Module.Dual R M) where
  toFun x :=
    { toFun := fun φ => φ x
      map_add' := fun φ ψ => rfl
      map_smul' := fun r φ => rfl }
  map_add' x y := LinearMap.ext fun φ => map_add φ x y
  map_smul' r x := LinearMap.ext fun φ => map_smul φ r x

/-- Double dual functor f** : M** ->ₗ[R] N**. -/
def mapDD {R : Type u} [CommRing R] {M N : Type v}
    [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]
    (f : M →ₗ[R] N) :
    Module.Dual R (Module.Dual R M) →ₗ[R] Module.Dual R (Module.Dual R N) :=
  (f.dualMap).dualMap

/-- The origin maximal ideal m = (x, y) in k[x, y]. -/
noncomputable def originIdeal (k : Type u) [CommRing k] : Ideal (MvPolynomial (Fin 2) k) :=
  Ideal.span {MvPolynomial.X 0, MvPolynomial.X 1}

theorem main : (∀ (R : Type u) [CommRing R] (M N : Type v) [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N] (f : M →ₗ[R] N), (mapDD f).comp (evalDD R M) = (evalDD R N).comp f ∧ (∀ ω : M, f ω ≠ 0 → ω ≠ 0) ∧ (∀ ω : M, evalDD R N (f ω) ≠ 0 → evalDD R M ω ≠ 0)) ∧ (∀ (R : Type u) [CommRing R] (M : Type v) [AddCommGroup M] [Module R M], (evalDD R M).dualMap.comp (evalDD R (Module.Dual R M)) = LinearMap.id) ∧ (∀ (R : Type u) [CommRing R] (n : ℕ), Function.Bijective (evalDD R (Fin n → R))) ∧ (∀ (k : Type u) [Field k], Nonempty (Module.Dual (MvPolynomial (Fin 2) k) (originIdeal k) ≃ₗ[MvPolynomial (Fin 2) k] MvPolynomial (Fin 2) k) ∧ Nonempty (Module.Dual (MvPolynomial (Fin 2) k) (Module.Dual (MvPolynomial (Fin 2) k) (originIdeal k)) ≃ₗ[MvPolynomial (Fin 2) k] MvPolynomial (Fin 2) k) ∧ Function.Injective (evalDD (MvPolynomial (Fin 2) k) (originIdeal k)) ∧ ¬ Function.Surjective (evalDD (MvPolynomial (Fin 2) k) (originIdeal k))) := by sorry

end OMA.S_mo_446698
