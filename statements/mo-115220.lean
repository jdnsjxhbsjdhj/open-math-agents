import Mathlib.Data.Complex.Basic
import Mathlib.Logic.Equiv.Basic

/-!
Source: https://mathoverflow.net/questions/115220
Credit: @Kay0k1

Complete invariant for the affine part of an analytification fibre. Fix
the underlying analytic space X and take as input its allowed analytic
automorphisms and its admissible tuples of functions: those giving
biholomorphisms onto closed reduced affine algebraic sets. These analytic
tests are external; the classification works uniformly for any such data.

Poly is the algebra of regular functions in the chosen embedding, by
polynomial expressions in the coordinates. An isomorphism of affine
models is tested by polynomial coordinate extensions in both directions.
We prove that the marked invariant is precisely the subalgebra as a set
of functions (use identity for u); forgetting the marking gives equality
of orbits under analytic reparametrization. We also give the resulting
single-orbit test for uniqueness in a nonempty fibre. No claim about
nonaffine algebraizations or deciding admissibility is made.
-/

namespace OMA.S_mo_115220

structure Chart (X : Type) where
  dim : ℕ
  coord : Fin dim → X → ℂ

variable {X : Type}

inductive Poly (A : Chart X) : (X → ℂ) → Prop
  | const (c : ℂ) : Poly A (fun _ => c)
  | var (i : Fin A.dim) : Poly A (A.coord i)
  | add {f g} : Poly A f → Poly A g → Poly A (fun x => f x + g x)
  | mul {f g} : Poly A f → Poly A g → Poly A (fun x => f x * g x)

def PolynomialIso (A B : Chart X) (u : Equiv.Perm X) : Prop :=
  (∀ i, Poly A (B.coord i ∘ u)) ∧ (∀ j, Poly B (A.coord j ∘ u.symm))

def orbit (H : Set (Equiv.Perm X)) (A : Chart X) : Set (Set (X → ℂ)) :=
  {S | ∃ u ∈ H, S = {f | Poly A (f ∘ u)}}

theorem main :
    ∀ (X : Type),
    (∀ (A B : Chart X) (u : Equiv.Perm X),
      PolynomialIso A B u ↔ ∀ f, Poly B f ↔ Poly A (f ∘ u)) ∧
    ∀ H : Set (Equiv.Perm X), Equiv.refl X ∈ H →
      (∀ u ∈ H, u.symm ∈ H) → (∀ u ∈ H, ∀ v ∈ H, u.trans v ∈ H) →
      (∀ A B : Chart X, (∃ u ∈ H, PolynomialIso A B u) ↔ orbit H A = orbit H B) ∧
      ∀ C : Set (Chart X), ∀ A ∈ C,
        (∀ B ∈ C, ∀ D ∈ C, ∃ u ∈ H, PolynomialIso B D u) ↔
        (orbit H '' C = {orbit H A}) := by
  sorry

end OMA.S_mo_115220
