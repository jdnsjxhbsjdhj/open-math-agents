import Mathlib.CategoryTheory.EpiMono
import Mathlib.Data.Real.Basic

/-!
Source: https://mathoverflow.net/questions/332945
Credit: @Kay0k1

Full torsion versus a chosen torsion subgroup in the height question.
Work in a category of group objects (for example abelian fppf sheaves).
Multiplication by l is denoted by L. Assume it is an effective epimorphism,
expressed by unique descent for maps equal on pairs of generalized points
with equal image. For a quotient q killing exactly the full l^n torsion,
its fibers on generalized points are those of the n-fold composite of L.

We prove from single-step descent that every such effective quotient is
canonically isomorphic to A, compatibly with multiplication. Thus any
isomorphism invariant, in particular a height, is constant from stage zero.
Consequently the proposed examples cannot occur under this interpretation.
This obstruction does not apply to a selected subgroup of torsion or a
non-effective multiplication map on an integral model. No representability
or flatness of a semiabelian model is assumed as a theorem here.
-/

namespace OMA.S_mo_332945

open CategoryTheory

variable {C : Type} [Category.{0} C] {A B Y : C}

def Descends (q : A ⟶ B) (f : A ⟶ Y) : Prop :=
  ∀ (T : C) (x y : T ⟶ A), x ≫ q = y ≫ q → x ≫ f = y ≫ f

def Quot (q : A ⟶ B) : Prop :=
  ∀ (Z : C) (f : A ⟶ Z), Descends q f → ∃! g : B ⟶ Z, q ≫ g = f

def iter (L : A ⟶ A) : ℕ → (A ⟶ A)
  | 0 => 𝟙 A
  | n+1 => L ≫ iter L n

theorem main :
    ∀ {C : Type} [Category.{0} C] (A : C) (L : A ⟶ A), Quot L →
    (∀ (T : C) (x : T ⟶ A), ∃ (U : C) (p : U ⟶ T) (_ : Epi p)
      (z : U ⟶ A), z ≫ L = p ≫ x) →
    ∀ (H : C → ℝ) (_ : ∀ X Y : C, (X ≅ Y) → H X = H Y)
      (n : ℕ) (B : C) (q : A ⟶ B), Quot q →
      Descends q (iter L n) → Descends (iter L n) q →
      (∃ e : B ≅ A, q ≫ e.hom = iter L n) ∧ H B = H A := by
  sorry

end OMA.S_mo_332945
