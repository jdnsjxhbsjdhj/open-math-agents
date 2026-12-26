import Mathlib

/-!
# Dedekind finite cardinals are not linearly ordered in the basic Fraenkel model

Source: https://mathoverflow.net/questions/172329
Credit: @Kay0k1

Sageev constructed, from an inaccessible cardinal, a model of ZF in which the cardinals of Dedekind finite sets are linearly ordered and are
not all finite.  The post asks if this is equiconsistent with an inaccessible cardinal.

main shows that the simplest models with infinite Dedekind finite sets, which need no large cardinal, do not have this property.
Let A be an infinite set of atoms.  In the basic Fraenkel model the functions between two sets are the functions with
a finite support: f is supported by a finite set E of atoms if f commutes with all permutations of A which fix E pointwise.
Let S 0 and S 1 be the sets of all finite sequences of distinct atoms of even length and of odd length.
1. S 0 and S 1 are Dedekind finite in the model: there is no injection from the natural numbers into them with a finite support.
   They are infinite.
2. There is no injection from S 0 into S 1 and none from S 1 into S 0 with a finite support.
So S 0 and S 1 have incomparable Dedekind finite cardinals in the model.

Idea.  An injection of S 0 into S 1 supported by E maps the sequences with entries in E to sequences with entries in E.  If E has an
even number n of elements, then there are more even sequences than odd ones: the difference a(n) satisfies
a(n) = 1 - n a(n-1).  For odd n at least 3 there are more odd ones.

Conventions.  A sequence of length n is an injective map from Fin n to A.  Permutations act on sequences by composition and trivially on
natural numbers.
Scope: this is an obstruction for one model and does not decide the question.  The basic Fraenkel model is a model of ZF with atoms;
by the theorem of Jech and Sochor the same failure of comparability occurs in a model of ZF, which is not formalized.
-/

namespace OMA.S_mo_172329

/-- Finite sequences of distinct atoms. -/
abbrev Sq (A : Type) : Type := Σ n : ℕ, Fin n ↪ A

/-- The action of a permutation of the atoms. -/
def act {A : Type} (g : Equiv.Perm A) (s : Sq A) : Sq A := ⟨s.1, s.2.trans g.toEmbedding⟩

/-- The set of the sequences whose length has the remainder i modulo 2. -/
def S (A : Type) (i : ℕ) : Set (Sq A) := {s | s.1 % 2 = i}

/-- The function f, considered on the set X, has the support E. -/
def Supp {A : Type} (E : Finset A) (X : Set (Sq A)) (f : Sq A → Sq A) : Prop :=
  ∀ g : Equiv.Perm A, (∀ a ∈ E, g a = a) → ∀ s ∈ X, f (act g s) = act g (f s)

/-- In the model there is an injection of X into Y. -/
def Le {A : Type} (X Y : Set (Sq A)) : Prop :=
  ∃ f : Sq A → Sq A, (∃ E, Supp E X f) ∧ Set.MapsTo f X Y ∧ Set.InjOn f X

/-- In the model X is Dedekind finite: no injective sequence of members of X has a finite support. -/
def DFin {A : Type} (X : Set (Sq A)) : Prop :=
  ¬ ∃ f : ℕ → Sq A, (∃ E : Finset A, ∀ g : Equiv.Perm A, (∀ a ∈ E, g a = a) → ∀ n, act g (f n) = f n) ∧
    (∀ n, f n ∈ X) ∧ Function.Injective f

theorem main : ∀ (A : Type) [Infinite A],
    (∀ i < 2, DFin (S A i) ∧ (S A i).Infinite) ∧ ¬ Le (S A 0) (S A 1) ∧ ¬ Le (S A 1) (S A 0) := by
  sorry

end OMA.S_mo_172329
