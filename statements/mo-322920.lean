import Mathlib

/-!
# If HOD is Sigma_2 correct, its reals are elementary in all reals and lie in no projective set of OD reals

Source: https://mathoverflow.net/questions/322920
Credit: @Kay0k1

The post asks whether the following can hold together: only countably many reals are ordinal definable,
and for each ordinal definable real y every true Sigma_2 statement about y holds in HOD.  This file does not
decide consistency.  It proves what the two hypotheses imply about HOD.

Reals are subsets of V_omega.  A Sigma_2 statement about y is one of the form: there is an ordinal l such
that V_l satisfies p(y); this is the well-known normal form.  Correct is the hypothesis of the post in this
form, with HOD in place of V on the right hand side, where V_l is replaced by the l-th level of HOD, the
intersection of HOD and V_l.  OD x means that x is defined in some V_l by a formula with ordinal
parameters below l, and HOD is the class of hereditarily ordinal definable sets.

Assume Correct.
1. If some sentence c, which may mention y, is true in V_l and true in no level of HOD other than the
   l-th, then V_l and the l-th level of HOD satisfy the same formulas p(y).
2. This applies to l = omega + 1: all statements of second order arithmetic about an ordinal definable real
   y have the same truth value in V and in HOD.
3. Assume also that only countably many reals are ordinal definable.  If the set of reals u with q(u, y),
   for a formula q of second order arithmetic and an ordinal definable real y, consists of ordinal
   definable reals only, then HOD has a real u such that q(u, y) is false in HOD.

For instance, if q(u, y) says that u is constructible from y, then part 3 says that HOD is not of the form
L[y] for a real y, and similarly for canonical inner models over y whose reals form a projective set.
So an example for the question can not be found with such a HOD.  (The instances are not formalized.)
-/

namespace OMA.S_mo_322920

open ZFSet Ordinal

universe u

/-- Formulas of set theory, with variables named by natural numbers. -/
inductive Fm : Type
  | mem (i j : ℕ)
  | eq (i j : ℕ)
  | neg (p : Fm)
  | and (p q : Fm)
  | all (i : ℕ) (p : Fm)

/-- Satisfaction in the structure with universe A and membership. -/
def Sat (A : Set ZFSet.{u}) : Fm → (ℕ → ZFSet.{u}) → Prop
  | .mem i j, v => v i ∈ v j
  | .eq i j, v => v i = v j
  | .neg p, v => ¬ Sat A p v
  | .and p q, v => Sat A p v ∧ Sat A q v
  | .all i p, v => ∀ z ∈ A, Sat A p (Function.update v i z)

/-- The level V_l. -/
def VV (l : Ordinal.{u}) : Set ZFSet.{u} := {x | x ∈ vonNeumann l}

/-- x is ordinal definable: for some l it is the only element z of V_l such that V_l satisfies p for
the value z of the variable 0 and ordinals b i < l as values of the other variables. -/
def OD (x : ZFSet.{u}) : Prop :=
  ∃ (l : Ordinal.{u}) (p : Fm) (b : ℕ → Ordinal.{u}), (∀ i, b i < l) ∧ x ∈ VV l ∧
    ∀ z ∈ VV l, Sat (VV l) p (fun i => if i = 0 then z else (b i).toZFSet) ↔ z = x

/-- The l-th level of HOD. -/
def HH (l : Ordinal.{u}) : Set ZFSet.{u} := {x | x ∈ vonNeumann l ∧ x.Hereditarily OD}

/-- The ordinal definable reals. -/
def ODReal : Set ZFSet.{u} := {y | y ⊆ vonNeumann ω ∧ OD y}

/-- Each true Sigma_2 statement about an ordinal definable real holds in HOD. -/
def Correct : Prop :=
  ∀ y ∈ ODReal.{u}, ∀ p : Fm, (∃ l, y ∈ VV l ∧ Sat (VV l) p fun _ => y) →
    ∃ l, y ∈ HH l ∧ Sat (HH l) p fun _ => y

theorem main : Correct.{u} →
    -- (1) levels which are described by a sentence
    (∀ y ∈ ODReal.{u}, ∀ (l : Ordinal.{u}) (c : Fm), y ∈ VV l → Sat (VV l) c (fun _ => y) →
      (∀ k, Sat (HH k) c (fun _ => y) → k = l) →
      ∀ p : Fm, Sat (VV l) p (fun _ => y) ↔ Sat (HH l) p fun _ => y) ∧
    -- (2) second order arithmetic
    (∀ y ∈ ODReal.{u}, ∀ p : Fm, Sat (VV (ω + 1)) p (fun _ => y) ↔ Sat (HH (ω + 1)) p fun _ => y) ∧
    -- (3) no second order definable set of ordinal definable reals contains all reals of HOD
    (ODReal.{u}.Countable → ∀ y ∈ ODReal.{u}, ∀ q : Fm,
      (∀ u ∈ VV (ω + 1), Sat (VV (ω + 1)) q (Function.update (fun _ => y) 1 u) → OD u) →
      ∃ u ∈ HH (ω + 1), ¬ Sat (HH (ω + 1)) q (Function.update (fun _ => y) 1 u)) := by
  sorry

end OMA.S_mo_322920
