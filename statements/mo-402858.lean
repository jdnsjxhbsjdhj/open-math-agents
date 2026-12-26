import Mathlib

/-!
# Proper classes are exactly the non-elements; Russell's class

Source: https://mathoverflow.net/questions/402858

The post defines a proper class as a class that is not an element, observes that for a proper
class c there is no x with x = {c}, and that for Russell's class R one can still quantify over R
while the class {R} has no member. Classes are modelled as subclasses of the ZFC universe ZFSet,
and a class A is an element of a class B when A is the extension of some set lying in B, as in
Kelley-Morse or NBG style class theory. The theorem states: a class is an element of some class
exactly when it is a set; Russell's class is not a set and not an element of any class; it is still
a value one can quantify over; the class abstract of all sets equal to A is empty exactly when A
is a proper class, and is the singleton of x when A is the class of a set x; and in ZFC Russell's
class coincides with the universal class, which is likewise proper.
-/

namespace OMA.S_mo_402858

/-- The class of all members of the set x. -/
def toClass (x : ZFSet.{0}) : Set ZFSet.{0} := {z | z ∈ x}

/-- A class is a set when it is the extension of some set. -/
def IsSetClass (A : Set ZFSet.{0}) : Prop := ∃ x : ZFSet.{0}, toClass x = A

/-- Membership between classes: A is an element of B when A is the class of a set lying in B. -/
def ElemOf (A B : Set ZFSet.{0}) : Prop := ∃ x : ZFSet.{0}, toClass x = A ∧ x ∈ B

/-- Russell's class of all sets that are not members of themselves. -/
def russell : Set ZFSet.{0} := {x | x ∉ x}

/-- The class abstract of all sets y with y = A, the would-be singleton of A. -/
def singletonClass (A : Set ZFSet.{0}) : Set ZFSet.{0} := {y | toClass y = A}

theorem main :
    (∀ A : Set ZFSet.{0}, (∃ B : Set ZFSet.{0}, ElemOf A B) ↔ IsSetClass A) ∧
    ¬ IsSetClass russell ∧
    (∀ B : Set ZFSet.{0}, ¬ ElemOf russell B) ∧
    (∃ A : Set ZFSet.{0}, A = russell) ∧
    singletonClass russell = ∅ ∧
    (∀ A : Set ZFSet.{0}, ¬ IsSetClass A ↔ singletonClass A = ∅) ∧
    (∀ x : ZFSet.{0}, singletonClass (toClass x) = {x}) ∧
    russell = Set.univ ∧
    ¬ IsSetClass Set.univ := by
  sorry

end OMA.S_mo_402858
