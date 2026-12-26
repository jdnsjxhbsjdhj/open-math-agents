import Mathlib

/- A characterisation theorem for realizability over a total combinatory algebra, which includes closed lambda terms modulo beta or beta eta. Formulas are built from atomic propositions, conjunction, implication, and universal and existential quantification over the algebra, indexed by their shape. The formula x realizes p is again such a formula, contains no existential quantifier, and its realizers are canonical. For every shape there are combinators realizing both directions of p iff there is x with x realizes p, uniformly in p. This is the analogue of the Troelstra characterisation of Kleene realizability by extended Church thesis, obtained semantically. Also, no element of a nontrivial total combinatory algebra decides equality, so decidability of equality is not realized, unlike in Heyting arithmetic over numbers. Disjunction is not included. -/
namespace OMA.S_mo_499251

class CA (A : Type) where
  app : A → A → A
  K : A
  S : A
  app_K : ∀ a b : A, app (app K a) b = a
  app_S : ∀ a b c : A, app (app (app S a) b) c = app (app a c) (app b c)

open CA

variable {A : Type} [CA A]

def pair (x y : A) : A := app (app S (app (app S (app (app S K) K)) (app K x))) (app K y)

def p0 (w : A) : A := app w K

def p1 (w : A) : A := app w (app K (app (app S K) K))

inductive Shape : Type
  | atom : Shape
  | and : Shape → Shape → Shape
  | imp : Shape → Shape → Shape
  | all : Shape → Shape
  | ex : Shape → Shape

inductive Fm (A : Type) : Shape → Type
  | atom : Prop → Fm A .atom
  | and {a b} : Fm A a → Fm A b → Fm A (.and a b)
  | imp {a b} : Fm A a → Fm A b → Fm A (.imp a b)
  | all {a} : (A → Fm A a) → Fm A (.all a)
  | ex {a} : (A → Fm A a) → Fm A (.ex a)

def Real : {s : Shape} → Fm A s → A → Prop
  | _, .atom P, _ => P
  | _, .and p q, e => Real p (p0 e) ∧ Real q (p1 e)
  | _, .imp p q, e => ∀ d, Real p d → Real q (app e d)
  | _, .all f, e => ∀ z, Real (f z) (app e z)
  | _, .ex f, e => Real (f (p0 e)) (p1 e)

def rzShape : Shape → Shape
  | .atom => .atom
  | .and a b => .and (rzShape a) (rzShape b)
  | .imp a b => .all (.imp (rzShape a) (rzShape b))
  | .all a => .all (rzShape a)
  | .ex a => rzShape a

def rz : {s : Shape} → Fm A s → A → Fm A (rzShape s)
  | _, .atom P, _ => .atom P
  | _, .and p q, x => .and (rz p (p0 x)) (rz q (p1 x))
  | _, .imp p q, x => .all fun y => .imp (rz p y) (rz q (app x y))
  | _, .all f, x => .all fun z => rz (f z) (app x z)
  | _, @Fm.ex _ a f, x => rz (s := a) (f (p0 x)) (p1 x)

def NoEx : Shape → Prop
  | .atom => True
  | .and a b => NoEx a ∧ NoEx b
  | .imp a b => NoEx a ∧ NoEx b
  | .all a => NoEx a
  | .ex _ => False

theorem main :
    ∀ (A : Type) [CA A],
      (∀ s : Shape, NoEx (rzShape s)) ∧
      (∀ s : Shape, ∃ j : A, ∀ (p : Fm A s) (x d : A), Real (rz p x) d → Real (rz p x) j) ∧
      (∀ s : Shape, ∃ f g : A, ∀ p : Fm A s,
        (∀ e, Real p e → Real (Fm.ex fun x => rz p x) (app f e)) ∧
        (∀ d, Real (Fm.ex fun x => rz p x) d → Real p (app g d))) ∧
      (∀ (s : Shape) (p : Fm A s), (∃ e : A, Real p e) ↔ ∃ x d : A, Real (rz p x) d) ∧
      ((∃ a b : A, a ≠ b) → ¬ ∃ dec : A, ∀ x y : A,
        (x = y ∧ app (app dec x) y = K) ∨
        (x ≠ y ∧ app (app dec x) y = app K (app (app S K) K))) := by
  sorry

end OMA.S_mo_499251
