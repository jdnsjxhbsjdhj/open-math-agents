import Mathlib

/-!
# Unboundedly many models of a height maximality principle give nothing stronger

Source: https://mathoverflow.net/questions/444550
Credit: @Kay0k1

Let phi be a second-order sentence of set theory and let phi' say that for every ordinal alpha there is
beta > alpha such that (V_beta, in, V_(beta+1)) satisfies phi.  The post asks whether phi' is a strictly stronger
height maximality principle than phi, and whether a principle is disqualified by having set models, under the
assumption that second-order reflection holds.

main answers this for the structures (V_a, in, V_(a+1)):
1. phi' is again a sentence, it has no class quantifiers or class variables at all, and it holds at a iff
   the levels b < a satisfying phi are unbounded in a;
2. if second-order reflection and phi hold at a, then phi', phi'', and all further iterates hold at a, and for each
   n the levels b < a which satisfy the first n iterates together are unbounded in a.  So phi' is not
   stronger than phi, and every true sentence has set models;
3. if in addition a > 0, there is 0 < b < a at which phi' holds while phi and reflection do not both hold.  So
   phi' does not imply phi together with reflection;
4. reflection is needed in 2: if phi holds at some a > 0, then it holds at some a > 0 where phi' fails, and there
   reflection fails too.  In particular no sentence with a nonempty model implies full second-order reflection.
So under the assumption of the post phi' adds nothing to phi, and without it phi' is not a consequence of phi.

Conventions.  Fm is the second-order language of set theory, with set quantifiers over V_a and class
quantifiers over all subsets of V_a.  The atom lev i says that x_i is one of the sets V_b; it is definable and is
included to keep phi' short.  A sentence is a formula whose truth value does not depend on the
assignment.  Reflection at a allows one set parameter and one class parameter.
Scope: this concerns full second-order semantics over V_a.  Whether phi' should count as a legitimate
maximality principle in the philosophical sense of the programme is not a mathematical question.
-/

namespace OMA.S_mo_444550

open ZFSet

universe u

/-- Formulas of second-order set theory: x_i in x_j, x_i = x_j, x_i in X_j, x_i is some V_b, and closure
under negation, conjunction, set quantifiers and class quantifiers. -/
inductive Fm : Type
  | mem (i j : ℕ) : Fm
  | eq (i j : ℕ) : Fm
  | cls (i j : ℕ) : Fm
  | lev (i : ℕ) : Fm
  | neg (p : Fm) : Fm
  | and (p q : Fm) : Fm
  | all (i : ℕ) (p : Fm) : Fm
  | allC (i : ℕ) (p : Fm) : Fm

/-- Satisfaction in (V_a, in, V_(a+1)). -/
def Sat (a : Ordinal.{u}) : (ℕ → ZFSet.{u}) → (ℕ → Set ZFSet.{u}) → Fm → Prop
  | s, _, .mem i j => s i ∈ s j
  | s, _, .eq i j => s i = s j
  | s, S, .cls i j => s i ∈ S j
  | s, _, .lev i => ∃ b, s i = V_ b
  | s, S, .neg p => ¬ Sat a s S p
  | s, S, .and p q => Sat a s S p ∧ Sat a s S q
  | s, S, .all i p => ∀ x ∈ V_ a, Sat a (Function.update s i x) S p
  | s, S, .allC i p => ∀ X : Set ZFSet.{u}, (∀ x ∈ X, x ∈ V_ a) → Sat a s (Function.update S i X) p

/-- The truth value of p does not depend on the assignment. -/
def Sentence (p : Fm) : Prop :=
  ∀ (a : Ordinal.{u}) (s t : ℕ → ZFSet.{u}) (S T : ℕ → Set ZFSet.{u}), Sat a s S p ↔ Sat a t T p

/-- The sentence p holds in (V_a, in, V_(a+1)). -/
def Holds (a : Ordinal.{u}) (p : Fm) : Prop := Sat a (fun _ => ∅) (fun _ => ∅) p

/-- Second-order reflection at a, with a set parameter x and a class parameter A. -/
def Refl (a : Ordinal.{u}) : Prop :=
  ∀ (p : Fm), ∀ x ∈ V_ a, ∀ A : Set ZFSet.{u}, (∀ y ∈ A, y ∈ V_ a) → Sat a (fun _ => x) (fun _ => A) p →
    ∃ b < a, x ∈ V_ b ∧ Sat b (fun _ => x) (fun _ => {y | y ∈ A ∧ y ∈ V_ b}) p

/-- x_i is a subset of x_j. -/
def Fm.sub (i j : ℕ) : Fm :=
  .all (i + j + 1) (.neg (.and (.mem (i + j + 1) i) (.neg (.mem (i + j + 1) j))))

/-- The statement that the structure (x_0, in, P(x_0)) satisfies p.  The set variable x_i of p becomes
x_(2i+1), and the class variable X_i becomes the set variable x_(2i+2). -/
def Fm.rel : Fm → Fm
  | .mem i j => .mem (2 * i + 1) (2 * j + 1)
  | .eq i j => .eq (2 * i + 1) (2 * j + 1)
  | .cls i j => .mem (2 * i + 1) (2 * j + 2)
  | .lev i => .lev (2 * i + 1)
  | .neg p => .neg p.rel
  | .and p q => .and p.rel q.rel
  | .all i p => .all (2 * i + 1) (.neg (.and (.mem (2 * i + 1) 0) (.neg p.rel)))
  | .allC i p => .all (2 * i + 2) (.neg (.and (Fm.sub (2 * i + 2) 0) (.neg p.rel)))

/-- The principle phi' of the post: every x belongs to some level x_0 = V_b satisfying p. -/
def Fm.prime (p : Fm) : Fm :=
  .all 1 (.neg (.all 0 (.neg (.and (.lev 0) (.and (.mem 1 0) p.rel)))))

/-- The formula p has neither class variables nor class quantifiers. -/
def Fm.FirstOrder : Fm → Prop
  | .cls _ _ => False
  | .allC _ _ => False
  | .neg p => p.FirstOrder
  | .and p q => p.FirstOrder ∧ q.FirstOrder
  | .all _ p => p.FirstOrder
  | _ => True

theorem main : ∀ p : Fm, Sentence.{u} p →
    -- 1. what phi' says
    (Sentence.{u} p.prime ∧ p.prime.FirstOrder ∧
      ∀ a : Ordinal.{u}, Holds a p.prime ↔ ∀ c < a, ∃ b, c < b ∧ b < a ∧ Holds b p) ∧
    -- 2. reflection and phi imply all iterates, together at unboundedly many levels
    (∀ a : Ordinal.{u}, Refl a → Holds a p → ∀ n : ℕ, Holds a (Fm.prime^[n] p) ∧
      ∀ c < a, ∃ b, c < b ∧ b < a ∧ ∀ m ≤ n, Holds b (Fm.prime^[m] p)) ∧
    -- 3. phi' does not imply phi together with reflection
    (∀ a : Ordinal.{u}, 0 < a → Refl a → Holds a p →
      ∃ b, 0 < b ∧ b < a ∧ Holds b p.prime ∧ ¬ (Holds b p ∧ Refl b)) ∧
    -- 4. without reflection phi does not imply phi'
    ((∃ a : Ordinal.{u}, 0 < a ∧ Holds a p) →
      ∃ a : Ordinal.{u}, 0 < a ∧ Holds a p ∧ ¬ Holds a p.prime ∧ ¬ Refl a) := by
  sorry

end OMA.S_mo_444550
