/-
Correspondences, bi-additive pairings, and graphs of morphisms

Source: https://mathoverflow.net/questions/473644
Given smooth projective varieties X, Y over an algebraically closed field k
and a correspondence Z between them, the question asks whether Z induces a
morphism Alb(X) -> Alb(Y), citing Milne's Cor. 6.3 (morphisms between
Jacobians correspond to line bundles on X x Y trivialized on X x {0} and
{0} x Y). Comments point out that even for elliptic curves, not every
correspondence is the graph of a single morphism.

We formalize the exact algebraic core of both observations:
1. Graph-correspondence bijection: for any types A, B, a relation R subset A x B
   is the graph { (a, f a) | a : A } of a (unique!) function f : A -> B if and
   only if forall a : A, exists! b : B, (a, b) in R.
   When A, B are AddCommGroups, R is an AddSubgroup of A x B that is
   functional (forall a, exists! b, (a, b) in R) if and only if R is the graph
   subgroup of a unique group homomorphism f : A ->+ B.
2. Currying bijection (algebraic analogue of Milne Cor. 6.3): for any
   AddCommGroups A, B, C, bi-additive pairings P : A ->+ (B ->+ C) correspond
   bijectively to functions f : A -> B -> C that vanish on A x {0} and {0} x B
   and are additive in each variable separately (with unique correspondence).
3. Explicit finite-degree non-morphism correspondence on Z x Z (modeling two
   elliptic curves with a degree-2 correspondence): the relation
   R = { (a, b) : Z x Z | b = a \/ b = -a } is symmetric, has every fiber of
   size at most 2 (and size exactly 2 at a = 1), yet is NOT the graph of any
   function f : Z -> Z.

Not formalized: Albanese universal property and construction of the induced
morphism Alb(X) -> Alb(Y) from an algebraic cycle Z in CH(X x Y).

Conventions: Groups A, B, C live in universe u.
Credit: @yhay81
-/
import Mathlib

universe u

namespace OMA.S_mo_473644

/-- Graph subgroup { (a, f a) | a : A } inside A x B. -/
def graphSubgroup {A B : Type u} [AddCommGroup A] [AddCommGroup B] (f : A →+ B) :
    AddSubgroup (A × B) where
  carrier := { p | p.2 = f p.1 }
  zero_mem' := by change (0 : B) = f 0; exact (map_zero f).symm
  add_mem' := fun {a b} ha hb => by
    change a.2 + b.2 = f (a.1 + b.1)
    rw [ha, hb, map_add]
  neg_mem' := fun {a} ha => by
    change -a.2 = f (-a.1)
    rw [ha, map_neg]

theorem main : (∀ (A B : Type u) (R : Set (A × B)), (∀ a : A, ∃! b : B, (a, b) ∈ R) ↔ ∃! f : A → B, R = { p : A × B | p.2 = f p.1 }) ∧ (∀ (A B : Type u) [AddCommGroup A] [AddCommGroup B] (R : AddSubgroup (A × B)), (∀ a : A, ∃! b : B, (a, b) ∈ R) ↔ ∃! f : A →+ B, R = graphSubgroup f) ∧ (∀ (A B C : Type u) [AddCommGroup A] [AddCommGroup B] [AddCommGroup C], Nonempty ((A →+ (B →+ C)) ≃ { P : A → B → C // (∀ a, P a 0 = 0) ∧ (∀ b, P 0 b = 0) ∧ (∀ a1 a2 b, P (a1 + a2) b = P a1 b + P a2 b) ∧ (∀ a b1 b2, P a (b1 + b2) = P a b1 + P a b2) })) ∧ (let R : Set (ℤ × ℤ) := { p | p.2 = p.1 ∨ p.2 = -p.1 }; (∀ p : ℤ × ℤ, p ∈ R → (p.2, p.1) ∈ R) ∧ (∃ b1 b2 : ℤ, b1 ≠ b2 ∧ ((1 : ℤ), b1) ∈ R ∧ ((1 : ℤ), b2) ∈ R) ∧ ¬ ∃ f : ℤ → ℤ, R = { p : ℤ × ℤ | p.2 = f p.1 }) := by sorry

end OMA.S_mo_473644
