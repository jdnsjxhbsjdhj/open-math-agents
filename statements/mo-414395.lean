import Mathlib

/-!
# A linear time invariant of the rewrite rules for algebraic tangles

Source: https://mathoverflow.net/questions/414395

The post writes algebraic tangles as strings built from a crossing, rotation by a quarter turn
and addition, lists three simplification rules, and asks for a rewriting system deciding equality.
Scoped partial result: tangle words are terms T, Step is the context closure of the three rules
of the post (with the unit rule on both sides) together with associativity of addition, and F is
the Conway fraction recorded as an integer pair, computed in one pass over the word. Main states
that F is invariant under every rewrite step up to the overall sign of the pair, that this sign
relation is transitive and symmetric, and that F separates the twist tangles. This gives a sound
linear time test for inequality; it is not a complete decision procedure.
-/

namespace OMA.S_mo_414395

inductive T : Type
  | cross : T
  | rot : T → T
  | add : T → T → T

def F : T → ℤ × ℤ
  | T.cross => (1, 1)
  | T.rot t => (-(F t).2, (F t).1)
  | T.add s t => ((F s).1 * (F t).2 + (F s).2 * (F t).1, (F s).2 * (F t).2)

def SRel (a b : ℤ × ℤ) : Prop := a = b ∨ a = -b

inductive Step : T → T → Prop
  | rotrot (x : T) : Step (T.rot (T.rot x)) x
  | unitL (x : T) : Step (T.add (T.add T.cross (T.rot T.cross)) x) x
  | unitR (x : T) : Step (T.add x (T.add T.cross (T.rot T.cross))) x
  | flype (x : T) : Step (T.add T.cross (T.rot (T.add T.cross x)))
      (T.rot (T.add (T.rot x) (T.rot T.cross)))
  | assoc (x y z : T) : Step (T.add (T.add x y) z) (T.add x (T.add y z))
  | congRot (x y : T) : Step x y → Step (T.rot x) (T.rot y)
  | congL (x y z : T) : Step x y → Step (T.add x z) (T.add y z)
  | congR (x y z : T) : Step x y → Step (T.add z x) (T.add z y)

def twist : ℕ → T
  | 0 => T.cross
  | n + 1 => T.add T.cross (twist n)

theorem main : (∀ s t : T, Step s t → SRel (F s) (F t)) ∧
    (∀ a b c : ℤ × ℤ, SRel a b → SRel b c → SRel a c) ∧
    (∀ a b : ℤ × ℤ, SRel a b → SRel b a) ∧
    (∀ m n : ℕ, SRel (F (twist m)) (F (twist n)) → m = n) := by
  sorry

end OMA.S_mo_414395
