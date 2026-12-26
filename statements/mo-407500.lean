import Mathlib

namespace OMA.S_mo_407500

/- The natural-number dual numbers give associative commutative unital fusion rules with a faithful generator in the sense of the post. Its square is zero, so it has no partner with unit multiplicity one. This excludes rigid simple-object rules under the loose definition only. It does not settle the inverse problem for rigid Verlinde algebras. -/

def fuse (a b : ℕ × ℕ) : ℕ × ℕ :=
  (a.1 * b.1, a.1 * b.2 + a.2 * b.1)

theorem main : ∀ (u x : ℕ × ℕ), u = (1,0) → x = (0,1) →
    Std.Associative fuse ∧ Std.Commutative fuse ∧
    (∀ a, fuse u a = a) ∧ fuse x x = (0,0) ∧
    fuse (1,1) (1,1) = (1,2) ∧ ¬ ∃ y, (fuse x y).1 = 1 := by sorry

end OMA.S_mo_407500
