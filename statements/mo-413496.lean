import Mathlib

/-!
# Semistable locus of the GIT presentation of the Hirzebruch surface F_1 on the open chamber

Source: https://mathoverflow.net/questions/413496
Credit: @Kay0k1

Worked instance of the general answer (the nef cone of X//G is the closure of the GIT chamber
of the linearisation, when the quotient is a Mori dream space): the torus (C^*)^2 acts on C^4
with weights (1,0), (1,0), (0,1), (1,1), and a character (a, b) is used as linearisation.
A point is semistable iff some monomial x1^m1 x2^m2 x3^m3 x4^m4 of weight k (a, b), k > 0,
does not vanish at it. Proved: for every integral character with a > b > 0 the semistable
points are exactly those with (x1 != 0 or x2 != 0) and (x3 != 0 or x4 != 0); the propositions
p1..p4 record which coordinates are nonzero. So the semistable locus, hence the quotient
(the Hirzebruch surface F_1), is constant on the open chamber a > b > 0, every such character
descends to an ample class, and the nef cone is the closed chamber a >= b >= 0 spanned by the
fibre class (1,0) and the class (1,1).
Scope and caveat (partial fit): one toric example, with the combinatorial description of
semistability by semi-invariant monomials taken as the definition; the general theory
(variation of GIT, descent of line bundles, nefness on the quotient) is not formalized.
-/

namespace OMA.S_mo_413496

theorem main :
    ∀ (a b : ℕ), 0 < b → b < a → ∀ (p1 p2 p3 p4 : Prop),
      ((∃ k m1 m2 m3 m4 : ℕ, 0 < k ∧ m1 + m2 + m4 = k * a ∧ m3 + m4 = k * b ∧
          (m1 ≠ 0 → p1) ∧ (m2 ≠ 0 → p2) ∧ (m3 ≠ 0 → p3) ∧ (m4 ≠ 0 → p4)) ↔
        ((p1 ∨ p2) ∧ (p3 ∨ p4))) := by
  sorry

end OMA.S_mo_413496
