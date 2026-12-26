import Mathlib

/- Explicit generators for the four mod 2 bordism numbers x x3, x5, w1^2 x3, w2 w3 of a closed 5-manifold
   with a class x in degree 2, where x3 = Sq1 x and x5 = Sq2 Sq1 x = (w2 + w1^2) x3 by the Wu formula.
   Cohomology of each example is a truncated polynomial ring in two generators over F2, so integration is
   the coefficient of the top monomial, and Sq1 is the derivation given on generators.
   Examples: the Wu manifold SU(3)/SO(3) with x = 0 and x = z2, RP2 x RP3 with x = ab, RP4 x S1 with x = au.
   Their number vectors are linearly independent over F2. Also the codimension two reduction from RP4 x S1
   to RP2 x S1 dual to w1^2. The ring presentations and Stiefel-Whitney classes are standard inputs, and
   the identification of the bordism group with F2^4 is not proved here. -/
namespace OMA.S_mo_314369

open MvPolynomial

noncomputable def top (i j : ℕ) (p : MvPolynomial (Fin 2) (ZMod 2)) : ZMod 2 :=
  coeff (Finsupp.single 0 i + Finsupp.single 1 j) p

noncomputable def sq1 (d0 d1 : MvPolynomial (Fin 2) (ZMod 2)) :
    Derivation (ZMod 2) (MvPolynomial (Fin 2) (ZMod 2)) (MvPolynomial (Fin 2) (ZMod 2)) :=
  mkDerivation (ZMod 2) ![d0, d1]

noncomputable def numbers (i j : ℕ) (d0 d1 w1 w2 w3 x : MvPolynomial (Fin 2) (ZMod 2)) : Fin 4 → ZMod 2 :=
  ![top i j (x * sq1 d0 d1 x), top i j ((w2 + w1 ^ 2) * sq1 d0 d1 x),
    top i j (w1 ^ 2 * sq1 d0 d1 x), top i j (w2 * w3)]

theorem main : ∀ a b : MvPolynomial (Fin 2) (ZMod 2), a = X 0 → b = X 1 →
    numbers 1 1 b 0 0 a b 0 = ![0,0,0,1] ∧
    numbers 1 1 b 0 0 a b a = ![1,1,0,1] ∧
    numbers 2 3 (a^2) (b^2) a (a^2) 0 (a*b) = ![1,0,0,0] ∧
    numbers 4 1 (a^2) (b^2) a 0 0 (a*b) = ![0,1,1,0] ∧
    LinearIndependent (ZMod 2)
      ![numbers 1 1 b 0 0 a b 0, numbers 1 1 b 0 0 a b a,
        numbers 2 3 (a^2) (b^2) a (a^2) 0 (a*b), numbers 4 1 (a^2) (b^2) a 0 0 (a*b)] ∧
    top 4 1 (a^2 * sq1 (a^2) (b^2) (a*b)) = top 2 1 (sq1 (a^2) (b^2) (a*b)) ∧
    top 2 1 (sq1 (a^2) (b^2) (a*b)) = 1 := by
  sorry

end OMA.S_mo_314369
