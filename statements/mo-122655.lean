/-
Stack of complexes supported in dim ≤ r: Hilbert-polynomial degree vs derived cancellation

Source: https://mathoverflow.net/questions/122655
The question contrasts the stack M of coherent sheaves (where support
dimension ≤ r is determined by Hilbert polynomial / Chern character and gives
an open-and-closed substack M_{≤ r}) with the stack D of bounded derived
complexes, where support is the union of supports of cohomology sheaves,
citing the example E = O ⊕ O(-1)[1] on P^1.

We formalize the exact algebraic and cohomological theorems behind BOTH halves:
1. Coherent-sheaf case (positive leading coefficients prevent degree drop!):
   For any polynomials P, Q ∈ ℚ[X] representing Hilbert polynomials of coherent
   sheaves (with P = 0 or P.leadingCoeff > 0, and Q = 0 or Q.leadingCoeff > 0):
   - Support dimension ≤ r (i.e. natDegree ≤ r) is strictly closed under
     additivity P + Q (exact sequences 0 -> E' -> E -> E'' -> 0)!
   - Even stronger: no leading-term cancellation occurs! If P ≠ 0 and Q ≠ 0,
     then (P + Q).natDegree = max P.natDegree Q.natDegree and
     (P + Q).leadingCoeff > 0! Hence a nonzero sum has degree ≤ r iff BOTH
     summands have degree ≤ r!
2. Derived-complex cancellation obstruction (E = O ⊕ O(-1)[1] on P^1!):
   Using the exact Hilbert polynomial hilbPn m = m + 1 for O(m) on P^1 and
   Chern character ch(O(a)) = (1, a) ∈ ℤ × ℤ:
   - For E = O ⊕ O(-1)[1]:
     * ch(O) + (-ch(O(-1))) = (1, 0) - (1, -1) = (0, 1) = ch(O_p),
     * χ(E(m)) = (m + 1) - m = 1 = χ(O_p(m)) (constant polynomial, natDegree = 0!),
     * yet max(dim Supp O, dim Supp O(-1)) = max(1, 1) = 1 > 0 = dim Supp O_p!
   - Generalized to ALL n >= 1 and k : ℤ:
     E_{k,n} = O(k) ⊕ O(k - n)[1] has ch = (0, n) and constant Hilbert polynomial
     χ(E_{k,n}(m)) = n (natDegree = 0), matching a length-n 0-dimensional
     subscheme Z ⊂ P^1, while each cohomology summand has full 1-dimensional
     support!

Not formalized: constructing Lieblich's Artin stack of universally gluable
complexes or proving Zariski openness of M_{≤ r} in the moduli stack M.

Conventions: Hilbert polynomials via Polynomial ℚ; Chern characters on P^1
via ℤ × ℤ; exact cancellation via Polynomial.C.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_122655

/-- Hilbert polynomial P_{O(a)}(T) = T + (a + 1) of a line bundle O(a) on P^1. -/
noncomputable def hilbLineP1 (a : ℤ) : Polynomial ℚ :=
  Polynomial.X + Polynomial.C ((a : ℚ) + 1)

/-- Chern character ch(O(a)) = (rk, deg) = (1, a) in ℤ × ℤ on P^1. -/
def chLineP1 (a : ℤ) : ℤ × ℤ := (1, a)

/-- Nonnegative-leading Hilbert polynomial predicate (satisfied by coherent sheaves). -/
def IsHilbLike (P : Polynomial ℚ) : Prop := P = 0 ∨ 0 < P.leadingCoeff

theorem main : (∀ (P Q : Polynomial ℚ) (r : ℕ), P.natDegree ≤ r → Q.natDegree ≤ r → (P + Q).natDegree ≤ r) ∧ (∀ (P Q : Polynomial ℚ), IsHilbLike P → IsHilbLike Q → P ≠ 0 → Q ≠ 0 → P + Q ≠ 0 ∧ (P + Q).natDegree = max P.natDegree Q.natDegree ∧ IsHilbLike (P + Q)) ∧ (∀ (P Q : Polynomial ℚ) (r : ℕ), IsHilbLike P → IsHilbLike Q → P ≠ 0 → Q ≠ 0 → ((P + Q).natDegree ≤ r ↔ P.natDegree ≤ r ∧ Q.natDegree ≤ r)) ∧ (chLineP1 0 - chLineP1 (-1) = (0, 1) ∧ hilbLineP1 0 - hilbLineP1 (-1) = Polynomial.C 1 ∧ (hilbLineP1 0 - hilbLineP1 (-1)).natDegree = 0 ∧ (hilbLineP1 0).natDegree = 1 ∧ (hilbLineP1 (-1)).natDegree = 1 ∧ max (hilbLineP1 0).natDegree (hilbLineP1 (-1)).natDegree ≠ (hilbLineP1 0 - hilbLineP1 (-1)).natDegree) ∧ (∀ (k : ℤ) (n : ℕ), 1 ≤ n → chLineP1 k - chLineP1 (k - (n : ℤ)) = (0, (n : ℤ)) ∧ hilbLineP1 k - hilbLineP1 (k - (n : ℤ)) = Polynomial.C (n : ℚ) ∧ (hilbLineP1 k - hilbLineP1 (k - (n : ℤ))).natDegree = 0 ∧ (hilbLineP1 k).natDegree = 1 ∧ (hilbLineP1 (k - (n : ℤ))).natDegree = 1) := by sorry

end OMA.S_mo_122655
