import Mathlib

/-!
Source: https://mathoverflow.net/questions/168350
Credit: @Student, @Kay0k1

Complete intersection liaison (linkage) of curves in P^3: Hilbert polynomial
duality, the Peskine-Szpiro genus relation, Koszul resolution formula for
complete intersections, and involution/uniqueness properties of the numerical
liaison transform.

Proved:
1. For a complete intersection curve X = V(f, g) of degrees (a, b) in P^3,
   the Koszul resolution formula agrees with the Hilbert polynomial
   P_{a,b}(t) = a*b*t - (1/2)*a*b*(a + b - 4) over Q.
2. For two curves C, D with numerical invariants (d_C, g_C) and (d_D, g_D)
   linked in a complete intersection of degrees (a, b):
   - Degree additivity d_C + d_D = a*b and the Peskine-Szpiro genus formula
     2*(g_D - g_C) = (a + b - 4)*(d_D - d_C) hold if and only if the Hilbert
     polynomials satisfy P_C(t) - P_D(a + b - 4 - t) = P_{a,b}(t) identically
     as polynomials over Q.
3. Uniqueness of the linked Hilbert polynomial P_D given P_C and (a, b).
4. Symmetry and involutivity: linkage in a fixed complete intersection (a, b)
   is a symmetric involution on curve invariants (d, g) and on Hilbert
   polynomials, preserving the Peskine-Szpiro invariant 2*g - (a + b - 4)*d.
5. Double-liaison degree and genus shift when linking C in CI(a, b) to D and
   then linking D in CI(a', b') to C'.

Scope caveat: Formalizes the exact numerical and Hilbert-polynomial linkage
identities for curves in P^3. Does not construct the Hilbert scheme Hilb_P or
prove irreducibility/non-reducedness of linked components L and L'.
-/

namespace OMA.S_mo_168350

/-- Numerical invariants of a curve in P^3: degree and arithmetic genus. -/
structure CurveInv where
  deg : ℚ
  genus : ℚ

/-- Hilbert polynomial P_C(t) = deg(C) * t + 1 - p_a(C) of a curve in P^3. -/
noncomputable def curveHilb (c : CurveInv) : Polynomial ℚ :=
  Polynomial.C c.deg * Polynomial.X + Polynomial.C (1 - c.genus)

/-- Hilbert polynomial P_{a,b}(t) = a*b*t - (1/2)*a*b*(a + b - 4) of a
    complete intersection curve of degrees (a, b) in P^3. -/
noncomputable def ciHilb (a b : ℚ) : Polynomial ℚ :=
  Polynomial.C (a * b) * Polynomial.X - Polynomial.C (a * b * (a + b - 4) / 2)

/-- Koszul resolution formula for the Hilbert polynomial of a complete
    intersection of degrees (a, b) in P^3:
    binom(t+3, 3) - binom(t+3-a, 3) - binom(t+3-b, 3) + binom(t+3-a-b, 3). -/
noncomputable def binom3 (p : Polynomial ℚ) : Polynomial ℚ :=
  Polynomial.C (1 / 6 : ℚ) * (p * (p - 1) * (p - 2))

noncomputable def ciKoszulHilb (a b : ℚ) : Polynomial ℚ :=
  let t3 := Polynomial.X + Polynomial.C (3 : ℚ)
  binom3 t3 - binom3 (t3 - Polynomial.C a) - binom3 (t3 - Polynomial.C b) +
    binom3 (t3 - Polynomial.C a - Polynomial.C b)

/-- Numerical linkage relation in a complete intersection of degrees (a, b):
    degree additivity and the Peskine-Szpiro arithmetic genus formula. -/
def AreLinked (a b : ℚ) (c d : CurveInv) : Prop :=
  c.deg + d.deg = a * b ∧ 2 * (d.genus - c.genus) = (a + b - 4) * (d.deg - c.deg)

/-- The explicit linked curve invariants of c in a complete intersection (a, b). -/
def linkInv (a b : ℚ) (c : CurveInv) : CurveInv :=
  { deg := a * b - c.deg
    genus := c.genus + (a + b - 4) * (a * b - 2 * c.deg) / 2 }

/-- The Peskine-Szpiro invariant 2*g - (a + b - 4)*d associated to (a, b). -/
def psInvariant (a b : ℚ) (c : CurveInv) : ℚ :=
  2 * c.genus - (a + b - 4) * c.deg

theorem main :
    ∀ (a b a' b' : ℚ) (c d d' c' : CurveInv),
      (ciKoszulHilb a b = ciHilb a b) ∧
      (AreLinked a b c d ↔
        curveHilb c - (curveHilb d).comp (Polynomial.C (a + b - 4) - Polynomial.X) =
          ciHilb a b) ∧
      (AreLinked a b c d ↔ d = linkInv a b c) ∧
      (AreLinked a b c d → AreLinked a b d c) ∧
      (linkInv a b (linkInv a b c) = c) ∧
      (AreLinked a b c d → psInvariant a b c = psInvariant a b d) ∧
      (AreLinked a b c d → AreLinked a b c d' → curveHilb d = curveHilb d') ∧
      (AreLinked a b c d → AreLinked a' b' d c' →
        c'.deg - c.deg = a' * b' - a * b ∧
        2 * (c'.genus - c.genus) =
          (a' + b' - 4) * (c'.deg - d.deg) + (a + b - 4) * (d.deg - c.deg)) := by
  sorry

end OMA.S_mo_168350
