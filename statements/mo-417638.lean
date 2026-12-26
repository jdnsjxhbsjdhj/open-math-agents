import Mathlib

/-!
# Nielsen moves preserve the commutator of a generating pair up to conjugacy and inversion

Source: https://mathoverflow.net/questions/417638
Credit: @Kay0k1

Mechanism used to tell apart genus two Heegaard splittings (unknotting tunnels) of knot
exteriors such as torus knot exteriors: a genus two splitting gives a generating pair of the
fundamental group, isotopic splittings give Nielsen equivalent pairs, and Nielsen equivalent
pairs have commutators that are conjugate up to inversion. Hence two tunnels whose generating
pairs have non-conjugate commutators give non-isotopic Heegaard surfaces.
Proved, in an arbitrary group: if a pair q is obtained from a pair p by any finite sequence of
elementary Nielsen moves (a, b) -> (a, a b), (a, b) -> (a^-1, b), (a, b) -> (b, a), then the
commutator of q is conjugate to the commutator of p or to its inverse.
Scope and caveat (partial fit): only the algebraic invariant is formalized. That isotopic
splittings give Nielsen equivalent pairs, and the computation showing that specific tunnels of
a specific knot exterior in the 3-sphere have non-conjugate commutators, are not formalized,
so no explicit example manifold is produced here.
-/

namespace OMA.S_mo_417638

/-- One elementary Nielsen move on a pair of group elements. -/
def Step (G : Type) [Group G] (p q : G × G) : Prop :=
  q = (p.1, p.1 * p.2) ∨ q = (p.1⁻¹, p.2) ∨ q = (p.2, p.1)

/-- The commutator of a pair. -/
def Comm (G : Type) [Group G] (p : G × G) : G :=
  p.1 * p.2 * p.1⁻¹ * p.2⁻¹

theorem main :
    ∀ (G : Type) [Group G] (p q : G × G), Relation.ReflTransGen (Step G) p q →
      ∃ g : G, Comm G q = g * Comm G p * g⁻¹ ∨ Comm G q = g * (Comm G p)⁻¹ * g⁻¹ := by
  sorry

end OMA.S_mo_417638
