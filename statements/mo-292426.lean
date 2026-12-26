import Mathlib

/-!
# Mordell-Weil ranks of powers of elliptic curves over the rationals

Source: https://mathoverflow.net/questions/292426

The question fixes a dimension g and asks for a number N(g) such that all but finitely many abelian
varieties of dimension g over the rationals have Mordell-Weil rank at most N(g), and how N(g) grows.
Main works with actual elliptic curves E over the rationals and with the Mordell-Weil group of the
abelian variety E^g, which is the g-fold product of the group of rational points of E. It states
that the rank of E^g is g times the rank of E, that infinitely many j-invariants belong to elliptic
curves of positive rank, and that a bound valid for the powers E^g outside finitely many
j-invariants is at least g. No upper bound on ranks is claimed.
-/

namespace OMA.S_mo_292426

/-- The Mordell-Weil rank of the g-th power of an elliptic curve over the rationals, that is the
rank of the abelian group of g-tuples of rational points. -/
noncomputable def powerRank (E : WeierstrassCurve ℚ) (g : ℕ) : Cardinal :=
  Module.rank ℤ (Fin g → E.toAffine.Point)

theorem main :
    -- rank of a power
    (∀ (E : WeierstrassCurve ℚ) (g : ℕ),
      powerRank E g = g * Module.rank ℤ E.toAffine.Point) ∧
    -- infinitely many elliptic curves, with distinct j-invariants, have positive rank
    {j : ℚ | ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic),
      E.j = j ∧ 1 ≤ Module.rank ℤ E.toAffine.Point}.Infinite ∧
    -- so in each dimension g infinitely many j-invariants have a g-th power of rank at least g
    (∀ g : ℕ, {j : ℚ | ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic),
      E.j = j ∧ (g : Cardinal) ≤ powerRank E g}.Infinite) ∧
    -- and a bound N that holds outside finitely many j-invariants satisfies g ≤ N
    (∀ g N : ℕ, {j : ℚ | ∃ (E : WeierstrassCurve ℚ) (_ : E.IsElliptic),
      E.j = j ∧ (N : Cardinal) < powerRank E g}.Finite → g ≤ N) := by
  sorry

end OMA.S_mo_292426
