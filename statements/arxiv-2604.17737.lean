import Mathlib

/-!
# The groups behind the Gompf-Scharlemann-Thompson links: trivial exactly for consecutive exponents

Source: https://arxiv.org/abs/2604.17737
Credit: @Kay0k1

The links of Gompf, Scharlemann and Thompson are tied to the balanced presentations with generators x, y and relators
x y x = y x y and x^m = y^n with consecutive exponents: if such a link is handleslide trivial, the presentation is trivial under
Andrews-Curtis moves.  The first requirement for this is that the presented group is trivial.

main proves, for all exponents m and n:
1. the group presented by x y x = y x y and x^m = y^n is trivial if and only if m and n are consecutive;
2. in every group with two elements x, y which satisfy the two relations, x^m = x^n and y^m = y^n.
-/

namespace OMA.S_arxiv_2604_17737

/-- The relators x y x (y x y)^-1 and x^m y^-n on the generators x = 0 and y = 1. -/
def rels (m n : ℕ) : Set (FreeGroup (Fin 2)) :=
  {FreeGroup.of 0 * FreeGroup.of 1 * FreeGroup.of 0 * (FreeGroup.of 1 * FreeGroup.of 0 * FreeGroup.of 1)⁻¹,
    FreeGroup.of 0 ^ m * (FreeGroup.of 1 ^ n)⁻¹}

theorem main : ∀ m n : ℕ,
    -- the presented group is trivial exactly for consecutive exponents
    (Subsingleton (PresentedGroup (rels m n)) ↔ (m = n + 1 ∨ n = m + 1)) ∧
    -- in every group the two relations force x^m = x^n and y^m = y^n
    (∀ (G : Type) [Group G] (x y : G), x * y * x = y * x * y → x ^ m = y ^ n → x ^ m = x ^ n ∧ y ^ m = y ^ n) := by
  sorry

end OMA.S_arxiv_2604_17737
