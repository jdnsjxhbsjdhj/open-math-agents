import Mathlib

/- Degree two affine line cycles via the monic Chow polynomial. Over a domain equal sum and product classify unordered pairs. Over any nontrivial commutative ring a nonzero square-zero element gives a split deformation of the double origin invisible to both coefficients. This concerns infinitesimal points of the symmetric quotient only, without constructing a derived Chow space. -/
namespace OMA.S_mo_410633


theorem main : ∀ (R : Type) [CommRing R],
    ((∀ a b : R, a * b = 0 → a = 0 ∨ b = 0) →
      ∀ a b c d : R, a + b = c + d → a * b = c * d →
        (a = c ∧ b = d) ∨ (a = d ∧ b = c)) ∧
    (∀ e : R, e ≠ 0 → e * e = 0 →
      ∃ a b : R, a + b = 0 ∧ a * b = 0 ∧ a ≠ 0 ∧ b ≠ 0) := by
  sorry

end OMA.S_mo_410633
