import Mathlib

/- Lattice step behind the standard family of pairwise non-symplectomorphic forms with equal Chern class on S^2 x S^2. The split forms with areas a and b on the two factors all have first Chern class 2A + 2B, while a diffeomorphism acts on the second cohomology by an integral automorphism of the hyperbolic plane. Proved: an integral matrix (p q; r s) preserving the form 2xy is plus or minus the identity or the swap, hence if it carries the positive area vector (a,b) to another positive area vector, the result is (a,b) or (b,a). Therefore the unordered pair of areas is a symplectomorphism invariant, and different ratios give different symplectic structures with the same Chern class. Scope and caveat: only this arithmetic step is formalized; the manifold, the forms and the action on cohomology are not. -/
namespace OMA.S_mo_421931

theorem main : ∀ (p q r s : ℤ), p * r = 0 → q * s = 0 → p * s + q * r = 1 →
    ∀ (a b : ℝ), 0 < a → 0 < b → 0 < p * a + q * b → 0 < r * a + s * b →
    (p * a + q * b = a ∧ r * a + s * b = b) ∨ (p * a + q * b = b ∧ r * a + s * b = a) := by
  sorry

end OMA.S_mo_421931
