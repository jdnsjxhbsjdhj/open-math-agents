import Mathlib

/-!
# The cusp of the modular surface: the horoball Im z > 1 is precisely invariant

Source: https://mathoverflow.net/questions/406541
Credit: @Kay0k1

Model case (hyperbolic plane, lattice SL_2(Z), cusp at infinity) of the product structure
and pi_1-injectivity of the ends of a finite-volume hyperbolic manifold.
(1) For a real matrix of determinant 1 acting by Moebius maps on the upper half plane,
Im (g z) = Im z / |c z + d|^2. (2) For integers c, d with c nonzero and Im z > 1 this is
less than 1: such g moves every point of the horoball B = {Im z > 1} out of B.
(3) Precise invariance: if g in SL_2(Z) and both z and g z lie in B, then c = 0 and g acts as
an integer translation z -> z + n. Hence B / stabiliser embeds in the quotient surface as the
end (R/Z) x (1, infinity), a product of the closed flat manifold N = R/Z with a ray, and loops
of N are not killed in the quotient because distinct points of B are identified only by the
stabiliser of infinity. Scope: dimension 2 and SL_2(Z) only; the Margulis lemma, general
lattices, higher dimension (flat N covered by a torus) and the covering-space argument are
not formalized.
-/

namespace OMA.S_mo_406541

theorem main :
    (∀ (a b c d : ℝ) (z : ℂ), a * d - b * c = 1 → 0 < z.im →
        ((a * z + b) / (c * z + d)).im = z.im / Complex.normSq (c * z + d)) ∧
    (∀ (c d : ℤ) (z : ℂ), c ≠ 0 → 1 < z.im → z.im / Complex.normSq (c * z + d) < 1) ∧
    (∀ (a b c d : ℤ) (z : ℂ), a * d - b * c = 1 → 1 < z.im →
        1 < ((a * z + b) / (c * z + d)).im →
        c = 0 ∧ ∃ n : ℤ, (a * z + b) / (c * z + d) = z + n) := by
  sorry

end OMA.S_mo_406541
