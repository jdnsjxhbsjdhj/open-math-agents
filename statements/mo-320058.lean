import Mathlib

/-!
Source: https://mathoverflow.net/questions/320058
Credit: @Kay0k1

Different definitions of Stiefel-Whitney classes. The post asks for a direct comparison of
(1) the mod 2 Euler class of the external tensor product of the tautological line bundle with E,
(2) the obstruction theoretic definition, (3) the Thom-Steenrod definition.

Scope: the universal split case. For a sum of k line bundles over a product of k copies of
infinite real projective space, the cohomology ring is the polynomial ring over F_2 in the classes
x_1, ..., x_k, the Thom class restricts along the zero section to the Euler class x_1 ... x_k, the
total Steenrod square is the ring map x_i to x_i + x_i^2, and the Euler class of the twisted
bundle is the product of the a + x_i. These standard identifications are the modelling input and
are written as definitions. The result compares (1) and (3) inside this ring. For (2) only the
expected vanishing in the presence of trivial summands is proved, not a comparison with the
obstruction cocycle. The passage to arbitrary bundles (the splitting principle) is not formalized.
-/

namespace OMA.S_mo_320058

open MvPolynomial

/-- The mod 2 cohomology ring of a product of k copies of infinite real projective space. -/
abbrev H (k : ℕ) := MvPolynomial (Fin k) (ZMod 2)

/-- The total Steenrod square: the ring map with Sq x = x + x^2 on classes of degree one. -/
noncomputable def totalSq (k : ℕ) : H k →ₐ[ZMod 2] H k :=
  aeval fun i => X i + X i ^ 2

/-- The operation Sq^j on a class of degree d: the part of degree d + j of the total square. -/
noncomputable def sq (k d j : ℕ) (u : H k) : H k :=
  homogeneousComponent (d + j) (totalSq k u)

/-- The Euler class of the sum of the k tautological line bundles, which is also the restriction
of its Thom class to the zero section. -/
noncomputable def euler (k : ℕ) : H k := ∏ i, X i

/-- The Euler class of the external tensor product with the tautological line bundle, as a
polynomial in the generator a (written Polynomial.X) of the extra projective space. -/
noncomputable def twistedEuler (k : ℕ) : Polynomial (H k) :=
  ∏ i, (Polynomial.X + Polynomial.C (X i))

/-- Definition (1): the coefficient of a^(k-j) in the twisted Euler class. -/
noncomputable def wEuler (k j : ℕ) : H k := (twistedEuler k).coeff (k - j)

/-- Definition (3): w is the j-th Thom-Steenrod class when Sq^j of the Thom class is the image of w
under the Thom isomorphism, that is, multiplication by the Thom class. -/
def IsThomClass (k j : ℕ) (w : H k) : Prop := sq k k j (euler k) = euler k * w

/-- The two definitions agree (and the Thom-Steenrod class is unique), they are given by the
elementary symmetric polynomials, Sq^j of the Thom class vanishes above the rank, the two total
classes are related by one identity, and the classes satisfy the obstruction theoretic vanishing:
w_j dies once more than k - j of the line bundles are made trivial. -/
theorem main :
    ∀ k : ℕ,
      (∀ j ≤ k, ∀ w : H k, IsThomClass k j w ↔ w = wEuler k j) ∧
      (∀ j ≤ k, wEuler k j = esymm (Fin k) (ZMod 2) j) ∧
      (∀ j, k < j → sq k k j (euler k) = 0) ∧
      (∑ j ∈ Finset.range (k + 1),
          Polynomial.C (sq k k j (euler k)) * Polynomial.X ^ (k - j) =
        Polynomial.C (euler k) * twistedEuler k) ∧
      (∀ (S : Finset (Fin k)) (j : ℕ), j ≤ k → k < j + S.card →
        aeval (fun i => if i ∈ S then (0 : H k) else X i) (wEuler k j) = 0) := by
  sorry

end OMA.S_mo_320058
