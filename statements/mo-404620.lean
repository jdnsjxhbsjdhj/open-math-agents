import Mathlib

/-!
# When does H^2 of a 4-manifold with b_2 = 2 split like that of S^2 x S^2?

Source: https://mathoverflow.net/questions/404620
Credit: @Kay0k1

The post asks when a decomposition of the cohomology algebra as a tensor product A tensor B
forces a manifold to be a product. In dimension 4 with b_2 = 2 and no torsion the cohomology
ring is determined by the intersection form on H^2, a unimodular symmetric bilinear form
Q(v, w) = p v1 w1 + q (v1 w2 + v2 w1) + r v2 w2 on Z^2 with p r - q^2 = 1 or -1.
H*(X; Z) is isomorphic to H*(S^2) tensor H*(S^2) exactly when H^2 has a Z-basis a, b with
a^2 = b^2 = 0 and a b a generator (Splits below).

main gives the complete answer for all unimodular forms of rank 2:
Splits holds if and only if the form is even (p and r even); moreover an even unimodular
form of rank 2 automatically has determinant -1 (it is indefinite).
-/

namespace OMA.S_mo_404620

/-- The symmetric bilinear form with Gram matrix [[p, q], [q, r]] on Z^2. -/
def Q (p q r : ℤ) (v w : ℤ × ℤ) : ℤ := p * v.1 * w.1 + q * (v.1 * w.2 + v.2 * w.1) + r * v.2 * w.2

/-- H^2 has the shape of H^2(S^2 x S^2): a basis of two isotropic classes with unit product. -/
def Splits (B : ℤ × ℤ → ℤ × ℤ → ℤ) : Prop :=
  ∃ a b : ℤ × ℤ, B a a = 0 ∧ B b b = 0 ∧ IsUnit (B a b) ∧
    ∀ v : ℤ × ℤ, ∃! c : ℤ × ℤ, v = c.1 • a + c.2 • b

theorem main :
    ∀ p q r : ℤ, (p * r - q ^ 2 = 1 ∨ p * r - q ^ 2 = -1) →
      ((Splits (Q p q r) ↔ (Even p ∧ Even r)) ∧
        (Even p → Even r → p * r - q ^ 2 = -1)) := by
  sorry

end OMA.S_mo_404620
