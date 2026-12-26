import Mathlib

/- Characteristic class bookkeeping for the Smith homomorphism. If Y is the zero locus of k copies of a real line bundle with first class x, the restriction of the ambient total Stiefel Whitney class is the class of Y times one plus x to the k. When the ambient first and second classes vanish, this forces the first class of Y to be k x and the second to be the binomial of k plus one over two times x squared, with period four in k. Scope: the Whitney formula computation in degrees at most two over any commutative ring of characteristic two; no bordism groups or isomorphism theorem. -/
namespace OMA.S_mo_168358

def SmithNormal (A : Type) [CommRing A] (w1 w2 x : A) (k : ℕ) : Prop :=
  ((1 + Polynomial.C w1 * Polynomial.X + Polynomial.C w2 * Polynomial.X ^ 2) *
      (1 + Polynomial.C x * Polynomial.X) ^ k).coeff 1 = 0 ∧
  ((1 + Polynomial.C w1 * Polynomial.X + Polynomial.C w2 * Polynomial.X ^ 2) *
      (1 + Polynomial.C x * Polynomial.X) ^ k).coeff 2 = 0

theorem main : ∀ (A : Type) [CommRing A] [CharP A 2] (w1 w2 x : A),
    (∀ k : ℕ, SmithNormal A w1 w2 x k ↔
      w1 = (k : A) * x ∧ w2 = (Nat.choose (k + 1) 2 : A) * x ^ 2) ∧
    (∀ j : ℕ, (SmithNormal A w1 w2 x (4 * j + 1) ↔ w1 = x ∧ w2 = x ^ 2) ∧
      (SmithNormal A w1 w2 x (4 * j + 2) ↔ w1 = 0 ∧ w2 = x ^ 2) ∧
      (SmithNormal A w1 w2 x (4 * j + 3) ↔ w1 = x ∧ w2 = 0) ∧
      (SmithNormal A w1 w2 x (4 * j + 4) ↔ w1 = 0 ∧ w2 = 0)) := by
  sorry

end OMA.S_mo_168358
