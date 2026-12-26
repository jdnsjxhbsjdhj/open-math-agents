import Mathlib

/-!
# Cancellation of two path masses in affine type A

Jérémie Guilhot, Eloise Little, and James Parkinson,
*On J-folded alcove paths and combinatorial representations of affine Hecke algebras*,
the combined path-mass degree bound in the proof of Lemma 7.7, case (4).
https://arxiv.org/abs/2212.10781

For the two initial segments paired in that case, their masses are
q − q⁻¹ and −q⁻¹(q − q⁻¹)² times the common tail mass. If the tail mass
has degree at most one, the combined contribution has degree at most zero.
-/

open LaurentPolynomial

namespace OMA.S_arxiv_2212_10781

noncomputable def pairedMass (tail : LaurentPolynomial ℤ) : LaurentPolynomial ℤ :=
  (T 1 - T (-1)) * tail - T (-1) * (T 1 - T (-1)) ^ 2 * tail

theorem main : ∀ (tail : LaurentPolynomial ℤ) (htail : tail.degree ≤ 1),
    (pairedMass tail).degree ≤ 0 := by
  sorry

end OMA.S_arxiv_2212_10781
