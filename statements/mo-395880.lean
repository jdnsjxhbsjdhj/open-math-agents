import Mathlib

/- MathOverflow 395880. Algebraic integration on the n-sphere, the homogeneous space SO(n+1)/SO(n), over any field of characteristic zero: there is exactly one normalised linear functional on the coordinate ring that is invariant under the Lie algebra of rotations, and it is given on monomials by an explicit rational formula. -/
namespace OMA.S_mo_395880
open MvPolynomial Nat

theorem main : ∀ (k : Type) [Field k] [CharZero k] (n : ℕ), 1 ≤ n →
    ∃ L : MvPolynomial (Fin (n+1)) k →ₗ[k] k,
      (L 1 = 1 ∧ (∀ f, L (((∑ i : Fin (n+1), (X i : MvPolynomial (Fin (n+1)) k) ^ 2) - 1) * f) = 0) ∧
        (∀ (i j : Fin (n+1)) (f : MvPolynomial (Fin (n+1)) k), L (X i * pderiv j f - X j * pderiv i f) = 0)) ∧
      (∀ a : Fin (n+1) →₀ ℕ, L (monomial a 1) =
        if (∀ i, Even (a i)) then
          (∏ i, (((a i - 1)‼ : ℕ) : k)) / ∏ m ∈ Finset.range ((∑ i, a i) / 2), ((n : k) + 1 + 2 * m)
        else 0) ∧
      (∀ L' : MvPolynomial (Fin (n+1)) k →ₗ[k] k,
        L' 1 = 1 → (∀ f, L' (((∑ i : Fin (n+1), (X i : MvPolynomial (Fin (n+1)) k) ^ 2) - 1) * f) = 0) →
        (∀ (i j : Fin (n+1)) (f : MvPolynomial (Fin (n+1)) k), L' (X i * pderiv j f - X j * pderiv i f) = 0) → L' = L) := by
  sorry

end OMA.S_mo_395880
