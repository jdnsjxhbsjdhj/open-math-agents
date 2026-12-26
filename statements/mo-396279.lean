import Mathlib

/-!
# The Witt Algebra `Der(K[T;T⁻¹])`, `Lie(Aut(𝔻, 0))`, and `sl₂` Subalgebra

Source: https://mathoverflow.net/questions/396279 (question body introducing
the Witt algebra `W = Der(ℂ((z)))` and the embedding of `Lie(Aut(𝔻, 0))` in
Virasoro uniformization of `M_{g, 1^∞}`).

Modeling formal Laurent series algebraically by `LaurentPolynomial K` over a
field `K`, define the Witt derivations `L m := -T^{m+1} d/dT` characterized by
`(L m f).coeff n = -((n - m : ℤ) : K) * f.coeff (n - m)`:
1. Existence: there exists a family `L : ℤ → (LaurentPolynomial K →ₗ[K] LaurentPolynomial K)`
   with this exact coefficient formula (and `L m (T k) = -(k : K) • T (k + m)`).
2. Leibniz derivation rule: `L m (f * g) = L m f * g + f * L m g` for all `f, g`.
3. Witt Lie bracket: `L m (L n f) - L n (L m f) = ((m - n : ℤ) : K) • L (m + n) f`
   for all `m, n : ℤ` and `f`.
4. `Lie(Aut(𝔻, 0))` regularity: for every `m ≥ 0`, `L m` preserves the regular
   subalgebra `K[T]` (`∀ k < 0, f.coeff k = 0 → ∀ k < 0, (L m f).coeff k = 0`)
   and the maximal ideal `T K[T]` (`∀ k ≤ 0, f.coeff k = 0 → ∀ k ≤ 0, (L m f).coeff k = 0`),
   and `m, n ≥ 0 → m + n ≥ 0`.
5. `sl₂` subalgebra relations: `[L 1, L (-1)] = 2 L 0`, `[L 0, L 1] = -L 1`,
   `[L 0, L (-1)] = L (-1)`.

What is not formalized: the Virasoro central extension cocycle, infinite-mode
completion `ℂ((z))`, or the transitive action on `M_{g, 1^∞}`.

Credit: @yhay81
-/

namespace OMA.S_mo_396279

theorem main : ∀ (K : Type) [Field K], ∃ L : ℤ → (LaurentPolynomial K →ₗ[K] LaurentPolynomial K), (∀ (m : ℤ) (f : LaurentPolynomial K) (n : ℤ), (L m f).coeff n = -(((n - m : ℤ) : K)) * f.coeff (n - m)) ∧ (∀ (m k : ℤ), L m (LaurentPolynomial.T k) = (-(k : K)) • LaurentPolynomial.T (k + m)) ∧ (∀ (m : ℤ) (f g : LaurentPolynomial K), L m (f * g) = L m f * g + f * L m g) ∧ (∀ (m n : ℤ) (f : LaurentPolynomial K), L m (L n f) - L n (L m f) = ((m - n : ℤ) : K) • L (m + n) f) ∧ (∀ (m : ℤ), 0 ≤ m → ∀ f : LaurentPolynomial K, ((∀ k : ℤ, k < 0 → f.coeff k = 0) → ∀ k : ℤ, k < 0 → (L m f).coeff k = 0) ∧ ((∀ k : ℤ, k ≤ 0 → f.coeff k = 0) → ∀ k : ℤ, k ≤ 0 → (L m f).coeff k = 0)) ∧ (∀ f : LaurentPolynomial K, (L 1 (L (-1) f) - L (-1) (L 1 f) = (2 : K) • L 0 f) ∧ (L 0 (L 1 f) - L 1 (L 0 f) = -L 1 f) ∧ (L 0 (L (-1) f) - L (-1) (L 0 f) = L (-1) f)) := by sorry

end OMA.S_mo_396279
