/-
Grothendieck ring non-domain obstruction: zero divisors, cancellation, and k[x,y]/(xy) witness

Source: https://mathoverflow.net/questions/245145
Recalling that the Grothendieck ring K₀(Var_k) is not an integral domain in
characteristic 0 (Borisov) and asking whether the same is known in
characteristic p > 0, the question focuses on whether K₀(Var_k) has zero
divisors.

We formalize the exact ring-theoretic zero-divisor, cancellation, and
realization obstructions governing whether a Grothendieck ring is a domain:
1. Integral-domain cancellation law vs zero-divisor witness:
   - For ANY commutative ring R, if there exist nonzero x, y : R with
     x * y = 0, then R is NOT an integral domain (¬ IsDomain R);
   - Equivalently, if IsDomain R and (A - B) * C = 0 with C ≠ 0, then A = B
     (so under any ring homomorphism χ : R →+* ℤ, χ(A) = χ(B)!);
   - Conversely, if χ : R →+* ℤ satisfies χ(A) ≠ χ(B) and C ≠ 0 with
     (A - B) * C = 0, then R is NOT an integral domain!
2. Explicit characteristic-free non-domain ring witness k[x, y] / (x * y):
   For ANY nontrivial commutative ring k (in particular ANY field k of ANY
   characteristic p > 0 or 0!), the quotient ring
     Q := MvPolynomial (Fin 2) k ⧸ Ideal.span {X 0 * X 1}
   is NOT an integral domain (¬ IsDomain Q), witnessed by nonzero classes
   bar(X 0) ≠ 0 and bar(X 1) ≠ 0 with bar(X 0) * bar(X 1) = 0!
3. Non-vanishing of the Lefschetz-line realization 𝕃 = [𝔸¹]:
   For ANY ring homomorphism χ : R →+* ℤ and ANY element L : R with χ(L) ≥ 2
   (modeling point count #𝔽_q(𝔸¹) = q ≥ 2!), L ≠ 0, L ≠ 1, and L^n ≠ 1 for ALL n ≥ 1!

Not formalized: determining whether K₀(Var_k) itself is an integral domain in
characteristic p > 0 (or Borisov's zero divisor in characteristic 0).

Conventions: Explicit universe u; quotient ring via MvPolynomial and Ideal.Quotient.
Credit: @yhay81
-/
import Mathlib

namespace OMA.S_mo_245145

universe u

theorem main : (∀ (R : Type u) [CommRing R], (∃ x y : R, x ≠ 0 ∧ y ≠ 0 ∧ x * y = 0) → ¬ IsDomain R) ∧ (∀ (R : Type u) [CommRing R] (χ : R →+* ℤ) (A B C : R), χ A ≠ χ B → C ≠ 0 → (A - B) * C = 0 → ¬ IsDomain R) ∧ (∀ (k : Type u) [CommRing k] [Nontrivial k], ¬ IsDomain (MvPolynomial (Fin 2) k ⧸ Ideal.span {(MvPolynomial.X 0 * MvPolynomial.X 1 : MvPolynomial (Fin 2) k)})) ∧ (∀ (R : Type u) [CommRing R] (χ : R →+* ℤ) (L : R), 2 ≤ χ L → L ≠ 0 ∧ L ≠ 1 ∧ ∀ n : ℕ, 1 ≤ n → L ^ n ≠ 1) := by sorry

end OMA.S_mo_245145
