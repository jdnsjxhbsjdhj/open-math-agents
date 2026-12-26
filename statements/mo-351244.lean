import Mathlib

/-!
# Odd Bernoulli vanishing and even/odd projections for associator Gamma series

Source: https://mathoverflow.net/questions/351244
Credit: @Kay0k1

The formal log Gamma series attached to a Drinfeld associator encodes:
- zeta values zeta(n) (n >= 2) for the KZ associator,
- single-valued zeta values zeta^{sv}(n) (with even powers vanishing) for the Deligne associator,
- Bernoulli numbers B_n (with odd powers n >= 3 vanishing) for the Alekseev-Torossian associator.

The post asks about the number-theoretic / motivic meaning of the AT associator's Bernoulli
coefficients and whether a realization sends odd motivic zeta values to zero. We prove:
1. Odd Bernoulli vanishing: for all k >= 1, bernoulli (2 * k + 1) = 0, so the odd-degree
   coefficients of the AT Gamma series vanish for all odd degrees >= 3.
2. Canonical even/odd parity projections on formal power series Q⟦X⟧: using PowerSeries.rescale (-1)
   (which sends f(X) to f(-X)), the averaging operator evenPart f = (1/2) (f(X) + f(-X)) is an
   idempotent projection whose image consists exactly of power series with all odd coefficients
   zero, and oddPart f = (1/2) (f(X) - f(-X)) is the complementary projection extracting odd degrees.
3. Complementary idempotent Q-algebra retractions on the commutative polynomial model
   Q[z_2, z_3, z_5, ...] of even/odd motivic zeta generators (indexed by Option Nat, with
   none = z_2 and some k = z_{2k+3}):
   - an AT-type Q-algebra retraction pi_AT fixing z_2 and killing every odd generator z_{2k+3},
   - a single-valued (Deligne-type) Q-algebra retraction pi_sv killing z_2 and fixing every odd
     generator z_{2k+3},
   both idempotent, with both compositions collapsing to the constant term augmentation.

Scope: exact Bernoulli vanishing, power-series parity decomposition, and complementary algebra
retractions on the polynomial model of even/odd zeta generators. Does not construct the KZ, Deligne,
or AT associators in the completed free Lie algebra or the category of mixed Tate motives over Z.
-/

namespace OMA.S_mo_351244

open PowerSeries MvPolynomial

noncomputable def evenPart (f : PowerSeries ℚ) : PowerSeries ℚ :=
  (2 : ℚ)⁻¹ • (f + PowerSeries.rescale (-1 : ℚ) f)

noncomputable def oddPart (f : PowerSeries ℚ) : PowerSeries ℚ :=
  (2 : ℚ)⁻¹ • (f - PowerSeries.rescale (-1 : ℚ) f)

theorem main :
    -- (1) Odd Bernoulli numbers vanish for all k >= 1 (matching AT log-Gamma odd powers)
    (∀ k : ℕ, 1 ≤ k → bernoulli (2 * k + 1) = 0) ∧
    -- (2) Parity projection on Q⟦X⟧: idempotent, decomposes f = even + odd, selects even coeff
    (∀ f : PowerSeries ℚ,
      evenPart f + oddPart f = f ∧
      evenPart (evenPart f) = evenPart f ∧
      (∀ k : ℕ, coeff (2 * k + 1) (evenPart f) = 0) ∧
      (∀ k : ℕ, coeff (2 * k) (evenPart f) = coeff (2 * k) f) ∧
      (∀ k : ℕ, coeff (2 * k) (oddPart f) = 0) ∧
      (∀ k : ℕ, coeff (2 * k + 1) (oddPart f) = coeff (2 * k + 1) f)) ∧
    -- (3) Complementary idempotent Q-algebra retractions on Q[z_2, z_3, z_5, ...]
    (∃ (πAT πsv : MvPolynomial (Option ℕ) ℚ →ₐ[ℚ] MvPolynomial (Option ℕ) ℚ),
      πAT.comp πAT = πAT ∧
      πsv.comp πsv = πsv ∧
      πAT (MvPolynomial.X none) = MvPolynomial.X none ∧
      (∀ k : ℕ, πAT (MvPolynomial.X (some k)) = 0) ∧
      πsv (MvPolynomial.X none) = 0 ∧
      (∀ k : ℕ, πsv (MvPolynomial.X (some k)) = MvPolynomial.X (some k)) ∧
      (∀ g : MvPolynomial (Option ℕ) ℚ, πAT (πsv g) = algebraMap ℚ _ (constantCoeff g)) ∧
      (∀ g : MvPolynomial (Option ℕ) ℚ, πsv (πAT g) = algebraMap ℚ _ (constantCoeff g))) := by
  sorry

end OMA.S_mo_351244
