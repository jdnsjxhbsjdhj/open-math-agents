import Mathlib

/-!
# Honda Formal Group Law, Height `n`, and Frobenius Galois Action (MO 440138)

Source: https://mathoverflow.net/q/440138
Claims live in Question body:
- Question describes the Honda formal group law `Γ_n` over `𝔽_{p^n}` at a prime `p` and height
  `n ≥ 1`, characterized by `[p]_{Γ_n}(x) = x^{p^n}`, and mentions the Galois factor
  `Gal(𝔽_{p^n} / 𝔽_p)` inside the Morava stabilizer group
  `𝔾_n = Aut_{𝔽_{p^n}}(Γ_n) ⋊ Gal(𝔽_{p^n} / 𝔽_p)`.

Conventions mapped to Mathlib:
- Fix a prime `p : ℕ` (`[Fact p.Prime]`) and a commutative ring `R : Type u` with `[CharP R p]`.
  1. For every `n : ℕ`, the Honda `p`-series endomorphism `x ↦ x ^ (p ^ n)` is a ring homomorphism
     `R →+* R` (the `n`-th iterate of Frobenius), and its `k`-th compositional iterate is
     `x ↦ x ^ (p ^ (k * n))`.
  2. In `PowerSeries R`, the additive formal group law `G_a(X, Y) = X + Y` has `[p]_{G_a}(X) = 0`
     (infinite height), while the multiplicative formal group law `G_m(X, Y) = X + Y + X * Y` has
     `[p]_{G_m}(X) = (1 + X) ^ p - 1 = X ^ p` (height `1`).
  3. In `Polynomial R` (for `[Nontrivial R]`), the Honda `p`-series polynomial `X ^ (p ^ n)` is
     monic of degree `p ^ n`.
  4. For any finite field `K : Type u` of characteristic `p` with `Fintype.card K = p ^ n` and
     `1 ≤ n`, the Honda `p`-series fixes every element of `K` (`∀ x : K, x ^ (p ^ n) = x`),
     so the Frobenius ring automorphism `φ : K ≃+* K` (`x ↦ x ^ p`) satisfies `φ^[n] = id`,
     whereas for every `k : ℕ` with `1 ≤ k ∧ k < n`, `φ^[k] ≠ id` (so `φ` has exact order `n`,
     generating the cyclic Galois group `Gal(𝔽_{p^n} / 𝔽_p)`).

What is not stated: existence and uniqueness of the full formal group law `Γ_n` over `𝔽_{p^n}`
from its `p`-series, Landweber exactness, Morava `E`-theory `E_n` as an `E_∞`-ring spectrum, or
the pro-Galois descent spectral sequence.

Credit: @yhay81
-/

universe u

namespace OMA.S_mo_440138

/-- Honda `p`-series ring endomorphism `x ↦ x ^ (p ^ n)` on a commutative ring of characteristic `p`. -/
def hondaEnd (p n : ℕ) (R : Type u) [CommRing R] [Fact p.Prime] [CharP R p] : R →+* R :=
  iterateFrobenius R p n

/-- Multiplicative formal group law `G_m(X, Y) = X + Y + X * Y` on `PowerSeries R`. -/
noncomputable def fglMul {R : Type u} [CommRing R] (f g : PowerSeries R) : PowerSeries R :=
  f + g + f * g

/-- The Honda `p`-series is a ring homomorphism whose `k`-th iterate is `x ↦ x^(p^(k*n))`,
`G_a` has `[p](X) = 0`, `G_m` has `[p](X) = X^p`, `X^(p^n)` has degree `p^n`, and over any
finite field of cardinality `p^n` (`1 ≤ n`) Frobenius fixes `K` at power `n` and has exact order `n`. -/
theorem main : (∀ (p n k : ℕ) [Fact p.Prime] (R : Type u) [CommRing R] [CharP R p], (∀ x : R, hondaEnd p n R x = x ^ p ^ n) ∧ (∀ x : R, (hondaEnd p n R)^[k] x = x ^ p ^ (k * n)) ∧ (p • (PowerSeries.X : PowerSeries R) = 0) ∧ ((1 + (PowerSeries.X : PowerSeries R)) ^ p - 1 = PowerSeries.X ^ p) ∧ (∀ f g : PowerSeries R, 1 + fglMul f g = (1 + f) * (1 + g)) ∧ (Nontrivial R → (Polynomial.X ^ p ^ n : Polynomial R).Monic ∧ (Polynomial.X ^ p ^ n : Polynomial R).natDegree = p ^ n)) ∧ (∀ (p n : ℕ) [Fact p.Prime] (K : Type u) [Field K] [Fintype K] [CharP K p], 1 ≤ n → Fintype.card K = p ^ n → (∀ x : K, hondaEnd p n K x = x) ∧ (∀ k : ℕ, 1 ≤ k → k < n → ∃ x : K, hondaEnd p k K x ≠ x)) := by sorry

end OMA.S_mo_440138
