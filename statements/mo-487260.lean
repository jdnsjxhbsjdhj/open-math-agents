import Mathlib

/-!
Source: https://mathoverflow.net/questions/487260
Credit: @Kay0k1

Canonical divisor and blow-ups.
Intersection-theoretic content of the exercise and of its singular (semistable) variant.
(1) Regular centre: with K' = pi^*K + E, strict transform G' = pi^*G - mu E, E.E = -1 and E orthogonal to pullbacks,
one gets K'.G' = K.G + mu and G'.G' = G.G - mu^2.
(2) Node of thickness e = n + 1 (an A_n point): on the minimal resolution, a chain of n rational (-2)-curves, the
discrepancies a_i in K' = pi^*K + sum a_i E_i satisfy 2 a_i = a_(i-1) + a_(i+1) with a_0 = a_(n+1) = 0 by
adjunction, and this forces all a_i = 0. So the resolution is crepant and no +E term appears; statement (a) does
not carry over verbatim to singular centres.
Not proved: existence of the pullback and of the canonical divisor on the arithmetic surface, and the adjunction
inputs themselves.
-/

namespace OMA.S_mo_487260

theorem main :
  (∀ (M N : Type) [AddCommGroup M] [AddCommGroup N] (b : M →+ M →+ ℤ) (b' : N →+ N →+ ℤ)
      (π : M →+ N) (E : N) (K Γ : M) (μ : ℤ),
      (∀ x y, b' x y = b' y x) → (∀ x y, b' (π x) (π y) = b x y) →
      (∀ x, b' (π x) E = 0) → b' E E = -1 →
      b' (π K + E) (π Γ - μ • E) = b K Γ + μ ∧
      b' (π Γ - μ • E) (π Γ - μ • E) = b Γ Γ - μ ^ 2) ∧
  (∀ (n : ℕ) (a : ℕ → ℤ), a 0 = 0 → a (n + 1) = 0 →
      (∀ i, i < n → 2 * a (i + 1) = a i + a (i + 2)) →
      ∀ i, i ≤ n + 1 → a i = 0) := by
  sorry

end OMA.S_mo_487260
