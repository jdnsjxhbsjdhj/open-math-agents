import Mathlib

/-!
Source: https://mathoverflow.net/questions/393668
Credit: @Kay0k1

Critical-line phase decomposition explaining the oscillatory pattern of
Im(L(13 + i*t)) for a modular L-function whose completed function
Lambda(s) = G(s) * L(s) satisfies the functional equation Lambda(26 - s) = Lambda(s)
and Schwarz symmetry conj(Lambda(s)) = Lambda(conj s).

More generally, for any critical line Re(s) = c (with c = 13 for weight 26,
c = 11 for weight 22, c = 10 for weight 20):
1. Lambda(c + t*I) is purely real.
2. Writing G(c + t*I) = r * exp(I * theta) with r > 0, the imaginary part of L
   on the critical line decomposes as Im(L(c + t*I)) = -Z * sin(theta),
   where Z = Re(Lambda(c + t*I)) / r is the real Hardy-type amplitude.
3. Consequently |Im(L(c + t*I))| <= |Z|, and the zeros of Im(L(c + t*I))
   are precisely the zeros of Z together with the phase nodes sin(theta) = 0.
-/

namespace OMA.S_mo_393668

theorem main :
  ∀ (c t r θ : ℝ) (G L : ℂ → ℂ),
    0 < r →
    (∀ s : ℂ, G (2 * c - s) * L (2 * c - s) = G s * L s) →
    (∀ s : ℂ, starRingEnd ℂ (G s * L s) = G (starRingEnd ℂ s) * L (starRingEnd ℂ s)) →
    G (c + t * Complex.I) = r * Complex.exp (θ * Complex.I) →
    let Z : ℝ := (G (c + t * Complex.I) * L (c + t * Complex.I)).re / r
    (G (c + t * Complex.I) * L (c + t * Complex.I)).im = 0 ∧
    (L (c + t * Complex.I)).im = -Z * Real.sin θ ∧
    |(L (c + t * Complex.I)).im| ≤ |Z| ∧
    ((L (c + t * Complex.I)).im = 0 ↔ Z = 0 ∨ Real.sin θ = 0) := by
  sorry

end OMA.S_mo_393668
