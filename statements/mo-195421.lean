import Mathlib

namespace OMA.S_mo_195421

/- Special reducible quintic in projective three-space. Take w²abc with a=x-y, b=y-z, c=z-x. Every line in w=0 has multiplicity at least two. Points on the diagonal a=b=c=0 and points on any of the three traces in that plane have multiplicity at least three. Proved as ideal-power tests for nonzero factors, without general position or identification of the historical problem. -/

theorem main :
    ∀ (R : Type) [CommRing R] [IsDomain R] (w a b c : R),
      w ≠ 0 → a ≠ 0 → b ≠ 0 → c ≠ 0 →
      w^2 * (a*b*c) ≠ 0 ∧
      (∀ I : Ideal R, w ∈ I → w^2 * (a*b*c) ∈ I^2) ∧
      ∀ I : Ideal R, ((a ∈ I ∧ b ∈ I ∧ c ∈ I) ∨
        (w ∈ I ∧ (a ∈ I ∨ b ∈ I ∨ c ∈ I))) → w^2 * (a*b*c) ∈ I^3 := by
  sorry

end OMA.S_mo_195421
