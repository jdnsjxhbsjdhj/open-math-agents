import Mathlib

/- Classical commutative-ring integrability theorem for formal deformations of Weierstrass
elliptic curves over an I-adically complete local ring (A, I): any compatible family of
Weierstrass curves W_n over A / I^n integrates uniquely to a Weierstrass curve W over A
reducing to W_n mod I^n for all n. Moreover, if the special fiber W_1 over A / I has unit
discriminant (i.e. is smooth/elliptic), then the integrated curve W over A also has unit
discriminant. This captures the classical Weierstrass integrability core behind formal
deformations of Ell, not Lurie's non-connective spectral Deligne-Mumford stack theorem in SAG. -/
namespace OMA.S_mo_514305

theorem main :
    ∀ (A : Type*) [CommRing A] [IsLocalRing A]
      (I : Ideal A) [IsAdicComplete I A],
      I = IsLocalRing.maximalIdeal A →
      ∀ (W : ∀ n : ℕ, WeierstrassCurve (A ⧸ I ^ n)),
        (∀ n : ℕ, (W (n + 1)).map (Ideal.Quotient.factor (Ideal.pow_le_pow_right n.le_succ)) = W n) →
        ∃! W_inf : WeierstrassCurve A,
          (∀ n : ℕ, W_inf.map (Ideal.Quotient.mk (I ^ n)) = W n) ∧
          (IsUnit (W 1).Δ → IsUnit W_inf.Δ) := by
  sorry

end OMA.S_mo_514305
