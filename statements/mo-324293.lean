import Mathlib

/- Two projections of a modular correspondence modeled on points. A self-isogeny gives algebraicity from a nonzero diagonal specialization of a rational equation. On a Galois-stable component over a finite Galois field, uniqueness of the diagonal j-value gives rationality. The modular equation, equivariance and uniqueness must be supplied geometrically. -/
namespace OMA.S_mo_324293

theorem main : ∀ (K C : Type) [Field K] [Algebra ℚ K] (s t : C → K) (x : C), s x = t x →
    (∀ (Φ : K → K → K) (P : Polynomial ℚ), P ≠ 0 →
      (∀ y, Φ (s y) (t y) = 0) → (∀ z, Φ z z = Polynomial.aeval z P) →
      IsAlgebraic ℚ (s x)) ∧
    (∀ [FiniteDimensional ℚ K] [IsGalois ℚ K],
      (∀ σ : K ≃ₐ[ℚ] K, ∀ y, ∃ z, s z = σ (s y) ∧ t z = σ (t y)) →
      (∀ y, s y = t y → s y = s x) →
      ∃ q : ℚ, algebraMap ℚ K q = s x) := by
  sorry

end OMA.S_mo_324293
