import Mathlib

/- Local tangent obstruction for a curve presented in three coordinates. If every defining equation has zero linear term at a point, its joint tangent kernel cannot inject linearly into a plane. This is a rejection test only and assumes the tangent description and immersion criterion. -/
namespace OMA.S_mo_334325


theorem main : ∀ (ι : Type) (J : ι → (Fin 3 → ℂ) →ₗ[ℂ] ℂ),
    (∀ i, J i = 0) →
    ¬ ∃ L : (Fin 3 → ℂ) →ₗ[ℂ] (Fin 2 → ℂ),
      ∀ v, (∀ i, J i v = 0) → L v = 0 → v = 0 := by
  sorry

end OMA.S_mo_334325
