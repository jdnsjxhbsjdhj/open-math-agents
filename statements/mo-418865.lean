import Mathlib

/-!
Source: https://mathoverflow.net/questions/418865
Credit: @Kay0k1

Low-degree rigidity for simply connected minimal Sullivan models. Model d on degree three generators with target the quadratic products of degree two generators. Equal dimensions of H3 (kernel) and equal quadratic relation spaces (range) force equal generator counts. No higher degree classification.
-/

namespace OMA.S_mo_418865

theorem main :
  ∀ {U V Q : Type} [AddCommGroup U] [Module ℚ U] [FiniteDimensional ℚ U]
    [AddCommGroup V] [Module ℚ V] [FiniteDimensional ℚ V]
    [AddCommGroup Q] [Module ℚ Q] (d : U →ₗ[ℚ] Q) (e : V →ₗ[ℚ] Q),
    Module.finrank ℚ (LinearMap.ker d) = Module.finrank ℚ (LinearMap.ker e) →
    LinearMap.range d = LinearMap.range e →
    Nonempty (U ≃ₗ[ℚ] V) := by
  sorry

end OMA.S_mo_418865
