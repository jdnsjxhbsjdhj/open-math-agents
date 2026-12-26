import Mathlib

/- Numerical obstruction for type (1,7) abelian surfaces. Given the expected dimensions of symmetric powers and section spaces and surjectivity in degree two, the quadratic kernel vanishes and at least 21 independent cubics occur. This does not establish quadratic normality or generation in degree three. -/
namespace OMA.S_mo_17016

theorem main : ∀ (K : Type) [Field K] (A B C D : Type)
    [AddCommGroup A] [Module K A] [FiniteDimensional K A]
    [AddCommGroup B] [Module K B] [FiniteDimensional K B]
    [AddCommGroup C] [Module K C] [FiniteDimensional K C]
    [AddCommGroup D] [Module K D] [FiniteDimensional K D]
    (q : A →ₗ[K] B) (c : C →ₗ[K] D),
    Module.finrank K A = 28 → Module.finrank K B = 28 →
    Module.finrank K C = 84 → Module.finrank K D = 63 →
    Function.Surjective q →
    LinearMap.ker q = ⊥ ∧ 21 ≤ Module.finrank K (LinearMap.ker c) := by
  sorry

end OMA.S_mo_17016
