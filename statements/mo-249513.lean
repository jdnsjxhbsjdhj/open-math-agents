import Mathlib

/- Can the cohomology of a mapping space be computed from the cohomology of the two spaces. Not by any formula producing finite dimensional output from finite dimensional input. In degree zero, real cohomology is the space of locally constant functions. For the circle it has dimension one, but for the space of maps from the circle to the circle it is infinite dimensional, because the winding number is locally constant and takes every integer value. For a finite discrete source the mapping space is just a product. The statement treats topological mapping spaces in degree zero; it does not construct a cohomology theory for smooth toposes. -/

namespace OMA.S_mo_249513

abbrev H0 (X : Type) [TopologicalSpace X] := LocallyConstant X ℝ

theorem main :
    Module.finrank ℝ (H0 Circle) = 1 ∧
    (∃ deg : LocallyConstant C(Circle, Circle) ℤ, Function.Surjective deg) ∧
    ¬ Module.Finite ℝ (H0 C(Circle, Circle)) ∧
    (∀ (n : ℕ) (M : Type) [TopologicalSpace M], Nonempty (C(Fin n, M) ≃ₜ (Fin n → M))) := by
  sorry

end OMA.S_mo_249513
