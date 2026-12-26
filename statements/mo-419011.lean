import Mathlib

namespace OMA.S_mo_419011

open scoped TensorProduct

/-- 普通张量积嵌入 Laurent 级数环。像恰由系数张成有限维子空间的级数组成，
包含每个级数的所有上截断，且仅在系数代数有限维时等于整个级数环。 -/
theorem main :
    ∀ (k A : Type) [Field k] [CommRing A] [Algebra k A],
      letI : Module k (LaurentSeries k) := Algebra.toModule
      ∃ φ : A ⊗[k] LaurentSeries k →ₐ[k] LaurentSeries A,
        (∀ (a : A) (f : LaurentSeries k) (n : ℤ),
          (φ (a ⊗ₜ[k] f)).coeff n = f.coeff n • a) ∧
        Function.Injective φ ∧
        (∀ f : LaurentSeries A, f ∈ Set.range φ ↔
          FiniteDimensional k (Submodule.span k (Set.range f.coeff))) ∧
        (∀ (f : LaurentSeries A) (N : ℤ), HahnSeries.truncLT N f ∈ Set.range φ) ∧
        (Function.Surjective φ ↔ FiniteDimensional k A) := by sorry

end OMA.S_mo_419011
