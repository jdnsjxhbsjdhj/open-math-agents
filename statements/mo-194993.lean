import Mathlib

namespace OMA.S_mo_194993

open AlgebraicGeometry CategoryTheory

/-- 整闭子概形的基本循环。其泛点的系数为一。 -/
noncomputable def fundamentalCycle {X : Scheme.{0}}
    (J : {I : X.IdealSheafData // AlgebraicGeometry.IsIntegral I.subscheme}) :
    AlgebraicCycle X ℤ := by
  classical
  letI := J.property
  exact Function.locallyFinsuppWithin.single (J.val.subschemeι (genericPoint J.val.subscheme)) 1

/-- 在非空开集 U 上，Hilbert 参数由整闭子概形区分，映射 f 在闭点上
给出相应的基本循环。则 f 在 U 上普遍单射，且源与概形论像在 C 上双有理。
支配 C 等价于在 C 的某稠密开集上，整个原像落在 U 内且限制映射为同构。 -/
theorem main :
    ∀ (X H C : Scheme.{0}) [AlgebraicGeometry.IsIntegral H] [AlgebraicGeometry.IsIntegral C]
      (p : C ⟶ Spec (.of ℂ)) [LocallyOfFiniteType p]
      (f : H ⟶ C) [LocallyOfFiniteType f] [QuasiCompact f] [IsSeparated f]
      (U : H.Opens) [Nonempty U]
      (I : closedPoints U.toScheme ↪
        {J : X.IdealSheafData // AlgebraicGeometry.IsIntegral J.subscheme})
      (Z : closedPoints C → AlgebraicCycle X ℤ),
      (∀ u, ∃ c : closedPoints C, (U.ι ≫ f) u.val = c.val ∧
        Z c = fundamentalCycle (I u)) →
      UniversallyInjective (U.ι ≫ f) ∧
      Scheme.BirationalOver f f.imageι ∧
      (IsDominant f ↔ ∃ V : C.Opens,
        Dense (V : Set C) ∧ f ⁻¹ᵁ V ≤ U ∧ IsIso (f ∣_ V)) := by sorry

end OMA.S_mo_194993
