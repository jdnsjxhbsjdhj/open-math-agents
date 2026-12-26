import Mathlib

namespace OMA.S_mo_480195

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open scoped ZeroObject

universe w v u

/-- Relations of the Grothendieck group of a pretriangulated category. -/
def k0Rel (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] : AddSubgroup (FreeAbelianGroup C) :=
  AddSubgroup.closure {x | ∃ T ∈ distTriang C,
    x = FreeAbelianGroup.of T.obj₂ - FreeAbelianGroup.of T.obj₁ - FreeAbelianGroup.of T.obj₃}

theorem main : (∀ (C : Type u) [Category.{v} C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (X : C),
      (QuotientAddGroup.mk (FreeAbelianGroup.of (X⟦(2 : ℤ)⟧)) : FreeAbelianGroup C ⧸ k0Rel C)
        = QuotientAddGroup.mk (FreeAbelianGroup.of X)) ∧
    (∀ (A : Type u) [Category.{v} A] [Abelian A] [HasDerivedCategory.{w} A],
      (shiftFunctor (DerivedCategory A) (2 : ℤ)).IsEquivalence ∧
      ∀ M : A, ¬ IsZero M →
        IsEmpty (((DerivedCategory.singleFunctor A 0).obj M)⟦(2 : ℤ)⟧
            ≅ (DerivedCategory.singleFunctor A 0).obj M) ∧
        IsEmpty (shiftFunctor (DerivedCategory A) (2 : ℤ) ≅ 𝟭 (DerivedCategory A))) := by
  sorry

end OMA.S_mo_480195
