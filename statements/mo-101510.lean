import Mathlib

namespace OMA.S_mo_101510

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

/-- 实现函子的锥何时能对源范畴中的所有交换方块函子化？
要求锥的两条结构映射都自然，等价于每个像态射都存在广义逆。
这里讨论的是普通三角范畴中选锥的障碍，不假定实现函子忠实或满。 -/
theorem main :
    ∀ (C D : Type 1) [Category.{0} C] [Category.{0} D]
      [Preadditive C] [Preadditive D] [HasZeroObject C] [HasZeroObject D]
      [HasShift C ℤ] [HasShift D ℤ]
      [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
      [Pretriangulated C] [Pretriangulated D]
      (R : C ⥤ D) [R.CommShift ℤ] [R.IsTriangulated],
      (∃ (K : Arrow C ⥤ D) (i : Arrow.rightFunc ⋙ R ⟶ K)
          (p : K ⟶ Arrow.leftFunc ⋙ R ⋙ shiftFunctor D (1 : ℤ)),
        ∀ a : Arrow C, Triangle.mk (R.map a.hom) (i.app a) (p.app a) ∈ distTriang D) ↔
      ∀ (X Y : C) (f : X ⟶ Y), ∃ r : R.obj Y ⟶ R.obj X, R.map f ≫ r ≫ R.map f = R.map f := by sorry

end OMA.S_mo_101510
