import Mathlib

namespace OMA.S_mo_80344

open CategoryTheory AlgebraicGeometry

/-- 带有代数闭域的几何点。 -/
structure GeometricPoint (X : Scheme.{0}) where
  Ω : Type
  [field : Field Ω]
  [closed : IsAlgClosed Ω]
  point : Spec (.of Ω) ⟶ X

/-- 小 étale 站点中由有限态射组成的满子范畴的对象条件。 -/
def finiteEtale (X : Scheme.{0}) : ObjectProperty X.Etale :=
  fun Y => IsFinite Y.hom

/-- 几何点的纤维函子限制到有限 étale 概形上。 -/
noncomputable def fiber {X : Scheme.{0}} (p : GeometricPoint X) :
    (finiteEtale X).FullSubcategory ⥤ Type := by
  letI := p.field
  letI := p.closed
  exact (finiteEtale X).ι ⋙ (Scheme.pointSmallEtale p.point).fiber

/-- 通常的 étale 基本群胚，箭头为纤维函子之间的自然同构。 -/
noncomputable instance (X : Scheme.{0}) : SmallGroupoid (GeometricPoint X) where
  Hom p q := fiber p ≅ fiber q
  id p := Iso.refl (fiber p)
  comp f g := f ≪≫ g
  inv f := f.symm
  id_comp f := by apply Iso.ext; simp
  comp_id f := by apply Iso.ext; simp
  assoc f g h := by apply Iso.ext; simp
  inv_comp f := by apply Iso.ext; simp
  comp_inv f := by apply Iso.ext; simp

/-- 只考虑 étale 1-型。群胚的 nerve 是 Kan 复形，其同伦范畴恢复原群胚。 -/
theorem main : ∀ X : Scheme.{0},
    SSet.KanComplex (nerve (GeometricPoint X)) ∧
    Nonempty (SSet.hoFunctor.obj (nerve (GeometricPoint X)) ≅ Cat.of (GeometricPoint X)) := by sorry

end OMA.S_mo_80344
