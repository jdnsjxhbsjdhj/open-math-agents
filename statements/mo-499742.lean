import Mathlib

namespace OMA.S_mo_499742

open CategoryTheory AlgebraicGeometry

/-- 光滑且拟紧的 S-概形，以所有 S-态射为态射。 -/
abbrev Sm (S : Scheme.{0}) :=
  MorphismProperty.Over (@Smooth ⊓ @QuasiCompact) ⊤ S

abbrev base (S : Scheme.{0}) : Sm S :=
  MorphismProperty.Over.mk ⊤ (𝟙 S) ⟨inferInstance, inferInstance⟩

noncomputable abbrev line (S : Scheme.{0}) (h : Smooth (𝔸(Unit; S) ↘ S)) : Sm S :=
  MorphismProperty.Over.mk ⊤ (𝔸(Unit; S) ↘ S) ⟨h, inferInstance⟩

def toBase {S : Scheme.{0}} (X : Sm S) : X ⟶ base S :=
  MorphismProperty.Over.homMk X.hom (Category.comp_id X.hom)

/-- 若空概形可由空筛覆盖，则所有集合值层都把仿射直线投影变成同构
当且仅当每个筛都是覆盖筛。 -/
theorem main :
    ∀ (S : Scheme.{0}), ∃ h : Smooth (𝔸(Unit; S) ↘ S),
      ∀ (J : GrothendieckTopology (Sm S)),
        (∀ X : Sm S, IsEmpty X.left → ⊥ ∈ J X) →
        ((∀ F : Sheaf J (Type 1), IsIso (F.obj.map (toBase (line S h)).op)) ↔ J = ⊤) := by sorry

end OMA.S_mo_499742
