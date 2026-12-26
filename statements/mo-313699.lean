import Mathlib

/-!
# Tannaka duality for ind-finite sets

Source: https://mathoverflow.net/questions/313699

The post asks whether maps X -> Y of nice DG indschemes correspond to functors
IndCoh(Y) -> IndCoh(X), as in the Tannaka duality of Lurie. Main treats the indschemes that are
unions of finite sets of points: a set X is the filtered colimit, along closed embeddings, of its
finite subsets, each being a finite disjoint union of copies of Spec k. For infinite X this
indscheme is not quasi-compact. The heart of IndCoh(X) = QCoh(X) is the category of families of
vector spaces indexed by X, with the pointwise tensor product, and a map f from X to Y acts by
pullback of families.

Main shows that every k-linear functor from families on Y to families on X that preserves small
colimits and the unit object is the pullback along exactly one map from X to Y, and that a
pullback has no automorphisms that are the identity on the unit object. In particular this holds
for colimit preserving symmetric monoidal functors and their monoidal automorphisms.
-/

namespace OMA.S_mo_313699

open CategoryTheory

/-- Quasi-coherent sheaves on the discrete indscheme X: families of vector spaces. -/
abbrev QC (k : Type) [Field k] (X : Type) : Type 1 := X → ModuleCat.{0} k

/-- Pullback of sheaves along a map f. -/
def pull (k : Type) [Field k] {X Y : Type} (f : X → Y) : QC k Y ⥤ QC k X where
  obj M := fun x => M (f x)
  map g := fun x => g (f x)

/-- The functor is k-linear on morphisms. -/
def IsLin {k : Type} [Field k] {X Y : Type} (F : QC k Y ⥤ QC k X) : Prop :=
  (∀ (M N : QC k Y) (g h : M ⟶ N) (x : X),
    F.map (fun y => g y + h y : M ⟶ N) x = F.map g x + F.map h x) ∧
  (∀ (M N : QC k Y) (c : k) (g : M ⟶ N) (x : X),
    F.map (fun y => c • g y : M ⟶ N) x = c • F.map g x)

theorem main : ∀ (k : Type) [Field k] (X Y : Type),
    (∀ F : QC k Y ⥤ QC k X, IsLin F → Limits.PreservesColimitsOfSize.{0, 0} F →
      Nonempty (F.obj (MonoidalCategoryStruct.tensorUnit (QC k Y)) ≅
        MonoidalCategoryStruct.tensorUnit (QC k X)) →
      ∃! f : X → Y, Nonempty (F ≅ pull k f)) ∧
    (∀ (f : X → Y) (a : pull k f ≅ pull k f),
      a.hom.app (MonoidalCategoryStruct.tensorUnit (QC k Y)) = 𝟙 _ → a = Iso.refl _) ∧
    (∀ f : X → Y, IsLin (pull k f) ∧ Limits.PreservesColimitsOfSize.{0, 0} (pull k f) ∧
      Nonempty ((pull k f).obj (MonoidalCategoryStruct.tensorUnit (QC k Y)) ≅
        MonoidalCategoryStruct.tensorUnit (QC k X))) := by
  sorry

end OMA.S_mo_313699
