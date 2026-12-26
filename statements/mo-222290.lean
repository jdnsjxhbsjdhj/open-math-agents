import Mathlib.Algebra.Category.Grp.Abelian
import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.Algebra.Category.Ring.Basic
import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.Morphisms.Flat
import Mathlib.AlgebraicGeometry.Morphisms.Proper
import Mathlib.AlgebraicGeometry.Morphisms.Separated
import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
import Mathlib.CategoryTheory.Limits.ExactFunctor
import Mathlib.CategoryTheory.Sites.Whiskering
import Mathlib.Topology.Sheaves.Abelian
import Mathlib.Topology.Sheaves.Functors

/-!
# Proper base change for non-quasicoherent sheaves

Source: https://mathoverflow.net/questions/222290

For a proper flat morphism `f : X ⟶ Y` of reasonable (Noetherian separated) schemes and a closed
immersion `i : Y' ⟶ Y` with pullback square `X' = X ×_Y Y'`, `f' : X' ⟶ Y'`, `i' : X' ⟶ X`, does
there hold a derived-category isomorphism `i⁻¹ R f_* 𝒪_X ≅ R f'_* i'⁻¹ 𝒪_X` for the structure
sheaf `𝒪_X` viewed as a sheaf of abelian groups and ordinary abelian-sheaf inverse image `i⁻¹`?
-/

namespace OMA.S_mo_222290

open AlgebraicGeometry CategoryTheory

/-- Category of sheaves of abelian groups on the underlying Zariski space of a scheme. -/
noncomputable abbrev AbSheaf (S : Scheme.{0}) : Type 1 :=
  TopCat.Sheaf Ab.{0} S.toPresheafedSpace.carrier

/-- The structure sheaf `𝒪_S` viewed as a sheaf of abelian groups on `S`. -/
noncomputable def abStructSheaf (S : Scheme.{0}) : AbSheaf S :=
  (sheafCompose (Opens.grothendieckTopology S.toPresheafedSpace.carrier)
    (forget₂ CommRingCat.{0} RingCat.{0} ⋙ forget₂ RingCat.{0} Ab.{0})).obj S.sheaf

instance instRepresentablyFlatOpensMap {S T : TopCat.{0}} (g : S ⟶ T) :
    RepresentablyFlat (TopologicalSpace.Opens.map g) where
  cofiltered _ :=
    { cone_objs := fun A B =>
        ⟨StructuredArrow.mk (Y := A.right ⊓ B.right) (homOfLE (le_inf A.hom.le B.hom.le)),
          StructuredArrow.homMk (homOfLE inf_le_left) (Subsingleton.elim _ _),
          StructuredArrow.homMk (homOfLE inf_le_right) (Subsingleton.elim _ _),
          trivial⟩
      cone_maps := fun A _ _ _ =>
        ⟨A, 𝟙 A, StructuredArrow.hom_ext _ _ (Subsingleton.elim _ _)⟩
      nonempty := ⟨StructuredArrow.mk (Y := ⊤) (homOfLE le_top)⟩ }

noncomputable instance instPullbackPreservesFiniteLimits {S T : TopCat.{0}} (g : S ⟶ T) :
    Limits.PreservesFiniteLimits (TopCat.Sheaf.pullback Ab.{0} g) :=
  Functor.sheafPullbackConstruction.preservesFiniteLimits (TopologicalSpace.Opens.map g) Ab.{0}
    (Opens.grothendieckTopology T) (Opens.grothendieckTopology S)

noncomputable instance instPullbackAdditive {S T : TopCat.{0}} (g : S ⟶ T) :
    (TopCat.Sheaf.pullback Ab.{0} g).Additive :=
  Functor.additive_of_preserves_binary_products (TopCat.Sheaf.pullback Ab.{0} g)

noncomputable instance instPushforwardAdditive {S T : TopCat.{0}} (g : S ⟶ T) :
    (TopCat.Sheaf.pushforward Ab.{0} g).Additive :=
  Functor.additive_of_preserves_binary_products (TopCat.Sheaf.pushforward Ab.{0} g)

theorem main :
    ∀ (X Y Y' X' : Scheme.{0})
      [IsNoetherian X] [IsNoetherian Y] [IsNoetherian Y'] [IsNoetherian X']
      [X.IsSeparated] [Y.IsSeparated] [Y'.IsSeparated] [X'.IsSeparated]
      [HasDerivedCategory.{1} (AbSheaf X)] [HasDerivedCategory.{1} (AbSheaf Y)]
      [HasDerivedCategory.{1} (AbSheaf Y')] [HasDerivedCategory.{1} (AbSheaf X')]
      (f : X ⟶ Y) [IsProper f] [Flat f]
      (i : Y' ⟶ Y) [IsClosedImmersion i]
      (f' : X' ⟶ Y') (i' : X' ⟶ X),
      IsPullback i' f' f i →
      Nonempty
        ((TopCat.Sheaf.pullback Ab.{0} i.base).mapDerivedCategory.obj
            (DerivedCategory.Plus.ι.obj
              ((TopCat.Sheaf.pushforward Ab.{0} f.base).rightDerivedFunctorPlus.obj
                ((DerivedCategory.Plus.singleFunctor (AbSheaf X) 0).obj
                  (abStructSheaf X)))) ≅
          DerivedCategory.Plus.ι.obj
            ((TopCat.Sheaf.pushforward Ab.{0} f'.base).rightDerivedFunctorPlus.obj
              ((DerivedCategory.Plus.singleFunctor (AbSheaf X') 0).obj
                ((TopCat.Sheaf.pullback Ab.{0} i'.base).obj (abStructSheaf X))))) := by
  sorry

end OMA.S_mo_222290
