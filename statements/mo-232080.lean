import Mathlib

/-!
# The coherence cells of a lax monoidal functor are a unit and a multiplication, and are not determined by their source and target

Source: https://mathoverflow.net/questions/232080

The post asks what to call the coherence cells of a lax monoidal functor (and of lax morphisms in general), and
discusses whether a name is needed: if all diagrams of coherence cells commute, a cell can be recognised from
its source and target. Which names are in use is a question about the literature and cannot be proved. This file
proves the mathematical points of that discussion. The cells are `ε F : 𝟙 ⟶ F(𝟙)` and
`μ F X Y : F(X) ⊗ F(Y) ⟶ F(X ⊗ Y)`.

`main`: 1. For every lax monoidal functor, F(𝟙) is a monoid object whose unit is ε and whose multiplication is
μ followed by the image of the unitor. 2. For a strong monoidal functor the two canonical maps
F(𝟙) ⟶ F(𝟙) ⊗ F(𝟙) built from ε agree. 3. For a lax monoidal functor they can differ, so a composite of coherence
cells is not determined by its source and target. 4. Between symmetric monoidal categories the two canonical
maps F(X) ⊗ F(Y) ⟶ F(Y ⊗ X) can differ.

In 1 and 2 the source category is small and the target has the size of the category of types.
-/

namespace OMA.S_mo_232080

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

theorem main :
    -- 1. the cells at the unit object are the unit and the multiplication of a monoid object
    (∀ (C : Type) [Category.{0} C] [MonoidalCategory C] (D : Type 1) [Category.{0} D]
        [MonoidalCategory D] (F : C ⥤ D) [F.LaxMonoidal],
      ∃ m : MonObj (F.obj (𝟙_ C)), @MonObj.one _ _ _ _ m = ε F ∧
        @MonObj.mul _ _ _ _ m = μ F (𝟙_ C) (𝟙_ C) ≫ F.map (λ_ (𝟙_ C)).hom) ∧
    -- 2. strong monoidal functors: the two maps from F(𝟙) to F(𝟙) ⊗ F(𝟙) agree
    (∀ (C : Type) [Category.{0} C] [MonoidalCategory C] (D : Type 1) [Category.{0} D]
        [MonoidalCategory D] (F : C ⥤ D) [F.Monoidal],
      (λ_ (F.obj (𝟙_ C))).inv ≫ ε F ▷ F.obj (𝟙_ C) =
        (ρ_ (F.obj (𝟙_ C))).inv ≫ F.obj (𝟙_ C) ◁ ε F) ∧
    -- 3. lax monoidal functors: they can differ
    (∃ (F : Discrete PUnit.{1} ⥤ Type) (_ : F.LaxMonoidal),
      (λ_ (F.obj (𝟙_ (Discrete PUnit.{1})))).inv ≫ ε F ▷ F.obj (𝟙_ (Discrete PUnit.{1})) ≠
        (ρ_ (F.obj (𝟙_ (Discrete PUnit.{1})))).inv ≫ F.obj (𝟙_ (Discrete PUnit.{1})) ◁ ε F) ∧
    -- 4. with a symmetry: the two maps from F(X) ⊗ F(Y) to F(Y ⊗ X) can differ
    (∃ (F : Discrete PUnit.{1} ⥤ Type) (_ : F.LaxMonoidal) (X Y : Discrete PUnit.{1}),
      (β_ (F.obj X) (F.obj Y)).hom ≫ μ F Y X ≠ μ F X Y ≫ F.map (β_ X Y).hom) := by
  sorry

end OMA.S_mo_232080
