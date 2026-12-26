import Mathlib

/-!
# Monoidal natural transformations out of a category with duals are invertible

Source: https://mathoverflow.net/questions/391986
Credit: @Kay0k1

The post asks for the homotopy type of the category of symmetric monoidal endofunctors of the
surface category Cob_2. Its first reduction is the claim: because Cob_2 has duals, every natural
transformation between symmetric monoidal functors is invertible, hence the functor category is a
groupoid. `main` proves this claim for ordinary categories, in the following generality: C and D
are monoidal categories (no braiding is needed), every object of C has a right dual, F and G are
strong monoidal functors from C to D and tau is a monoidal natural transformation from F to G.
Then tau has a two sided inverse, and the inverse is again a monoidal natural transformation.
A symmetric monoidal functor is a monoidal functor with a property, and a symmetric monoidal
natural transformation is just a monoidal one, so the symmetric case of the post is included.
The classification of the endofunctors themselves is not addressed.
-/

namespace OMA.S_mo_391986

open CategoryTheory MonoidalCategory

universe v₁ v₂ u₁ u₂

theorem main : ∀ (C : Type u₁) (D : Type u₂) [Category.{v₁} C] [Category.{v₂} D]
    [MonoidalCategory C] [MonoidalCategory D] [RightRigidCategory C]
    (F G : C ⥤ D) [F.Monoidal] [G.Monoidal] (τ : F ⟶ G) [NatTrans.IsMonoidal τ],
    ∃ σ : G ⟶ F, τ ≫ σ = 𝟙 F ∧ σ ≫ τ = 𝟙 G ∧ NatTrans.IsMonoidal σ := by
  sorry

end OMA.S_mo_391986
