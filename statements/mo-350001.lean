import Mathlib

/-!
Source: https://mathoverflow.net/questions/350001
Credit: @Kay0k1

Core mechanism behind braid/knot invariants from a braided monoidal category: the Yang-Baxter (hexagon-derived) relation for the braiding, and naturality of the double braiding b_{Y,X} o b_{X,Y} (the monodromy), which is the natural automorphism of the tensor product that the question compares with the identity. Scope: strict 1-categorical braided case only; the dg / E_2 version with quasi-isomorphisms as braidings is not formalized.
-/

namespace OMA.S_mo_350001

open CategoryTheory MonoidalCategory

theorem main :
  ∀ (C : Type) [Category.{0, 0} C] [MonoidalCategory C] [BraidedCategory C] (X Y Z : C),
    ((α_ X Y Z).inv ≫ (β_ X Y).hom ▷ Z ≫ (α_ Y X Z).hom ≫
        Y ◁ (β_ X Z).hom ≫ (α_ Y Z X).inv ≫ (β_ Y Z).hom ▷ X ≫ (α_ Z Y X).hom =
      X ◁ (β_ Y Z).hom ≫ (α_ X Z Y).inv ≫ (β_ X Z).hom ▷ Y ≫
        (α_ Z X Y).hom ≫ Z ◁ (β_ X Y).hom) ∧
    (∀ (X' Y' : C) (f : X ⟶ X') (g : Y ⟶ Y'),
      (f ⊗ₘ g) ≫ ((β_ X' Y').hom ≫ (β_ Y' X').hom) =
        ((β_ X Y).hom ≫ (β_ Y X).hom) ≫ (f ⊗ₘ g)) := by
  sorry

end OMA.S_mo_350001
