import Mathlib

namespace OMA.S_mo_408448

/- Formal Yoneda step of six-functor duality. Given natural Hom equivalences from tests into the dual of compact pushforward to tests into ordinary pushforward of the relative dual, construct the representing isomorphism and compute its action. The étale adjunctions and projection formula supplying these equivalences are inputs. -/

open CategoryTheory

theorem main :
    ∀ (C : Type) [CategoryTheory.Category.{0} C] (A B : C)
      (e : ∀ X : C, (X ⟶ A) ≃ (X ⟶ B)),
      (∀ (X Y : C) (f : X ⟶ Y) (g : Y ⟶ A), e X (f ≫ g) = f ≫ e Y g) →
      ∃ i : A ≅ B, ∀ (X : C) (f : X ⟶ A), e X f = f ≫ i.hom := by
  sorry

end OMA.S_mo_408448
