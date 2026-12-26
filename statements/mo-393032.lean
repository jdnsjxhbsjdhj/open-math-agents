import Mathlib

/- Why the category of affine schemes (the opposite of commutative rings) cannot be sketched by a small sketch. First, commutative rings have no small cogenerating family: for every small family of rings Q_i there are two different homomorphisms f, g from R to K which every homomorphism from K to any Q_i fails to separate. Second, the opposite of the category of commutative rings is not accessible for any regular cardinal. Categories of models of small mixed sketches are accessible (Lair), a classical theorem which is cited and not formalized here, so a sketch of affine schemes has to be large. The sketch of all schemes described by Guitart is not constructed. -/
namespace OMA.S_mo_393032

open CategoryTheory

universe u

theorem main :
    (∀ (ι : Type u) (Q : ι → CommRingCat.{u}), ∃ (R K : CommRingCat.{u}) (f g : R ⟶ K),
      f ≠ g ∧ ∀ (i : ι) (h : K ⟶ Q i), f ≫ h = g ≫ h) ∧
    (∀ (κ : Cardinal.{u}) [Fact κ.IsRegular], ¬ IsCardinalAccessibleCategory CommRingCat.{u}ᵒᵖ κ) := by
  sorry

end OMA.S_mo_393032
