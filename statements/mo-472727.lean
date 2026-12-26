import Mathlib

namespace OMA.S_mo_472727

/- Formal naturality criterion for finite split Tate decompositions in a
preadditive category. Orthogonality of unlike summands forces every arrow
to be diagonal and its diagonal entries are detected by the inclusion maps.
For proper pushforward one still needs motivic splittings, orthogonality
and the covariant identification of the entries with Chow pushforwards. -/

open CategoryTheory

theorem main : ∀ (C : Type) [Category.{0} C] [Preadditive C] (I : Type) [Fintype I]
    (X Y : C) (A B : I → C)
    (ι : ∀ i, A i ⟶ X) (π : ∀ i, X ⟶ A i)
    (κ : ∀ i, B i ⟶ Y) (q : ∀ i, Y ⟶ B i)
    (f : X ⟶ Y) (d : ∀ i, A i ⟶ B i),
    (∑ i, π i ≫ ι i) = 𝟙 X →
    (∑ i, q i ≫ κ i) = 𝟙 Y →
    (∀ i j, i ≠ j → ∀ g : A i ⟶ B j, g = 0) →
    (∀ i, ι i ≫ f ≫ q i = d i) →
    (∀ i, ι i ≫ f = d i ≫ κ i) ∧ f = ∑ i, π i ≫ d i ≫ κ i := by
  sorry

end OMA.S_mo_472727
