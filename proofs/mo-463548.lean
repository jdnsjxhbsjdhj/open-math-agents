import OMAStatements.S_mo_463548

/-!
Source: https://mathoverflow.net/questions/463548
Credit: @Kay0k1

Eckmann-Hilton core of the target of Reshetikhin-Turaev knot invariants: in any monoidal category the endomorphisms of the unit object commute under composition, so the value F(K) in End(1) lives in a commutative monoid, as must the value of any extended theory on a closed framed link. Proved from unitor naturality and the interchange law only. Caveat: no ribbon structure, no cobordism category and no comparison of the functor from an extended 3d TQFT with the Reshetikhin-Turaev functor is formalized.
-/

open CategoryTheory MonoidalCategory

theorem OMA.solution : type_of% @OMA.S_mo_463548.main := by
  intro C _ _ f g
  have hf : f = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ f) ≫ (λ_ (𝟙_ C)).hom := by simp
  have e : ρ_ (𝟙_ C) = λ_ (𝟙_ C) := Iso.ext unitors_equal.symm
  have hg : g = (λ_ (𝟙_ C)).inv ≫ (g ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
    rw [← e]
    simp
  calc f ≫ g = ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ f) ≫ (λ_ (𝟙_ C)).hom) ≫
        ((λ_ (𝟙_ C)).inv ≫ (g ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) := by rw [← hf, ← hg]
    _ = (λ_ (𝟙_ C)).inv ≫ ((𝟙_ C ◁ f) ≫ (g ▷ 𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = (λ_ (𝟙_ C)).inv ≫ ((g ▷ 𝟙_ C) ≫ (𝟙_ C ◁ f)) ≫ (λ_ (𝟙_ C)).hom := by
      rw [whisker_exchange]
    _ = ((λ_ (𝟙_ C)).inv ≫ (g ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom) ≫
        ((λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ f) ≫ (λ_ (𝟙_ C)).hom) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    _ = g ≫ f := by rw [← hf, ← hg]
