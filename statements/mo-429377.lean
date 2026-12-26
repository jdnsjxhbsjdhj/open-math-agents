import Mathlib

/-!
# Which localizations of presheaf categories are compactly assembled?

Source: https://mathoverflow.net/questions/429377

A category C is compactly assembled if it is a retract of the category of ind-objects of a small category, by functors that preserve small filtered
colimits. The post asks for conditions on a localization L : Psh(D) -> C which make C compactly assembled, with interest in the case where C is not
compactly generated, and for the same question about presheaves of spectra. The theorem is the version for ordinary categories.

1. Criterion. If E is a cocomplete compactly assembled category and L : E -> C is a localization with fully faithful right adjoint, then C is
compactly assembled if and only if L has a section up to isomorphism that preserves filtered colimits.

2. Every locally finitely presentable category is compactly assembled, so the criterion applies to Psh(D) and also to
presheaves with values in other locally finitely presentable categories.

3. Two sufficient conditions: L has a left adjoint (that is, L preserves limits, in the presentable case), or its right adjoint preserves filtered colimits.

4. The criterion reaches categories that are not compactly generated: the unit interval, as a poset, is a localization of a presheaf category and is
compactly assembled, but its only finitely presentable object is 0 and it is not finitely accessible.
-/

open CategoryTheory Limits

namespace OMA.S_mo_429377

universe u w w'

/-- A retract of Ind(C₀), for a small category C₀, by functors preserving small filtered colimits. -/
def CompactlyAssembled (C : Type w) [Category.{u} C] : Prop :=
  ∃ (C₀ : Type u) (_ : SmallCategory C₀) (j : C ⥤ Ind C₀) (p : Ind C₀ ⥤ C),
    PreservesFilteredColimitsOfSize.{u, u} j ∧ PreservesFilteredColimitsOfSize.{u, u} p ∧ Nonempty (j ⋙ p ≅ 𝟭 C)

/-- The unit interval as a poset category. -/
abbrev I : Type := Set.Icc (0 : ℝ) 1

theorem main :
    (∀ (E : Type w) [Category.{u} E] [HasColimitsOfSize.{u, u} E] (C : Type w') [Category.{u} C] (L : E ⥤ C) (R : C ⥤ E) (_ : L ⊣ R) [R.Full] [R.Faithful],
      CompactlyAssembled.{u} E →
        (CompactlyAssembled.{u} C ↔ ∃ s : C ⥤ E, PreservesFilteredColimitsOfSize.{u, u} s ∧ Nonempty (s ⋙ L ≅ 𝟭 C))) ∧
    (∀ (E : Type w) [Category.{u} E] [IsLocallyFinitelyPresentable.{u} E], CompactlyAssembled.{u} E) ∧
    (∀ (D : Type u) [SmallCategory D] (C : Type w') [Category.{u} C] (L : (Dᵒᵖ ⥤ Type u) ⥤ C) (R : C ⥤ (Dᵒᵖ ⥤ Type u)) (_ : L ⊣ R) [R.Full] [R.Faithful],
      (CompactlyAssembled.{u} C ↔ ∃ s : C ⥤ (Dᵒᵖ ⥤ Type u), PreservesFilteredColimitsOfSize.{u, u} s ∧ Nonempty (s ⋙ L ≅ 𝟭 C)) ∧
      (L.IsRightAdjoint → CompactlyAssembled.{u} C) ∧
      (PreservesFilteredColimitsOfSize.{u, u} R → CompactlyAssembled.{u} C)) ∧
    ((∃ (D : Type) (_ : SmallCategory D) (L : (Dᵒᵖ ⥤ Type) ⥤ I) (R : I ⥤ (Dᵒᵖ ⥤ Type)) (_ : L ⊣ R), R.Full ∧ R.Faithful) ∧
      CompactlyAssembled.{0} I ∧ (∀ x : I, IsFinitelyPresentable.{0} x → x = 0) ∧ ¬ IsFinitelyAccessibleCategory.{0} I) := by
  sorry

end OMA.S_mo_429377
