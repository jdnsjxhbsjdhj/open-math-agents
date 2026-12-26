import OMAStatements.S_mo_402611
import Mathlib

namespace OMA.P_mo_402611

open OMA.S_mo_402611 CategoryTheory

private lemma part_cancel_base (R A B₀ C : Type u) [CommRing R] [CommRing A] [Algebra R A]
    [CommRing B₀] [Algebra R B₀] [CommRing C] [Algebra R C] [Algebra A C]
    [IsScalarTower R A C] :
    Nonempty (TensorProduct A C (TensorProduct R A B₀) ≃ₐ[C] TensorProduct R C B₀) :=
  ⟨Algebra.TensorProduct.cancelBaseChange R A C C B₀⟩

private lemma part_open_imm (𝒞 : Type w₁) [Category.{v} 𝒞] (𝒟 : Type w₂) [Category.{v} 𝒟]
    (ℰ : Type w₃) [Category.{v} ℰ] :
    Nonempty (𝟭 𝒞 ⊣ 𝟭 𝒞) ∧
    (∀ (j₁L : 𝒟 ⥤ ℰ) (j₁R : ℰ ⥤ 𝒟) (j₂L : 𝒞 ⥤ 𝒟) (j₂R : 𝒟 ⥤ 𝒞),
      (j₁L ⊣ j₁R) → (j₂L ⊣ j₂R) →
        Nonempty ((j₂L ⋙ j₁L) ⊣ (j₁R ⋙ j₂R)) ∧
        (∀ (adj₁ : j₁L ⊣ j₁R) (adj₂ : j₂L ⊣ j₂R),
          IsIso adj₁.unit → IsIso adj₂.unit → IsIso (adj₂.comp adj₁).unit) ∧
        Limits.PreservesColimitsOfSize.{v, v} j₁L ∧
        Limits.PreservesLimitsOfSize.{v, v} j₁R) := by
  refine ⟨⟨CategoryTheory.Adjunction.id⟩, fun j₁L j₁R j₂L j₂R adj₁ adj₂ => ?_⟩
  refine ⟨⟨adj₂.comp adj₁⟩, ?_, adj₁.leftAdjoint_preservesColimits,
    adj₁.rightAdjoint_preservesLimits⟩
  intro a₁ a₂ hu₁ hu₂
  have : IsIso a₁.unit := hu₁
  have : IsIso a₂.unit := hu₂
  have : ∀ X : 𝒞, IsIso ((a₂.comp a₁).unit.app X) := fun X => by
    have heq : (a₂.comp a₁).unit.app X = a₂.unit.app X ≫ j₂R.map (a₁.unit.app (j₂L.obj X)) := by
      simp [Adjunction.unit, Adjunction.comp]
    rw [heq]
    infer_instance
  exact NatIso.isIso_of_isIso_app (a₂.comp a₁).unit

end OMA.P_mo_402611

theorem OMA.solution : type_of% @OMA.S_mo_402611.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro 𝒞 _ A₀ B₀ A B C D i₀ f g i₁ h k i₂ h1 h2
    exact h1.paste_horiz h2
  · intro R _ A _ _ B₀ _ _ C _ _ _ _
    exact OMA.P_mo_402611.part_cancel_base R A B₀ C
  · intro 𝒞 _ 𝒟 _ ℰ _
    exact OMA.P_mo_402611.part_open_imm 𝒞 𝒟 ℰ
  · intro U X ι
    refine ⟨?_, ?_, ?_⟩
    · intro Q P
      constructor
      · intro h u hu
        exact h (ι u) ⟨u, rfl, hu⟩
      · rintro h x ⟨u, rfl, hu⟩
        exact h u hu
    · intro P Q
      constructor
      · rintro h x hx u rfl
        exact h u hx
      · intro h u hu
        exact h (ι u) hu u rfl
    · intro hinj Q u
      constructor
      · rintro ⟨u', heq, hu'⟩
        rwa [← hinj heq]
      · intro hu
        exact ⟨u, rfl, hu⟩
