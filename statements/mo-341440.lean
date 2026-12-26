import Mathlib

/- Categorical step for equivariance. A fully faithful comparison functor uniquely lifts a group action on an image object, including its composition law. This treats ordinary group actions only. Untwisting, regular holonomicity, geometric equivariance and Satake are outside the result. -/
namespace OMA.S_mo_341440

open CategoryTheory

def ActionLaw {C : Type} [Category.{0} C] {G : Type} [Group G]
    {X : C} (ρ : G → (X ⟶ X)) : Prop :=
  ρ 1 = 𝟙 X ∧ ∀ g h, ρ (g * h) = ρ h ≫ ρ g

theorem main : ∀ (C D : Type) [Category.{0} C] [Category.{0} D]
    (F : C ⥤ D) [F.Full] [F.Faithful] (G : Type) [Group G] (X : C)
    (ρ : G → (F.obj X ⟶ F.obj X)), ActionLaw ρ →
    ∃! σ : G → (X ⟶ X), ActionLaw σ ∧ ∀ g, F.map (σ g) = ρ g := by
  sorry

end OMA.S_mo_341440
