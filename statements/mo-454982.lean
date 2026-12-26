import Mathlib

open CategoryTheory
namespace OMA.S_mo_454982

variable {C : Type} [SmallCategory C]

/-- The functor free on a family of models: formal integer combinations of maps out of the models. -/
noncomputable def Free {I : Type} (M : I → C) : C ⥤ AddCommGrpCat.{0} where
  obj X := AddCommGrpCat.of ((Σ i : I, (M i ⟶ X)) →₀ ℤ)
  map f := AddCommGrpCat.ofHom (Finsupp.mapDomain.addMonoidHom fun s => ⟨s.1, s.2 ≫ f⟩)
  map_id X := by
    ext : 1
    refine Finsupp.addHom_ext fun s n => ?_
    simp
  map_comp f g := by
    ext : 1
    refine Finsupp.addHom_ext fun s n => ?_
    simp [Category.assoc]

theorem main : ∀ (C : Type) [SmallCategory C] (I : ℕ → Type) (M : ∀ n, I n → C)
    (dF : ∀ n, Free (M (n + 1)) ⟶ Free (M n)) (_ : ∀ n, dF (n + 1) ≫ dF n = 0)
    (G : ℕ → C ⥤ AddCommGrpCat.{0}) (dG : ∀ n, G (n + 1) ⟶ G n) (_ : ∀ n, dG (n + 1) ≫ dG n = 0)
    (_ : ∀ n k (i : I k) (z : (G (n + 1)).obj (M k i)), (dG n).app (M k i) z = 0 →
      ∃ w : (G (n + 2)).obj (M k i), (dG (n + 1)).app (M k i) w = z),
    (∀ φ0 : Free (M 0) ⟶ G 0,
      (∀ i : I 1, ∃ w : (G 1).obj (M 1 i), (dG 0).app (M 1 i) w =
        φ0.app (M 1 i) ((dF 0).app (M 1 i) (Finsupp.single ⟨i, 𝟙 (M 1 i)⟩ (1 : ℤ)))) →
      ∃ φ : ∀ n, Free (M n) ⟶ G n, φ 0 = φ0 ∧ ∀ n, φ (n + 1) ≫ dG n = dF n ≫ φ n) ∧
    (∀ φ ψ : ∀ n, Free (M n) ⟶ G n,
      (∀ n, φ (n + 1) ≫ dG n = dF n ≫ φ n) → (∀ n, ψ (n + 1) ≫ dG n = dF n ≫ ψ n) →
      (∀ i : I 0, ∃ w : (G 1).obj (M 0 i), (dG 0).app (M 0 i) w =
        (φ 0).app (M 0 i) (Finsupp.single ⟨i, 𝟙 (M 0 i)⟩ (1 : ℤ)) -
          (ψ 0).app (M 0 i) (Finsupp.single ⟨i, 𝟙 (M 0 i)⟩ (1 : ℤ))) →
      ∃ h : ∀ n, Free (M n) ⟶ G (n + 1), φ 0 - ψ 0 = h 0 ≫ dG 0 ∧
        ∀ n, φ (n + 1) - ψ (n + 1) = h (n + 1) ≫ dG (n + 1) + dF n ≫ h n) := by
  sorry

end OMA.S_mo_454982
