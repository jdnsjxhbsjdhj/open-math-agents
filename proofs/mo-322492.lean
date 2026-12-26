import OMAStatements.S_mo_322492
import Mathlib

open CategoryTheory OMA.S_mo_322492

private lemma natIso_iff_conj {G H : Type u} [Group G] [Group H]
    (F₁ F₂ : SingleObj G ⥤ SingleObj H) :
    Nonempty (F₁ ≅ F₂) ↔ ConjHom (functorToHom F₁) (functorToHom F₂) := by
  constructor
  · rintro ⟨e⟩
    let h : H := e.hom.app (SingleObj.star G)
    let hi : H := e.inv.app (SingleObj.star G)
    have hinv : hi * h = 1 := by
      have := congrArg (fun η : F₁ ⟶ F₁ => η.app (SingleObj.star G)) e.hom_inv_id
      exact this
    have hhi : hi = h⁻¹ := eq_inv_of_mul_eq_one_left hinv
    refine ⟨h, fun g => ?_⟩
    have hnat := e.hom.naturality (X := SingleObj.star G) (Y := SingleObj.star G) g
    change h * F₁.map g = F₂.map g * h at hnat
    change F₂.map g = h * F₁.map g * h⁻¹
    calc F₂.map g = (F₂.map g * h) * h⁻¹ := by simp [mul_assoc]
      _ = h * F₁.map g * h⁻¹ := by rw [← hnat]
  · rintro ⟨h, hh⟩
    let η : F₁ ⟶ F₂ :=
      { app := fun _ => h
        naturality := fun x y g => by
          cases x; cases y
          change h * F₁.map g = F₂.map g * h
          have hg := hh g
          change F₂.map g = h * F₁.map g * h⁻¹ at hg
          rw [hg, mul_assoc, inv_mul_cancel, mul_one] }
    let ζ : F₂ ⟶ F₁ :=
      { app := fun _ => h⁻¹
        naturality := fun x y g => by
          cases x; cases y
          change h⁻¹ * F₂.map g = F₁.map g * h⁻¹
          have hg := hh g
          change F₂.map g = h * F₁.map g * h⁻¹ at hg
          rw [hg, ← mul_assoc, ← mul_assoc, inv_mul_cancel, one_mul] }
    refine ⟨⟨η, ζ, ?_, ?_⟩⟩
    · ext; exact inv_mul_cancel h
    · ext; exact mul_inv_cancel h

private lemma hom_to_functor_comp {G H : Type u} [Group G] [Group H]
    (F : SingleObj G ⥤ SingleObj H) :
    homToFunctor (functorToHom F) = F := by
  refine CategoryTheory.Functor.ext (fun x => by cases x; rfl) (fun x y g => ?_)
  cases x; cases y
  change F.map g = 𝟙 _ ≫ F.map g ≫ 𝟙 _
  simp

theorem OMA.solution : type_of% @OMA.S_mo_322492.main := by
  refine ⟨?_, ?_, natIso_iff_conj, ?_, ?_, ?_, ?_⟩
  · intro G H _ _
    refine ⟨fun _ => rfl, hom_to_functor_comp, ?_⟩
    exact CategoryTheory.Functor.ext (fun x => by cases x; rfl) (fun x y g => by
      cases x; cases y; change g = 𝟙 _ ≫ g ≫ 𝟙 _; simp)
  · intro G H K _ _ _ φ ψ
    exact CategoryTheory.Functor.ext (fun x => by cases x; rfl) (fun x y g => by
      cases x; cases y
      simp only [homToFunctor, Functor.comp_map, eqToHom_refl, Category.id_comp, Category.comp_id]; rfl)
  · rintro G H K _ _ _ F₁ F₂ E₁ E₂ ⟨eF⟩ ⟨eE⟩
    exact ⟨{ hom := { app := fun X => E₁.map (eF.hom.app X) ≫ eE.hom.app (F₂.obj X)
                      naturality := fun X Y f => by
                        dsimp only [Functor.comp_map]
                        calc E₁.map (F₁.map f) ≫ E₁.map (eF.hom.app Y) ≫ eE.hom.app (F₂.obj Y)
                            = E₁.map (F₁.map f ≫ eF.hom.app Y) ≫ eE.hom.app (F₂.obj Y) := by
                                rw [← Category.assoc, ← E₁.map_comp]
                          _ = E₁.map (eF.hom.app X ≫ F₂.map f) ≫ eE.hom.app (F₂.obj Y) := by
                                rw [eF.hom.naturality]
                          _ = E₁.map (eF.hom.app X) ≫ E₁.map (F₂.map f) ≫ eE.hom.app (F₂.obj Y) := by
                                rw [E₁.map_comp, Category.assoc]
                          _ = E₁.map (eF.hom.app X) ≫ eE.hom.app (F₂.obj X) ≫ E₂.map (F₂.map f) := by
                                rw [eE.hom.naturality]
                          _ = (E₁.map (eF.hom.app X) ≫ eE.hom.app (F₂.obj X)) ≫ E₂.map (F₂.map f) := by
                                rw [← Category.assoc] }
             inv := { app := fun X => eE.inv.app (F₂.obj X) ≫ E₁.map (eF.inv.app X)
                      naturality := fun X Y f => by
                        dsimp only [Functor.comp_map]
                        calc E₂.map (F₂.map f) ≫ eE.inv.app (F₂.obj Y) ≫ E₁.map (eF.inv.app Y)
                            = eE.inv.app (F₂.obj X) ≫ E₁.map (F₂.map f) ≫ E₁.map (eF.inv.app Y) := by
                                rw [← Category.assoc, eE.inv.naturality, Category.assoc]
                          _ = eE.inv.app (F₂.obj X) ≫ E₁.map (F₂.map f ≫ eF.inv.app Y) := by
                                rw [← E₁.map_comp]
                          _ = eE.inv.app (F₂.obj X) ≫ E₁.map (eF.inv.app X ≫ F₁.map f) := by
                                rw [eF.inv.naturality]
                          _ = (eE.inv.app (F₂.obj X) ≫ E₁.map (eF.inv.app X)) ≫ E₁.map (F₁.map f) := by
                                rw [E₁.map_comp, Category.assoc] }
             hom_inv_id := by
               ext X; dsimp only [NatTrans.comp_app, NatTrans.id_app]
               rw [Category.assoc, ← Category.assoc (eE.hom.app _), eE.hom_inv_id_app,
                 Category.id_comp, ← E₁.map_comp, eF.hom_inv_id_app, E₁.map_id]; rfl
             inv_hom_id := by
               ext X; dsimp only [NatTrans.comp_app, NatTrans.id_app]
               rw [Category.assoc, ← Category.assoc (E₁.map _), ← E₁.map_comp, eF.inv_hom_id_app,
                 E₁.map_id, Category.id_comp, eE.inv_hom_id_app]; rfl }⟩
  · intro G H _ _
    refine ⟨
      { toFun := Quotient.lift (fun F => Quotient.mk (conjHomSetoid G H) (functorToHom F)) (fun F₁ F₂ h => by
          apply Quotient.sound
          exact (natIso_iff_conj F₁ F₂).mp h)
        invFun := Quotient.lift (fun φ => Quotient.mk (natIsoSetoid G H) (homToFunctor φ)) (fun φ₁ φ₂ h => by
          apply Quotient.sound
          exact (natIso_iff_conj (homToFunctor φ₁) (homToFunctor φ₂)).mpr h)
        left_inv := fun q => by
          induction q using Quotient.inductionOn with | h F =>
          change Quotient.mk _ (homToFunctor (functorToHom F)) = Quotient.mk _ F
          rw [hom_to_functor_comp]
        right_inv := fun q => by
          induction q using Quotient.inductionOn with | h φ =>
          rfl }⟩
  · intro G _ α β
    rw [natIso_iff_conj]
    change ConjHom α.toMonoidHom β.toMonoidHom ↔
      (QuotientGroup.mk α : OutGrp G) = QuotientGroup.mk β
    rw [QuotientGroup.eq]
    constructor
    · rintro ⟨h, hh⟩
      refine ⟨α.symm h, ?_⟩
      ext g
      change α.symm h * g * (α.symm h)⁻¹ = α.symm (β g)
      apply α.injective
      change α (α.symm h * g * (α.symm h)⁻¹) = α (α.symm (β g))
      simp only [map_mul, map_inv, MulEquiv.apply_symm_apply]
      exact (hh g).symm
    · rintro ⟨k, hk⟩
      refine ⟨α k, ?_⟩
      intro g
      have hkg : (MulAut.conj k) g = (α⁻¹ * β) g := congrArg (fun γ : MulAut G => γ g) hk
      change k * g * k⁻¹ = α.symm (β g) at hkg
      have := congrArg α hkg
      simp only [map_mul, map_inv, MulEquiv.apply_symm_apply] at this
      exact this.symm
  · intro G H _ _ F₁ F₂
    rw [natIso_iff_conj]
    constructor
    · rintro ⟨h, hh⟩
      have heq : functorToHom F₁ = functorToHom F₂ := by
        ext g
        have := hh g
        rw [mul_comm h (functorToHom F₁ g), mul_assoc, mul_inv_cancel, mul_one] at this
        exact this.symm
      rw [← hom_to_functor_comp F₁, ← hom_to_functor_comp F₂, heq]
    · intro h; subst h; exact ⟨1, fun g => by simp⟩
