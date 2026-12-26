import OMAStatements.S_mo_257103
import Mathlib

open OMA.S_mo_257103
open CategoryTheory CategoryTheory.Limits

namespace OMA257103

lemma part1 (V : VerdierCat.{v, u}) :
    letI := V.instCat
    letI := V.instPreadd
    (∀ {X Y Z : V.C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X},
      V.Dist f g h → f ≫ g = 0 ∧ g ≫ h = 0) ∧
    (∀ {W X Y Z : V.C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X},
      V.Dist f g h → ∀ u : W ⟶ Y, u ≫ g = 0 ↔ ∃ v : W ⟶ X, v ≫ f = u) ∧
    (∀ {W X Y Z : V.C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X},
      V.Dist f g h → ∀ u : Y ⟶ W, f ≫ u = 0 ↔ ∃ v : Z ⟶ W, g ≫ v = u) ∧
    (∀ {X Y Z X' Y' Z' : V.C}
      {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X}
      {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ V.shift.functor.obj X'},
      V.Dist f g h → V.Dist f' g' h' →
      ∀ (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z'),
      IsIso α → IsIso β →
      f ≫ β = α ≫ f' → g ≫ γ = β ≫ g' → h ≫ V.shift.functor.map α = γ ≫ h' →
      IsIso γ) ∧
    (∀ {X Y Z₁ Z₂ : V.C} {f : X ⟶ Y}
      {g₁ : Y ⟶ Z₁} {h₁ : Z₁ ⟶ V.shift.functor.obj X}
      {g₂ : Y ⟶ Z₂} {h₂ : Z₂ ⟶ V.shift.functor.obj X},
      V.Dist f g₁ h₁ → V.Dist f g₂ h₂ → Nonempty (Z₁ ≅ Z₂)) := by
  let := V.instCat
  let := V.instPreadd
  let := V.instZero
  let := V.shiftAdd
  have hfg0 : ∀ {X Y Z : V.C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X},
      V.Dist f g h → f ≫ g = 0 := fun {X Y Z f g h} hd => by
    obtain ⟨γ, hγ1, _⟩ := V.tr3 (V.tr1_id X) hd (𝟙 X) f (by simp)
    change (0 : _ ⟶ _) ≫ γ = f ≫ g at hγ1
    rw [← hγ1, Limits.zero_comp]
  have hzero : ∀ {X Y Z : V.C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X},
      V.Dist f g h → f ≫ g = 0 ∧ g ≫ h = 0 := fun hd =>
    ⟨hfg0 hd, hfg0 (V.tr2_fwd hd)⟩
  have hshift_inj : ∀ {A B : V.C} {p q : A ⟶ B},
      V.shift.functor.map p = V.shift.functor.map q → p = q := fun {A B p q} hpq => by
    have hnat_p := V.shift.unitIso.hom.naturality p
    have hnat_q := V.shift.unitIso.hom.naturality q
    dsimp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map] at hnat_p hnat_q
    have : p ≫ V.shift.unitIso.hom.app B = q ≫ V.shift.unitIso.hom.app B := by
      rw [hnat_p, hnat_q, hpq]
    exact (cancel_mono (V.shift.unitIso.hom.app B)).mp this
  have hshift_surj : ∀ {A B : V.C} (w' : V.shift.functor.obj A ⟶ V.shift.functor.obj B),
      ∃ w : A ⟶ B, V.shift.functor.map w = w' := fun {A B} w' => by
    refine ⟨V.shift.unitIso.hom.app A ≫ V.shift.inverse.map w' ≫ V.shift.unitIso.inv.app B, ?_⟩
    have hnat := V.shift.counitIso.hom.naturality w'
    dsimp only [Functor.comp_obj, Functor.comp_map, Functor.id_obj, Functor.id_map] at hnat
    have h1 : V.shift.functor.map (V.shift.unitIso.hom.app A) =
        V.shift.counitIso.inv.app (V.shift.functor.obj A) := by
      apply (cancel_mono (V.shift.counitIso.hom.app (V.shift.functor.obj A))).mp
      rw [V.shift.functor_unitIso_comp A, ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app]
      rfl
    have h2 : V.shift.functor.map (V.shift.unitIso.inv.app B) =
        V.shift.counitIso.hom.app (V.shift.functor.obj B) := by
      apply (cancel_epi (V.shift.functor.map (V.shift.unitIso.hom.app B))).mp
      rw [← Functor.map_comp, ← NatTrans.comp_app, Iso.hom_inv_id, NatTrans.id_app,
        V.shift.functor.map_id, V.shift.functor_unitIso_comp B]
      rfl
    rw [Functor.map_comp, Functor.map_comp, h1, h2, hnat, ← Category.assoc,
      ← NatTrans.comp_app, Iso.inv_hom_id, NatTrans.id_app]
    exact Category.id_comp w'
  have hcov' : ∀ {W X Y Z : V.C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X},
      V.Dist f g h → ∀ u : W ⟶ Y, u ≫ g = 0 ↔ ∃ v : W ⟶ X, v ≫ f = u := by
    intro W X Y Z f g h hd u
    constructor
    · intro hu
      have hrot1 : V.Dist g h (-V.shift.functor.map f) := V.tr2_fwd hd
      obtain ⟨v', _, hv'2⟩ := V.tr3 (V.tr2_fwd (V.tr1_id W)) hrot1 u 0 (by simp [hu])
      have hv_eq : V.shift.functor.map u = v' ≫ V.shift.functor.map f := by
        rw [V.shift.functor.map_id, Preadditive.neg_comp, Preadditive.comp_neg,
          Category.id_comp] at hv'2
        exact neg_injective hv'2
      obtain ⟨v, hv1⟩ := hshift_surj v'
      refine ⟨v, hshift_inj ?_⟩
      rw [Functor.map_comp, hv1, ← hv_eq]
    · rintro ⟨v, rfl⟩
      rw [Category.assoc, hfg0 hd, Limits.comp_zero]
  have hcontrav : ∀ {W X Y Z : V.C} {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X},
      V.Dist f g h → ∀ u : Y ⟶ W, f ≫ u = 0 ↔ ∃ v : Z ⟶ W, g ≫ v = u := by
    intro W X Y Z f g h hd u
    constructor
    · intro hu
      have hdst := V.tr2_fwd (V.tr2_fwd (V.tr1_id W))
      have hsrc := V.tr2_fwd (V.tr2_fwd (V.tr2_fwd hd))
      obtain ⟨v', hv'1, _⟩ := V.tr3 hsrc hdst 0 (V.shift.functor.map u) (by
        simp [Preadditive.neg_comp, ← Functor.map_comp, hu])
      have hv_eq : V.shift.functor.map g ≫ v' = V.shift.functor.map u := by
        rw [V.shift.functor.map_id, Preadditive.neg_comp, Preadditive.comp_neg,
          Category.comp_id] at hv'1
        exact neg_injective hv'1
      obtain ⟨v, hv1⟩ := hshift_surj v'
      refine ⟨v, hshift_inj ?_⟩
      rw [Functor.map_comp, hv1, hv_eq]
    · rintro ⟨v, rfl⟩
      rw [← Category.assoc, hfg0 hd, Limits.zero_comp]
  have hfive : ∀ {X Y Z X' Y' Z' : V.C}
      {f : X ⟶ Y} {g : Y ⟶ Z} {h : Z ⟶ V.shift.functor.obj X}
      {f' : X' ⟶ Y'} {g' : Y' ⟶ Z'} {h' : Z' ⟶ V.shift.functor.obj X'},
      V.Dist f g h → V.Dist f' g' h' →
      ∀ (α : X ⟶ X') (β : Y ⟶ Y') (γ : Z ⟶ Z'),
      IsIso α → IsIso β →
      f ≫ β = α ≫ f' → g ≫ γ = β ≫ g' → h ≫ V.shift.functor.map α = γ ≫ h' →
      IsIso γ := by
    intro X Y Z X' Y' Z' f g h f' g' h' hd hd' α β γ hα hβ hsq1 hsq2 hsq3
    have hff_surj : ∀ (W : V.C) (u' : W ⟶ Z'), ∃ u : W ⟶ Z, u ≫ γ = u' := by
      intro W u'
      have h1 : (u' ≫ h') ≫ (-V.shift.functor.map f') = 0 := by
        rw [Category.assoc, (hzero (V.tr2_fwd hd')).2, Limits.comp_zero]
      have h2 : (u' ≫ h' ≫ V.shift.functor.map (inv α)) ≫ (-V.shift.functor.map f) = 0 := by
        rw [Category.assoc, Category.assoc, Preadditive.comp_neg, Preadditive.comp_neg]
        have hsqT : V.shift.functor.map (inv α) ≫ V.shift.functor.map f =
            V.shift.functor.map f' ≫ V.shift.functor.map (inv β) := by
          rw [← Functor.map_comp, ← Functor.map_comp]
          congr 1
          rw [IsIso.inv_comp_eq, ← Category.assoc, ← hsq1, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
        rw [hsqT]
        have hhf' : h' ≫ V.shift.functor.map f' = 0 := by
          have := (hzero (V.tr2_fwd hd')).2
          rwa [Preadditive.comp_neg, neg_eq_zero] at this
        rw [← Category.assoc h', hhf', Limits.zero_comp, neg_zero, Limits.comp_zero]
      obtain ⟨u₀, hu₀⟩ := (hcov' (V.tr2_fwd (V.tr2_fwd hd)) (u' ≫ h' ≫ V.shift.functor.map (inv α))).mp h2
      have hdiff : (u' - u₀ ≫ γ) ≫ h' = 0 := by
        rw [Preadditive.sub_comp, Category.assoc, ← hsq3, ← Category.assoc, hu₀,
          Category.assoc, Category.assoc, ← Functor.map_comp, IsIso.inv_hom_id,
          V.shift.functor.map_id X', Category.comp_id, sub_self]
      obtain ⟨w', hw'⟩ := (hcov' (V.tr2_fwd hd') (u' - u₀ ≫ γ)).mp hdiff
      refine ⟨u₀ + (w' ≫ inv β) ≫ g, ?_⟩
      rw [Preadditive.add_comp, Category.assoc, hsq2, Category.assoc,
        IsIso.inv_hom_id_assoc, hw', add_sub_cancel]
    have hff_inj : ∀ (W : V.C) (u : W ⟶ Z), u ≫ γ = 0 → u = 0 := by
      intro W u hu
      have h1 : (u ≫ h) ≫ V.shift.functor.map α = 0 := by
        rw [Category.assoc, hsq3, ← Category.assoc, hu, Limits.zero_comp]
      have h2 : u ≫ h = 0 := by
        have := congrArg (· ≫ V.shift.functor.map (inv α)) h1
        simpa [Category.assoc, ← Functor.map_comp] using this
      obtain ⟨w, hw⟩ := (hcov' (V.tr2_fwd hd) u).mp h2
      have h3 : (w ≫ β) ≫ g' = 0 := by
        rw [Category.assoc, ← hsq2, ← Category.assoc, hw, hu]
      obtain ⟨x', hx'⟩ := (hcov' hd' (w ≫ β)).mp h3
      have h4 : (x' ≫ inv α) ≫ f = w := by
        have : (x' ≫ inv α) ≫ f ≫ β = w ≫ β := by
          rw [hsq1, Category.assoc, IsIso.inv_hom_id_assoc, hx']
        exact (cancel_mono β).mp (by simpa [Category.assoc] using this)
      rw [← hw, ← h4, Category.assoc, hfg0 hd, Limits.comp_zero]
    obtain ⟨γinv, hγinv⟩ := hff_surj Z' (𝟙 Z')
    have hleft : γ ≫ γinv = 𝟙 Z := by
      have h := hff_inj Z (γ ≫ γinv - 𝟙 Z) (by
        rw [Preadditive.sub_comp, Category.assoc, hγinv, Category.comp_id, Category.id_comp, sub_self])
      exact sub_eq_zero.mp h
    exact ⟨⟨γinv, hleft, hγinv⟩⟩
  refine ⟨hzero, hcov', hcontrav, hfive, fun {X Y Z₁ Z₂ f g₁ h₁ g₂ h₂} hd1 hd2 => ?_⟩
  obtain ⟨γ, hγ1, hγ2⟩ := V.tr3 hd1 hd2 (𝟙 X) (𝟙 Y) (by simp)
  have hγ_iso : IsIso γ := hfive hd1 hd2 (𝟙 X) (𝟙 Y) γ inferInstance inferInstance
    (by simp) hγ1 hγ2
  exact ⟨asIso γ⟩

lemma part2 (A : Type u) [AddCommGroup A] (hnt : Nontrivial A) :
    ∃ (γ₁ γ₂ : A →+ A), γ₁ ≠ γ₂ ∧
      (0 : A →+ A).comp γ₁ = 0 ∧ (0 : A →+ A).comp γ₂ = 0 ∧
      γ₁.comp (0 : A →+ A) = 0 ∧ γ₂.comp (0 : A →+ A) = 0 := by
  obtain ⟨a, ha⟩ := exists_ne (0 : A)
  refine ⟨0, AddMonoidHom.id A, fun h => ha (congrArg (fun f : A →+ A => f a) h).symm,
    by ext x; rfl, by ext x; rfl, by ext x; simp, by ext x; simp⟩

end OMA257103

theorem OMA.solution : type_of% @OMA.S_mo_257103.main :=
  ⟨OMA257103.part1, OMA257103.part2⟩
