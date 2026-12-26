import OMAStatements.S_mo_258464
import Mathlib

namespace OMA_Helpers
open CategoryTheory MonoidalCategory OMA.S_mo_258464

variable {C : Type 1} [Category.{0} C] [CartesianMonoidalCategory C] [MonoidalClosed C] {G : Type} [Group G]

lemma aut_inv_hom {X : C} (ρ : G →* Aut X) (g : G) : (ρ g⁻¹).hom ≫ (ρ g).hom = 𝟙 X := by
  have h : ρ g * ρ g⁻¹ = 1 := by rw [← map_mul, mul_inv_cancel, map_one]
  exact congrArg Iso.hom h

lemma aut_hom_inv {X : C} (ρ : G →* Aut X) (g : G) : (ρ g).hom ≫ (ρ g⁻¹).hom = 𝟙 X := by
  have h : ρ g⁻¹ * ρ g = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
  exact congrArg Iso.hom h

lemma aut_mul_hom {X : C} (ρ : G →* Aut X) (g h : G) : (ρ (g * h)).hom = (ρ h).hom ≫ (ρ g).hom := by
  rw [map_mul]; rfl

lemma ext_ev {X Y Z : C} {f g : Z ⟶ (ihom X).obj Y}
    (h : X ◁ f ≫ (ihom.ev X).app Y = X ◁ g ≫ (ihom.ev X).app Y) : f = g := by
  apply MonoidalClosed.uncurry_injective
  rw [MonoidalClosed.uncurry_eq, MonoidalClosed.uncurry_eq, h]

lemma ev_iff {X Y : C} (ρX : G →* Aut X) (ρY : G →* Aut Y) (ρM : G →* Aut ((ihom X).obj Y)) :
    EvEquivariant ρX ρY ρM ↔ ∀ g, X ◁ (ρM g).hom ≫ (ihom.ev X).app Y =
      (ρX g⁻¹).hom ▷ _ ≫ (ihom.ev X).app Y ≫ (ρY g).hom := by
  unfold EvEquivariant
  refine forall_congr' fun g => ?_
  rw [MonoidalCategory.tensorHom_def, Category.assoc]
  constructor
  · intro h
    rw [← h, ← comp_whiskerRight_assoc, aut_inv_hom, id_whiskerRight, Category.id_comp]
  · intro h
    rw [h, ← comp_whiskerRight_assoc, aut_hom_inv, id_whiskerRight, Category.id_comp]

def act {X Y : C} (ρX : G →* Aut X) (ρY : G →* Aut Y) (g : G) : (ihom X).obj Y ⟶ (ihom X).obj Y :=
  MonoidalClosed.curry ((ρX g⁻¹).hom ▷ _ ≫ (ihom.ev X).app Y ≫ (ρY g).hom)

lemma act_ev {X Y : C} (ρX : G →* Aut X) (ρY : G →* Aut Y) (g : G) :
    X ◁ act ρX ρY g ≫ (ihom.ev X).app Y = (ρX g⁻¹).hom ▷ _ ≫ (ihom.ev X).app Y ≫ (ρY g).hom := by
  rw [← MonoidalClosed.uncurry_eq, act, MonoidalClosed.uncurry_curry]

lemma act_one {X Y : C} (ρX : G →* Aut X) (ρY : G →* Aut Y) : act ρX ρY 1 = 𝟙 _ := by
  apply ext_ev
  rw [act_ev, inv_one, map_one, map_one]
  change 𝟙 X ▷ _ ≫ _ ≫ 𝟙 Y = _
  simp

lemma act_mul {X Y : C} (ρX : G →* Aut X) (ρY : G →* Aut Y) (g h : G) :
    act ρX ρY (g * h) = act ρX ρY h ≫ act ρX ρY g := by
  apply ext_ev
  rw [act_ev, MonoidalCategory.whiskerLeft_comp, Category.assoc, act_ev, whisker_exchange_assoc,
    reassoc_of% (act_ev ρX ρY h), mul_inv_rev, aut_mul_hom, aut_mul_hom, comp_whiskerRight, Category.assoc]

def actHom {X Y : C} (ρX : G →* Aut X) (ρY : G →* Aut Y) : G →* Aut ((ihom X).obj Y) where
  toFun g := ⟨act ρX ρY g, act ρX ρY g⁻¹, by rw [← act_mul, inv_mul_cancel, act_one],
    by rw [← act_mul, mul_inv_cancel, act_one]⟩
  map_one' := by ext; exact act_one ρX ρY
  map_mul' g h := by ext; exact act_mul ρX ρY g h

lemma comp_ev {X Y X' Y' : C} (u : X' ⟶ X) (v : Y ⟶ Y') :
    X' ◁ ((MonoidalClosed.pre u).app Y ≫ (ihom X').map v) ≫ (ihom.ev X').app Y' =
      u ▷ _ ≫ (ihom.ev X).app Y ≫ v := by
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, ihom.ev_naturality,
    MonoidalClosed.id_tensor_pre_app_comp_ev_assoc]

lemma natural {X Y X' Y' : C} (ρX : G →* Aut X) (ρY : G →* Aut Y) (ρX' : G →* Aut X') (ρY' : G →* Aut Y')
    (ρM : G →* Aut ((ihom X).obj Y)) (ρM' : G →* Aut ((ihom X').obj Y'))
    (h : EvEquivariant ρX ρY ρM) (h' : EvEquivariant ρX' ρY' ρM') (u : X' ⟶ X) (v : Y ⟶ Y')
    (hu : ∀ g, (ρX' g).hom ≫ u = u ≫ (ρX g).hom) (hv : ∀ g, (ρY g).hom ≫ v = v ≫ (ρY' g).hom) (g : G) :
    (ρM g).hom ≫ ((MonoidalClosed.pre u).app Y ≫ (ihom X').map v) =
      ((MonoidalClosed.pre u).app Y ≫ (ihom X').map v) ≫ (ρM' g).hom := by
  rw [ev_iff] at h h'
  apply ext_ev
  rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, comp_ev, whisker_exchange_assoc,
    reassoc_of% (h g), MonoidalCategory.whiskerLeft_comp, Category.assoc, h' g, whisker_exchange_assoc,
    reassoc_of% (comp_ev u v), hv, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, hu]

def rep {M : C} (ρ : G →* Aut M) (K : Type) [Field K] (H : Cᵒᵖ ⥤ ModuleCat.{0} K) :
    Representation K G (H.obj (Opposite.op M)) where
  toFun g := (H.map (ρ g⁻¹).hom.op).hom
  map_one' := by
    rw [inv_one, map_one]
    change (H.map (𝟙 _)).hom = _
    rw [H.map_id]; rfl
  map_mul' g h := by
    rw [mul_inv_rev, aut_mul_hom, op_comp, H.map_comp]; rfl

lemma trace_frob (K : Type) [Field K] (X Y : Type) [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]
    (σ : Equiv.Perm X) (τ : Equiv.Perm Y) :
    LinearMap.trace K _ (frobH0 K σ τ) = (Fintype.card {f : X → Y // ∀ x, f (σ x) = τ (f x)} : K) := by
  rw [LinearMap.trace_eq_matrix_trace K (Pi.basisFun K (X → Y)), Matrix.trace, Fintype.card_subtype,
    Finset.card_filter, Nat.cast_sum]
  refine Finset.sum_congr rfl fun f _ => ?_
  have key : (τ.symm ∘ f ∘ σ = f) ↔ ∀ x, f (σ x) = τ (f x) := by
    rw [funext_iff]
    exact forall_congr' fun x => by simp [Equiv.symm_apply_eq]
  rw [Matrix.diag_apply, LinearMap.toMatrix_apply]
  simp only [Pi.basisFun_apply, Pi.basisFun_repr, frobH0, LinearMap.funLeft_apply, Pi.single_apply, key]
  split_ifs <;> simp

lemma trace_ne : LinearMap.trace ℚ _ (frobH0 ℚ (1 : Equiv.Perm Bool) (1 : Equiv.Perm Bool)) ≠
    LinearMap.trace ℚ _ (frobH0 ℚ (1 : Equiv.Perm Bool) (Equiv.swap true false)) := by
  rw [trace_frob, trace_frob, Ne, Nat.cast_inj]
  decide

end OMA_Helpers

open CategoryTheory OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_258464.main := by
  refine ⟨?_, trace_frob, 1, 1, 1, Equiv.swap true false, trace_ne⟩
  intro C _ _ _ G _
  refine ⟨fun X Y ρX ρY => ⟨actHom ρX ρY, (ev_iff _ _ _).2 (act_ev ρX ρY), fun ρ hρ => ?_⟩, ?_⟩
  · ext g
    exact ext_ev (((ev_iff _ _ _).1 hρ g).trans (act_ev ρX ρY g).symm)
  · intro X Y X' Y' ρX ρY ρX' ρY' ρM ρM' h h' u v hu hv
    have hn := natural ρX ρY ρX' ρY' ρM ρM' h h' u v hu hv
    refine ⟨hn, fun K _ H => ⟨rep ρM K H, rep ρM' K H, fun _ => rfl, fun _ => rfl, fun g x => ?_⟩⟩
    have e := congrArg (fun f => (H.map f.op).hom x) (hn g⁻¹)
    simp only [op_comp, H.map_comp] at e
    simp only [op_comp, H.map_comp]
    exact e.symm
