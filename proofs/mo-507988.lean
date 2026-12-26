import OMAStatements.S_mo_507988
import Mathlib

namespace OMA_Helpers
open CategoryTheory OMA.S_mo_507988

universe u

section
variable {C : Type u} [Category.{u} C] {W : ∀ {X Y : C}, (X ⟶ Y) → Prop}
  {D : Type u} [Category.{u} D]

noncomputable def evalGen (F : C ⥤ D) (hF : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w)) :
    ∀ {X Y : C}, LocGen C W X Y → (F.obj X ⟶ F.obj Y)
  | _, _, .fwd f => F.map f
  | _, _, .bwd w hw => @inv _ _ _ _ (F.map w) (hF w hw)

noncomputable def evalPath (F : C ⥤ D) (hF : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w)) :
    ∀ {X Y : C}, LocPath C W X Y → (F.obj X ⟶ F.obj Y)
  | _, _, .nil X => 𝟙 (F.obj X)
  | _, _, .cons e p => evalGen F hF e ≫ evalPath F hF p

theorem evalPath_append (F : C ⥤ D) (hF : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w)) :
    ∀ {X Y Z : C} (p : LocPath C W X Y) (q : LocPath C W Y Z),
      evalPath F hF (p.append q) = evalPath F hF p ≫ evalPath F hF q
  | _, _, _, .nil _, q => by simp [LocPath.append, evalPath]
  | _, _, _, .cons e p, q => by
      simp [LocPath.append, evalPath, evalPath_append F hF p q]

theorem evalPath_rel (F : C ⥤ D) (hF : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w))
    {X Y : C} {p q : LocPath C W X Y} (h : LocRel C W p q) :
    evalPath F hF p = evalPath F hF q := by
  induction h with
  | refl p => rfl
  | symm _ ih => exact ih.symm
  | trans _ _ ih1 ih2 => exact ih1.trans ih2
  | cons_congr e _ ih => simp only [evalPath, ih]
  | append_congr_left r _ ih => simp only [evalPath_append, ih]
  | map_id X => simp [evalPath, evalGen]
  | map_comp f g => simp [evalPath, evalGen]
  | fwd_bwd w hw => haveI := hF w hw; simp [evalPath, evalGen]
  | bwd_fwd w hw => haveI := hF w hw; simp [evalPath, evalGen]

noncomputable def lift (F : C ⥤ D) (hF : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w)) :
    Loc C W ⥤ D where
  obj X := F.obj (Loc.val X)
  map f := Quotient.lift (evalPath F hF) (fun _ _ h => evalPath_rel F hF h) f
  map_id X := rfl
  map_comp f g := by
    induction f using Quotient.inductionOn with | h p =>
    induction g using Quotient.inductionOn with | h q =>
    exact evalPath_append F hF p q

theorem lift_fac (F : C ⥤ D) (hF : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w)) :
    locFun C W ⋙ lift F hF = F :=
  CategoryTheory.Functor.hext (fun _ => rfl)
    (fun _ _ f => heq_of_eq (Category.comp_id (F.map f)))

theorem loc_iso {X Y : C} (w : X ⟶ Y) (hw : W w) : IsIso ((locFun C W).map w) :=
  ⟨⟨Quotient.mk _ (.cons (.bwd w hw) (.nil _)),
    Quotient.sound (.fwd_bwd w hw), Quotient.sound (.bwd_fwd w hw)⟩⟩

theorem map_path (G : Loc C W ⥤ D)
    (hF : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso ((locFun C W ⋙ G).map w)) :
    ∀ {X Y : C} (p : LocPath C W X Y),
      G.map (X := Loc.mk X) (Y := Loc.mk Y) (Quotient.mk (locSetoid C W X Y) p)
        = evalPath (locFun C W ⋙ G) hF p
  | _, _, .nil X => G.map_id (Loc.mk X)
  | _, _, .cons (.fwd f) p =>
      (G.map_comp ((locFun C W).map f) (Quotient.mk _ p)).trans
        (congrArg (fun t => G.map ((locFun C W).map f) ≫ t) (map_path G hF p))
  | _, _, .cons (.bwd (X := A) (Y := B) w hw) p => by
      let b : (Loc.mk B : Loc C W) ⟶ Loc.mk A := Quotient.mk _ (.cons (.bwd w hw) (.nil _))
      have hb : G.map b = @inv _ _ _ _ ((locFun C W ⋙ G).map w) (hF w hw) := by
        have h : (locFun C W).map w ≫ b = 𝟙 _ := Quotient.sound (.fwd_bwd w hw)
        exact @IsIso.eq_inv_of_hom_inv_id _ _ _ _ _ (hF w hw) _
          ((G.map_comp _ _).symm.trans ((congrArg G.map h).trans (G.map_id _)))
      refine (G.map_comp b (Quotient.mk _ p)).trans ?_
      rw [hb]
      exact congrArg (fun t => _ ≫ t) (map_path G hF p)

theorem lift_uniq (G : Loc C W ⥤ D) (F : C ⥤ D)
    (hF : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w))
    (h : locFun C W ⋙ G = F) : G = lift F hF := by
  subst h
  refine CategoryTheory.Functor.hext (fun _ => rfl) (fun X Y f => heq_of_eq ?_)
  induction f using Quotient.inductionOn with | h p =>
  exact map_path G hF p

theorem lift_eu (F : C ⥤ D) (hF : ∀ {X Y : C} (w : X ⟶ Y), W w → IsIso (F.map w)) :
    ∃! Fbar : Loc C W ⥤ D, locFun C W ⋙ Fbar = F :=
  ⟨lift F hF, lift_fac F hF, fun G h => lift_uniq G F hF h⟩
end

abbrev S := SingleObj BoolIdem.{0}
abbrev LS := Loc S (fun _ => True)

theorem fwd_one (f : (SingleObj.star BoolIdem.{0}) ⟶ SingleObj.star BoolIdem.{0}) :
    (locFun S (fun _ => True)).map f = 𝟙 _ := by
  haveI := loc_iso (W := fun {X Y : S} (_ : X ⟶ Y) => True) f trivial
  have hf : f ≫ f = f := ULift.ext _ _ (Bool.and_self _)
  rw [← cancel_epi ((locFun S (fun _ => True)).map f), ← Functor.map_comp, hf, Category.comp_id]

theorem path_one : ∀ {X Y : S} (p : LocPath S (fun _ => True) X Y),
    (Quotient.mk (locSetoid S (fun _ => True) X Y) p : (Loc.mk X : LS) ⟶ Loc.mk Y)
      = (locFun S (fun _ => True)).map (X := X) (Y := Y) (1 : BoolIdem.{0})
  | _, _, .nil _ => (fwd_one _).symm
  | _, _, .cons (.fwd f) p => by
      have h := path_one p
      refine (congrArg (fun t => (locFun S (fun _ => True)).map f ≫ t) h).trans ?_
      exact ((locFun S (fun _ => True)).map_comp _ _).symm.trans
        ((fwd_one _).trans (fwd_one _).symm)
  | _, _, .cons (.bwd (X := A) (Y := B) w hw) p => by
      have h := path_one p
      let b : (Loc.mk B : LS) ⟶ Loc.mk A := Quotient.mk _ (.cons (.bwd w hw) (.nil _))
      have h1 : b ≫ (locFun S (fun _ => True)).map w = 𝟙 _ := Quotient.sound (.bwd_fwd w hw)
      have h2 : (locFun S (fun _ => True)).map w = 𝟙 _ := fwd_one w
      have hb : b = 𝟙 _ := (Category.comp_id b).symm.trans
        ((congrArg (fun t => b ≫ t) h2.symm).trans h1)
      refine (congrArg (fun t => b ≫ t) h).trans ?_
      refine (congrArg (fun t => t ≫ _) hb).trans ?_
      exact (Category.id_comp _).trans rfl

end OMA_Helpers

open CategoryTheory OMA.S_mo_507988 OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_507988.main := by
  refine ⟨fun C _ W => ⟨fun w hw => loc_iso w hw, fun D _ F hF => lift_eu F hF, ?_⟩, ?_⟩
  · intro L _ q hq hL
    obtain ⟨G, hG, -⟩ := lift_eu (W := W) q hq
    obtain ⟨H, hH, -⟩ := hL (Loc C W) (locFun C W) (fun w hw => loc_iso w hw)
    refine ⟨G, H, hG, hH, ?_, ?_⟩
    · refine (lift_eu (W := W) (locFun C W) (fun w hw => loc_iso w hw)).unique ?_ rfl
      rw [← Functor.assoc, hG, hH]
    · refine (hL L q hq).unique ?_ rfl
      rw [← Functor.assoc, hH, hG]
  · intro X Y f g
    induction f using Quotient.inductionOn with | h p =>
    induction g using Quotient.inductionOn with | h q =>
    exact (path_one p).trans (path_one q).symm
