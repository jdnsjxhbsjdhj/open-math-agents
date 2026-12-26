import OMAStatements.S_mo_393246
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.Sites.CartesianClosed
import Mathlib.CategoryTheory.Sites.LeftExact
import Mathlib.CategoryTheory.Sites.Types
import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Closure of Grothendieck SDT-topoi under internal presheaf categories

We prove `OMA.solution` for `mo-393246`: for every Grothendieck SDT-topos `E` and every internal
category `C` in `E`, the category `InternalPresheaf C` of internal presheaves on `C` is again a
Grothendieck SDT-topos.

The proof proceeds in three stages:
1. Equivalence invariance of `InternalPresheaf` and of `SDTStructure`, reducing to
   `E = Sheaf J (Type u)` on a small Grothendieck site `(S, J)`.
2. Construction of the small Grothendieck category of elements `GrothSite J C` and induced
   Grothendieck topology `grothTopology J C` with `InternalPresheaf C ≌ Sheaf (grothTopology J C)`.
3. Lifting of the full synthetic domain theory structure along the essential geometric morphism
   `piShriek ⊣ piStar : InternalPresheaf C ⇄ Sheaf J (Type u)`: lifted Rosolini dominance with
   finite joins and Phoa principle (via Frobenius reciprocity for `piShriek`), slice-fibered
   partial map classifier commuting with `piStar`, inductive initial algebra, final coalgebra,
   and internal completeness of the lifted dominance and its lift.
-/

namespace Mo393246

open CategoryTheory CategoryTheory.Limits Opposite OMA.S_mo_393246

universe u v

lemma InternalPresheafHom_ext {E : Type v} [Category.{u} E] {C : InternalCategory E}
    {P Q : InternalPresheaf C} {α β : P ⟶ Q} (h : α.hom = β.hom) : α = β := by
  cases α; cases β; cases h; rfl

/-! ### Section 1: Transport of internal categories, internal presheaves, and SDT structures -/

section EquivTransport

variable {E : Type v} [Category.{u} E] {E' : Type w} [Category.{u} E']

private lemma uNat (e : E ≌ E') {X Y : E} (f : X ⟶ Y) :
    f ≫ e.unit.app Y = e.unit.app X ≫ e.inverse.map (e.functor.map f) := e.unit.naturality f

private lemma uInvNat (e : E ≌ E') {X Y : E} (f : X ⟶ Y) :
    e.inverse.map (e.functor.map f) ≫ e.unitInv.app Y = e.unitInv.app X ≫ f :=
  e.unitInv.naturality f

private lemma cNat (e : E ≌ E') {X Y : E'} (f : X ⟶ Y) :
    e.functor.map (e.inverse.map f) ≫ e.counit.app Y = e.counit.app X ≫ f :=
  e.counit.naturality f

private lemma cInvNat (e : E ≌ E') {X Y : E'} (f : X ⟶ Y) :
    f ≫ e.counitInv.app Y = e.counitInv.app X ≫ e.functor.map (e.inverse.map f) :=
  e.counitInv.naturality f

private lemma u_uInv (e : E ≌ E') (X : E) : e.unit.app X ≫ e.unitInv.app X = 𝟙 X :=
  e.unitIso.hom_inv_id_app X

private lemma uInv_u (e : E ≌ E') (X : E) :
    e.unitInv.app X ≫ e.unit.app X = 𝟙 (e.inverse.obj (e.functor.obj X)) :=
  e.unitIso.inv_hom_id_app X

private lemma c_cInv (e : E ≌ E') (X : E') :
    e.counit.app X ≫ e.counitInv.app X = 𝟙 (e.functor.obj (e.inverse.obj X)) :=
  e.counitIso.hom_inv_id_app X

private lemma cInv_c (e : E ≌ E') (X : E') : e.counitInv.app X ≫ e.counit.app X = 𝟙 X :=
  e.counitIso.inv_hom_id_app X

private lemma f_u_c (e : E ≌ E') (X : E) :
    e.functor.map (e.unit.app X) ≫ e.counit.app (e.functor.obj X) = 𝟙 (e.functor.obj X) :=
  e.functor_unit_comp X

private lemma f_uInv (e : E ≌ E') (X : E) :
    e.functor.map (e.unitInv.app X) = e.counit.app (e.functor.obj X) := by
  rw [← cancel_epi (e.functor.map (e.unit.app X)), ← e.functor.map_comp, u_uInv e]
  exact (e.functor.map_id X).trans (f_u_c e X).symm

private lemma cInv_f_uInv (e : E ≌ E') {A : E'} {X : E} (k : A ⟶ e.functor.obj X) :
    e.counitInv.app A ≫ e.functor.map (e.inverse.map k ≫ e.unitInv.app X) = k := by
  simp [f_uInv e]

private lemma g_c_uInv (e : E ≌ E') (X : E') :
    e.inverse.map (e.counit.app X) = e.unitInv.app (e.inverse.obj X) :=
  (e.unitInv_app_inverse X).symm

private lemma g_cInv_u (e : E ≌ E') (X : E') :
    e.inverse.map (e.counitInv.app X) = e.unit.app (e.inverse.obj X) :=
  (e.unit_app_inverse X).symm

private lemma unmap_eq (e : E ≌ E') {W : E'} {X Y : E} {a : W ⟶ e.functor.obj X}
    {b : W ⟶ e.functor.obj Y} {p : X ⟶ Y} (h : a ≫ e.functor.map p = b) :
    (e.inverse.map a ≫ e.unitInv.app X) ≫ p = e.inverse.map b ≫ e.unitInv.app Y := by
  rw [Category.assoc, ← uInvNat e p, ← Category.assoc, ← e.inverse.map_comp, h]

private lemma unmap_cancel (e : E ≌ E') {W : E'} {X Y : E} {a b : W ⟶ e.functor.obj X}
    {p : X ⟶ Y}
    (h : (e.inverse.map a ≫ e.unitInv.app X) ≫ p = (e.inverse.map b ≫ e.unitInv.app X) ≫ p) :
    a ≫ e.functor.map p = b ≫ e.functor.map p := by
  apply e.inverse.map_injective
  apply (cancel_mono (e.unitInv.app Y)).mp
  simpa only [e.inverse.map_comp, Category.assoc, uInvNat e p] using h

private lemma isPullback_iso_horiz {P X Y Z X' Z' : E}
    {f : P ⟶ X} {g : P ⟶ Y} {h : X ⟶ Z} {k : Y ⟶ Z}
    (iX : X ≅ X') (iZ : Z ≅ Z') {f₁ : P ⟶ X'} {h₁ : X' ⟶ Z'} {k₁ : Y ⟶ Z'}
    (hf : f ≫ iX.hom = f₁) (hh : iX.hom ≫ h₁ = h ≫ iZ.hom) (hk : k ≫ iZ.hom = k₁)
    (hpb : IsPullback f g h k) : IsPullback f₁ g h₁ k₁ := by
  have hw : f₁ ≫ h₁ = g ≫ k₁ := by
    rw [← hf, Category.assoc, hh, ← Category.assoc, hpb.w, Category.assoc, hk]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s => hpb.lift (s.fst ≫ iX.inv) s.snd (by
      apply (cancel_mono iZ.hom).mp
      simp only [Category.assoc, hk, ← s.condition, ← hh, Iso.inv_hom_id_assoc]))
    (fun s => by
      rw [← hf, ← Category.assoc, hpb.lift_fst, Category.assoc, iX.inv_hom_id, Category.comp_id])
    (fun s => hpb.lift_snd _ _ _)
    (fun s l hl₁ hl₂ => hpb.hom_ext
      (by
        apply (cancel_mono iX.hom).mp
        rw [Category.assoc, hf, hl₁, hpb.lift_fst, Category.assoc, iX.inv_hom_id,
          Category.comp_id])
      (hl₂.trans (hpb.lift_snd _ _ _).symm)))

private lemma isPullback_unmap (e : E ≌ E') {U X : E'} {term sig : E}
    {m : U ⟶ X} {u : U ⟶ e.functor.obj term} {c : X ⟶ e.functor.obj sig}
    {truth : term ⟶ sig} (hp : IsPullback m u c (e.functor.map truth)) :
    IsPullback (e.inverse.map m) (e.inverse.map u ≫ e.unitInv.app term)
      (e.inverse.map c ≫ e.unitInv.app sig) truth :=
  (isPullback_iso_horiz (e.unitIso.symm.app term) (e.unitIso.symm.app sig)
    rfl (uInvNat e truth).symm rfl (hp.map e.inverse).flip).flip

private lemma isPullback_counit_left (e : E ≌ E') {U X term sig : E'}
    {m : U ⟶ X} {u : e.functor.obj (e.inverse.obj U) ⟶ term}
    {c : e.functor.obj (e.inverse.obj X) ⟶ sig} {truth : term ⟶ sig}
    (hp : IsPullback (e.functor.map (e.inverse.map m)) u c truth) :
    IsPullback m (e.counitInv.app U ≫ u) (e.counitInv.app X ≫ c) truth := by
  have hnat : m ≫ e.counitInv.app X =
      e.counitInv.app U ≫ e.functor.map (e.inverse.map m) :=
    cInvNat e m
  have hw : m ≫ e.counitInv.app X ≫ c = (e.counitInv.app U ≫ u) ≫ truth := by
    rw [← Category.assoc, hnat, Category.assoc, hp.w, Category.assoc]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s => hp.lift (s.fst ≫ e.counitInv.app X) s.snd
      (by rw [Category.assoc, s.condition]) ≫ e.counit.app U)
    (fun s => by
      have hn2 : e.counit.app U ≫ m =
          e.functor.map (e.inverse.map m) ≫ e.counit.app X :=
        (cNat e m).symm
      rw [Category.assoc, hn2, ← Category.assoc, hp.lift_fst, Category.assoc,
        cInv_c e, Category.comp_id])
    (fun s => by
      have : (hp.lift (s.fst ≫ e.counitInv.app X) s.snd
            (by rw [Category.assoc, s.condition]) ≫ e.counit.app U) ≫ e.counitInv.app U ≫ u =
          hp.lift (s.fst ≫ e.counitInv.app X) s.snd (by rw [Category.assoc, s.condition]) ≫
            (e.counit.app U ≫ e.counitInv.app U) ≫ u := by
        simp only [Category.assoc]
      rw [this, c_cInv e, Category.id_comp, hp.lift_snd])
    (fun s l hl₁ hl₂ => by
      apply (cancel_mono (e.counitInv.app U)).mp
      rw [Category.assoc, c_cInv e, Category.comp_id]
      exact hp.hom_ext
        (by rw [hp.lift_fst, Category.assoc, ← hnat, ← Category.assoc, hl₁])
        (by rw [hp.lift_snd, Category.assoc, hl₂])))

noncomputable def mapInternalCategory (e : E ≌ E') (C : InternalCategory E) :
    InternalCategory E' where
  obj := e.functor.obj C.obj
  mor := e.functor.obj C.mor
  src := e.functor.map C.src
  tgt := e.functor.map C.tgt
  idMor := e.functor.map C.idMor
  id_src := by rw [← e.functor.map_comp, C.id_src, e.functor.map_id]
  id_tgt := by rw [← e.functor.map_comp, C.id_tgt, e.functor.map_id]
  compObj := e.functor.obj C.compObj
  fst := e.functor.map C.fst
  snd := e.functor.map C.snd
  isPullback := C.isPullback.map e.functor
  comp := e.functor.map C.comp
  comp_src := by rw [← e.functor.map_comp, C.comp_src, e.functor.map_comp]
  comp_tgt := by rw [← e.functor.map_comp, C.comp_tgt, e.functor.map_comp]
  id_comp := fun {W} f l h1 h2 => by
    apply e.inverse.map_injective
    apply (cancel_mono (e.unitInv.app C.mor)).mp
    rw [e.inverse.map_comp, Category.assoc, uInvNat e C.comp, ← Category.assoc]
    refine C.id_comp _ _ ?_ (unmap_eq e h2)
    have h1' : l ≫ e.functor.map C.fst = (f ≫ e.functor.map C.src) ≫ e.functor.map C.idMor := by
      simpa only [Category.assoc, e.functor.map_comp] using h1
    have h := unmap_eq e h1'
    simpa using h
  comp_id := fun {W} f r h1 h2 => by
    apply e.inverse.map_injective
    apply (cancel_mono (e.unitInv.app C.mor)).mp
    rw [e.inverse.map_comp, Category.assoc, uInvNat e C.comp, ← Category.assoc]
    refine C.comp_id _ _ (unmap_eq e h1) ?_
    have h2' : r ≫ e.functor.map C.snd = (f ≫ e.functor.map C.tgt) ≫ e.functor.map C.idMor := by
      simpa only [Category.assoc, e.functor.map_comp] using h2
    have h := unmap_eq e h2'
    simpa using h
  assoc := fun {W} h g f hg gf hg_f h_gf h1 h2 h3 h4 h5 h6 h7 h8 =>
    unmap_cancel e (C.assoc _ _ _ _ _ _ _
      (unmap_eq e h1) (unmap_eq e h2) (unmap_eq e h3) (unmap_eq e h4)
      ((unmap_eq e h5).trans (by simp))
      (unmap_eq e h6) (unmap_eq e h7)
      ((unmap_eq e h8).trans (by simp)))

noncomputable def mapInternalPresheafObj (e : E ≌ E') {C : InternalCategory E}
    (P : InternalPresheaf C) : InternalPresheaf (mapInternalCategory e C) where
  carrier := e.functor.obj P.carrier
  proj := e.functor.map P.proj
  actObj := e.functor.obj P.actObj
  actMor := e.functor.map P.actMor
  actVal := e.functor.map P.actVal
  isPullback := P.isPullback.map e.functor
  act := e.functor.map P.act
  act_proj := by
    change e.functor.map P.act ≫ e.functor.map P.proj =
      e.functor.map P.actMor ≫ e.functor.map C.src
    rw [← e.functor.map_comp, P.act_proj, e.functor.map_comp]
  id_act := fun {W} x a h1 h2 => by
    change a ≫ e.functor.map P.actMor =
      x ≫ e.functor.map P.proj ≫ e.functor.map C.idMor at h1
    apply e.inverse.map_injective
    apply (cancel_mono (e.unitInv.app P.carrier)).mp
    rw [e.inverse.map_comp, Category.assoc, uInvNat e P.act, ← Category.assoc]
    refine P.id_act _ _ ?_ (unmap_eq e h2)
    have h1' : a ≫ e.functor.map P.actMor = (x ≫ e.functor.map P.proj) ≫ e.functor.map C.idMor :=
        by
      simpa only [Category.assoc] using h1
    have h := unmap_eq e h1'
    simpa using h
  comp_act := fun {W} g f x gf fx g_fx gf_x h1 h2 h3 h4 h5 h6 h7 h8 =>
    unmap_cancel e (P.comp_act _ _ _ _ _ _ _
      (unmap_eq e h1) (unmap_eq e h2) (unmap_eq e h3) (unmap_eq e h4) (unmap_eq e h5)
      ((unmap_eq e h6).trans (by simp))
      ((unmap_eq e h7).trans (by
        exact (congrArg (· ≫ e.unitInv.app C.mor)
          (e.inverse.map_comp gf (e.functor.map C.comp))).trans
          ((Category.assoc _ _ _).trans
            ((congrArg (e.inverse.map gf ≫ ·) (uInvNat e C.comp)).trans
              (Category.assoc _ _ _).symm))))
      (unmap_eq e h8))

noncomputable def mapInternalPresheafFunctor (e : E ≌ E') (C : InternalCategory E) :
    InternalPresheaf C ⥤ InternalPresheaf (mapInternalCategory e C) where
  obj := mapInternalPresheafObj e
  map {P Q} α :=
    { hom := e.functor.map α.hom
      hom_proj := by
        change e.functor.map α.hom ≫ e.functor.map Q.proj = e.functor.map P.proj
        rw [← e.functor.map_comp, α.hom_proj]
      hom_act := fun qx hqm hqv => by
        obtain ⟨qx₀, rfl⟩ := e.functor.map_surjective qx
        change e.functor.map P.act ≫ e.functor.map α.hom =
          e.functor.map qx₀ ≫ e.functor.map Q.act
        rw [← e.functor.map_comp, ← e.functor.map_comp]
        refine congrArg e.functor.map (α.hom_act qx₀ ?_ ?_)
        · exact e.functor.map_injective (by
            change e.functor.map qx₀ ≫ e.functor.map Q.actMor = e.functor.map P.actMor at hqm
            rwa [← e.functor.map_comp] at hqm)
        · exact e.functor.map_injective (by
            change e.functor.map qx₀ ≫ e.functor.map Q.actVal =
              e.functor.map P.actVal ≫ e.functor.map α.hom at hqv
            rwa [← e.functor.map_comp, ← e.functor.map_comp] at hqv) }
  map_id P := InternalPresheafHom_ext (e.functor.map_id P.carrier)
  map_comp α β := InternalPresheafHom_ext (e.functor.map_comp α.hom β.hom)

noncomputable def internalPresheafIsoOfCatIso {C₁ C₂ : InternalCategory E}
    (iObj : C₁.obj ≅ C₂.obj) (iMor : C₁.mor ≅ C₂.mor) (iComp : C₁.compObj ≅ C₂.compObj)
    (hsrc : iMor.hom ≫ C₂.src = C₁.src ≫ iObj.hom)
    (htgt : iMor.hom ≫ C₂.tgt = C₁.tgt ≫ iObj.hom)
    (hid : iObj.hom ≫ C₂.idMor = C₁.idMor ≫ iMor.hom)
    (hfst : iComp.hom ≫ C₂.fst = C₁.fst ≫ iMor.hom)
    (hsnd : iComp.hom ≫ C₂.snd = C₁.snd ≫ iMor.hom)
    (hcomp : iComp.hom ≫ C₂.comp = C₁.comp ≫ iMor.hom) :
    InternalPresheaf C₁ ⥤ InternalPresheaf C₂ where
  obj P :=
    { carrier := P.carrier
      proj := P.proj ≫ iObj.hom
      actObj := P.actObj
      actMor := P.actMor ≫ iMor.hom
      actVal := P.actVal
      isPullback := isPullback_iso_horiz iMor iObj rfl htgt rfl P.isPullback
      act := P.act
      act_proj := by rw [← Category.assoc, P.act_proj, Category.assoc, ← hsrc, Category.assoc]
      id_act := fun {W} x a h1 h2 => P.id_act x a
        (by
          apply (cancel_mono iMor.hom).mp
          simp [h1, hid])
        h2
      comp_act := fun {W} g f x gf fx g_fx gf_x h1 h2 h3 h4 h5 h6 h7 h8 =>
        P.comp_act (g ≫ iMor.inv) (f ≫ iMor.inv) x (gf ≫ iComp.inv) fx g_fx gf_x
          (by
            apply (cancel_mono iMor.hom).mp
            simp [← h1, ← hfst])
          (by
            apply (cancel_mono iMor.hom).mp
            simp [← h2, ← hsnd])
          (by simp [← h3])
          h4
          (by simp [← h5])
          h6
          (by
            apply (cancel_mono iMor.hom).mp
            simp only [Category.assoc, h7, ← hcomp, Iso.inv_hom_id_assoc])
          h8 }
  map α :=
    { hom := α.hom
      hom_proj := by dsimp; rw [← Category.assoc, α.hom_proj]
      hom_act := fun qx hqm hqv =>
        α.hom_act qx ((cancel_mono iMor.hom).mp (by dsimp at hqm
                                                    rwa [← Category.assoc] at hqm)) hqv }
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def internalPresheafEquiv (e : E ≌ E') (C : InternalCategory E) :
    InternalPresheaf C ≌ InternalPresheaf (mapInternalCategory e C) := by
  let C' := mapInternalCategory e C
  let F : InternalPresheaf C ⥤ InternalPresheaf C' := mapInternalPresheafFunctor e C
  let G₀ : InternalPresheaf C' ⥤ InternalPresheaf (mapInternalCategory e.symm C') :=
    mapInternalPresheafFunctor e.symm C'
  let R : InternalPresheaf (mapInternalCategory e.symm C') ⥤ InternalPresheaf C :=
    internalPresheafIsoOfCatIso (e.unitIso.symm.app C.obj) (e.unitIso.symm.app C.mor)
      (e.unitIso.symm.app C.compObj)
      (uInvNat e C.src).symm (uInvNat e C.tgt).symm
      (uInvNat e C.idMor).symm (uInvNat e C.fst).symm
      (uInvNat e C.snd).symm (uInvNat e C.comp).symm
  let G : InternalPresheaf C' ⥤ InternalPresheaf C := G₀ ⋙ R
  refine CategoryTheory.Equivalence.mk F G
    (NatIso.ofComponents
      (fun P =>
        { hom :=
            { hom := e.unit.app P.carrier
              hom_proj := by
                change e.unit.app P.carrier ≫ e.inverse.map (e.functor.map P.proj) ≫
                  e.unitInv.app C.obj = P.proj
                rw [← Category.assoc, ← uNat e P.proj, Category.assoc,
                  u_uInv e, Category.comp_id]
              hom_act := fun qx hqm hqv => by
                have hqx : qx = e.unit.app P.actObj :=
                  (G.obj (F.obj P)).isPullback.hom_ext
                    (hqm.trans (by
                      change P.actMor = e.unit.app P.actObj ≫
                        e.inverse.map (e.functor.map P.actMor) ≫ e.unitInv.app C.mor
                      rw [← Category.assoc, ← uNat e P.actMor, Category.assoc,
                        u_uInv e, Category.comp_id]))
                    (hqv.trans (uNat e P.actVal))
                rw [hqx]
                exact uNat e P.act }
          inv :=
            { hom := e.unitInv.app P.carrier
              hom_proj := (uInvNat e P.proj).symm
              hom_act := fun qx hqm hqv => by
                have hqx : qx = e.unitInv.app P.actObj :=
                  P.isPullback.hom_ext
                    (hqm.trans (uInvNat e P.actMor))
                    (hqv.trans (uInvNat e P.actVal))
                rw [hqx]
                exact uInvNat e P.act }
          hom_inv_id := InternalPresheafHom_ext (u_uInv e P.carrier)
          inv_hom_id := InternalPresheafHom_ext (uInv_u e P.carrier) })
      (fun α => InternalPresheafHom_ext (uNat e α.hom)))
    (NatIso.ofComponents
      (fun Q =>
        { hom :=
            { hom := e.counit.app Q.carrier
              hom_proj := by
                change e.counit.app Q.carrier ≫ Q.proj =
                  e.functor.map (e.inverse.map Q.proj ≫ e.unitInv.app C.obj)
                exact ((e.functor.map_comp (e.inverse.map Q.proj) (e.unitInv.app C.obj)).trans
                  ((congrArg _ (f_uInv e C.obj)).trans (cNat e Q.proj))).symm
              hom_act := fun qx hqm hqv => by
                have hqx : qx = e.counit.app Q.actObj :=
                  Q.isPullback.hom_ext
                    (hqm.trans (by
                      exact (e.functor.map_comp (e.inverse.map Q.actMor)
                        (e.unitInv.app C.mor)).trans
                        ((congrArg _ (f_uInv e C.mor)).trans (cNat e Q.actMor))))
                    (hqv.trans (cNat e Q.actVal))
                rw [hqx]
                exact cNat e Q.act }
          inv :=
            { hom := e.counitInv.app Q.carrier
              hom_proj := by
                change e.counitInv.app Q.carrier ≫
                  e.functor.map (e.inverse.map Q.proj ≫ e.unitInv.app C.obj) = Q.proj
                exact cInv_f_uInv e Q.proj
              hom_act := fun qx hqm hqv => by
                have hqx : qx = e.counitInv.app Q.actObj :=
                  (F.obj (G.obj Q)).isPullback.hom_ext
                    (hqm.trans (by
                      change Q.actMor = e.counitInv.app Q.actObj ≫
                        e.functor.map (e.inverse.map Q.actMor ≫ e.unitInv.app C.mor)
                      exact (cInv_f_uInv e Q.actMor).symm))
                    (hqv.trans (cInvNat e Q.actVal))
                rw [hqx]
                exact cInvNat e Q.act }
          hom_inv_id := InternalPresheafHom_ext (c_cInv e Q.carrier)
          inv_hom_id := InternalPresheafHom_ext (cInv_c e Q.carrier) })
      (fun β => InternalPresheafHom_ext (cNat e β.hom)))

lemma isClassifiedBy_iff_map (e : E ≌ E') {term sig : E} {truth : term ⟶ sig}
    {U X : E'} {m : U ⟶ X} :
    IsClassifiedBy (e.functor.map truth) m ↔ IsClassifiedBy truth (e.inverse.map m) := by
  refine ⟨fun ⟨chi, u, hp⟩ => ⟨_, _, isPullback_unmap e hp⟩, fun ⟨chi, u, hp⟩ => ?_⟩
  exact ⟨_, _, isPullback_counit_left e (hp.map e.functor)⟩

noncomputable def mapDominance (e : E ≌ E') (D : Dominance E) : Dominance E' where
  term := e.functor.obj D.term
  isTerminal := D.isTerminal.isTerminalObj e.functor
  sig := e.functor.obj D.sig
  truth := e.functor.map D.truth
  mono_truth := by
    have : Mono D.truth := D.mono_truth
    exact e.functor.map_mono D.truth
  char_unique := fun h₁ h₂ => by
    apply e.inverse.map_injective
    apply (cancel_mono (e.unitInv.app D.sig)).mp
    exact D.char_unique (isPullback_unmap e h₁) (isPullback_unmap e h₂)
  comp_classified := fun g f hg hf => by
    rw [isClassifiedBy_iff_map e, e.inverse.map_comp]
    exact D.comp_classified _ _ ((isClassifiedBy_iff_map e).mp hg)
      ((isClassifiedBy_iff_map e).mp hf)

lemma impLe_iff_unmap (e : E ≌ E') (D : Dominance E) {W : E'}
    (p q : W ⟶ e.functor.obj D.sig) :
    (mapDominance e D).ImpLe p q ↔
      D.ImpLe (e.inverse.map p ≫ e.unitInv.app D.sig)
        (e.inverse.map q ≫ e.unitInv.app D.sig) := by
  refine ⟨fun h U V m u n vt hm hn => ?_, fun h U V m u n vt hm hn => ?_⟩
  · have hm1 : IsPullback (e.functor.map m ≫ e.counit.app W) (e.functor.map u)
        p (e.functor.map D.truth) :=
      isPullback_iso_horiz (e.counitIso.app W) (Iso.refl _) rfl
        (by
          dsimp
          rw [Category.comp_id, ← cancel_epi (e.counitInv.app W), ← Category.assoc, cInv_c e]
          exact (Category.id_comp p).trans (cInv_f_uInv e p).symm)
        (Category.comp_id _) (hm.map e.functor)
    have hn1 : IsPullback (e.functor.map n ≫ e.counit.app W) (e.functor.map vt)
        q (e.functor.map D.truth) :=
      isPullback_iso_horiz (e.counitIso.app W) (Iso.refl _) rfl
        (by
          dsimp
          rw [Category.comp_id, ← cancel_epi (e.counitInv.app W), ← Category.assoc, cInv_c e]
          exact (Category.id_comp q).trans (cInv_f_uInv e q).symm)
        (Category.comp_id _) (hn.map e.functor)
    obtain ⟨i, hi⟩ := h _ _ _ _ hm1 hn1
    refine ⟨e.unit.app U ≫ e.inverse.map i ≫ e.unitInv.app V, ?_⟩
    have hstep : e.inverse.map i ≫ e.unitInv.app V ≫ n =
        e.inverse.map (e.functor.map m) ≫ e.unitInv.app (e.inverse.obj W) := by
      have hi' : (i ≫ e.functor.map n) ≫ e.counit.app W = e.functor.map m ≫ e.counit.app W := by
        simpa only [Category.assoc] using hi
      have := congrArg e.inverse.map hi'
      rw [e.inverse.map_comp, e.inverse.map_comp, e.inverse.map_comp, g_c_uInv e,
        Category.assoc, uInvNat e n] at this
      exact this
    rw [Category.assoc, Category.assoc, hstep, ← Category.assoc, ← uNat e m,
      Category.assoc, u_uInv e, Category.comp_id]
  · obtain ⟨i, hi⟩ := h _ _ _ _ (isPullback_unmap e hm) (isPullback_unmap e hn)
    refine ⟨e.counitInv.app U ≫ e.functor.map i ≫ e.counit.app V, ?_⟩
    rw [Category.assoc, Category.assoc, ← cNat e n,
      ← Category.assoc (e.functor.map i), ← e.functor.map_comp, hi, ← Category.assoc,
      ← cInvNat e m, Category.assoc, cInv_c e, Category.comp_id]

lemma mapDominance_hasFiniteJoins (e : E ≌ E') {D : Dominance E} (hJ : D.HasFiniteJoins) :
    (mapDominance e D).HasFiniteJoins := by
  refine ⟨fun init hI X => ?_, fun {X U₁ U₂ J} m₁ m₂ j _ _ _ hc₁ hc₂ hleast => ?_⟩
  · change IsClassifiedBy (e.functor.map D.truth) (hI.to X)
    rw [isClassifiedBy_iff_map e]
    let hI' : IsInitial (e.inverse.obj init) := hI.isInitialObj e.inverse
    have heq : e.inverse.map (hI.to X) = hI'.to (e.inverse.obj X) := hI'.hom_ext _ _
    rw [heq]
    exact hJ.1 _ hI' _
  · change IsClassifiedBy (e.functor.map D.truth) j
    rw [isClassifiedBy_iff_map e]
    have : Mono (e.inverse.map m₁) := e.inverse.map_mono m₁
    have : Mono (e.inverse.map m₂) := e.inverse.map_mono m₂
    have : Mono (e.inverse.map j) := e.inverse.map_mono j
    refine hJ.2 (e.inverse.map m₁) (e.inverse.map m₂) (e.inverse.map j)
      ((isClassifiedBy_iff_map e).mp hc₁) ((isClassifiedBy_iff_map e).mp hc₂) ⟨⟨?_, ?_⟩, ?_⟩
    · exact Subobject.mk_le_mk_of_comm (e.inverse.map (Subobject.ofMkLEMk _ _ hleast.1.1))
        (by rw [← e.inverse.map_comp, Subobject.ofMkLEMk_comp])
    · exact Subobject.mk_le_mk_of_comm (e.inverse.map (Subobject.ofMkLEMk _ _ hleast.1.2))
        (by rw [← e.inverse.map_comp, Subobject.ofMkLEMk_comp])
    · intro S ⟨hS₁, hS₂⟩
      have : Mono (e.functor.map S.arrow) := e.functor.map_mono S.arrow
      have : Mono (e.functor.map S.arrow ≫ e.counit.app X) := mono_comp _ _
      have mkBound : ∀ {U : E'} (m : U ⟶ X) [Mono m],
          Subobject.mk (e.inverse.map m) ≤ S →
          Subobject.mk m ≤ Subobject.mk (e.functor.map S.arrow ≫ e.counit.app X) := by
        intro U m _ hSm
        refine Subobject.mk_le_mk_of_comm
          (e.counitInv.app U ≫ e.functor.map (Subobject.ofMkLE _ _ hSm)) ?_
        rw [Category.assoc, ← e.functor.map_comp_assoc, Subobject.ofMkLE_arrow,
          ← Category.assoc, ← cInvNat e m, Category.assoc, cInv_c e, Category.comp_id]
      have hsub : Subobject.mk j ≤ Subobject.mk (e.functor.map S.arrow ≫ e.counit.app X) :=
        hleast.2 ⟨mkBound m₁ hS₁, mkBound m₂ hS₂⟩
      have hk : Subobject.ofMkLEMk _ _ hsub ≫ e.functor.map S.arrow ≫ e.counit.app X = j :=
        Subobject.ofMkLEMk_comp hsub
      have hle : Subobject.mk (e.inverse.map j) ≤ Subobject.mk S.arrow :=
        Subobject.mk_le_mk_of_comm
          (e.inverse.map (Subobject.ofMkLEMk _ _ hsub) ≫ e.unitInv.app (S : E)) (by
            rw [Category.assoc, ← uInvNat e S.arrow]
            have h2 := congrArg e.inverse.map hk
            rw [e.inverse.map_comp, e.inverse.map_comp, g_c_uInv e] at h2
            simpa only [Category.assoc] using h2)
      simpa only [Subobject.mk_arrow] using hle

private noncomputable def isLimit_unmap_binaryFan (e : E ≌ E') {T W : E'} {V : E}
    {p : W ⟶ T} {q : W ⟶ e.functor.obj V} (hl : IsLimit (BinaryFan.mk p q)) :
    IsLimit (BinaryFan.mk (e.inverse.map p) (e.inverse.map q ≫ e.unitInv.app V)) := by
  let liftF : ∀ {R : E}, (R ⟶ e.inverse.obj T) → (R ⟶ V) → (R ⟶ e.inverse.obj W) :=
    fun {R} a b => e.unit.app R ≫ e.inverse.map
      (BinaryFan.IsLimit.lift hl (e.functor.map a ≫ e.counit.app T) (e.functor.map b))
  have hfl : ∀ {R : E} (a : R ⟶ e.inverse.obj T) (b : R ⟶ V),
      BinaryFan.IsLimit.lift hl (e.functor.map a ≫ e.counit.app T) (e.functor.map b) ≫ p =
        e.functor.map a ≫ e.counit.app T := fun a b =>
    hl.fac (BinaryFan.mk (e.functor.map a ≫ e.counit.app T) (e.functor.map b)) ⟨WalkingPair.left⟩
  have hfr : ∀ {R : E} (a : R ⟶ e.inverse.obj T) (b : R ⟶ V),
      BinaryFan.IsLimit.lift hl (e.functor.map a ≫ e.counit.app T) (e.functor.map b) ≫ q =
        e.functor.map b := fun a b =>
    hl.fac (BinaryFan.mk (e.functor.map a ≫ e.counit.app T) (e.functor.map b)) ⟨WalkingPair.right⟩
  refine BinaryFan.IsLimit.mk _ (fun a b => liftF a b)
    (fun {R} a b => by
      dsimp [liftF]
      rw [Category.assoc, ← e.inverse.map_comp, hfl a b, e.inverse.map_comp, g_c_uInv e,
        ← Category.assoc, ← uNat e a, Category.assoc, u_uInv e, Category.comp_id])
    (fun {R} a b => by
      dsimp [liftF]
      rw [Category.assoc, ← Category.assoc (e.inverse.map _), ← e.inverse.map_comp, hfr a b,
        ← Category.assoc, ← uNat e b]; simp)
    (fun {R} a b l hl₁ hl₂ => by
      have hrhs : e.functor.map (liftF a b) ≫ e.counit.app W =
          BinaryFan.IsLimit.lift hl (e.functor.map a ≫ e.counit.app T) (e.functor.map b) := by
        dsimp [liftF]
        rw [e.functor.map_comp, Category.assoc, cNat e, ← Category.assoc, f_u_c e,
          Category.id_comp]
      apply e.functor.map_injective
      apply (cancel_mono (e.counit.app W)).mp
      refine BinaryFan.IsLimit.hom_ext hl ?_ ?_
      · dsimp
        have hl₁' : l ≫ e.inverse.map p = a := hl₁
        rw [Category.assoc, ← cNat e p, ← e.functor.map_comp_assoc, hl₁',
          ← hfl a b, ← hrhs, Category.assoc]
      · dsimp
        have hl₂' : l ≫ e.inverse.map q ≫ e.unitInv.app V = b := hl₂
        rw [Category.assoc, ← cNat e q, ← e.functor.map_comp_assoc, ← f_uInv e V,
          ← e.functor.map_comp, Category.assoc, hl₂', ← hfr a b, ← hrhs, Category.assoc])

lemma mapDominance_phoa (e : E ≌ E') {D : Dominance E} (hP : D.SatisfiesPhoaPrinciple) :
    (mapDominance e D).SatisfiesPhoaPrinciple := by
  rcases hP with ⟨init, hI, bot, u₀, hbot, hphoa⟩
  let D' := mapDominance e D
  let hI' : IsInitial (e.functor.obj init) := hI.isInitialObj e.functor
  refine ⟨e.functor.obj init, hI', e.functor.map bot, e.functor.map u₀, ?_, ?_⟩
  · have heq : hI'.to D'.term = e.functor.map (hI.to D.term) := hI'.hom_ext _ _
    rw [heq]
    exact hbot.map e.functor
  · intro W WS fst snd i₀ i₁ hlim hi₀1 hi₀2 hi₁1 hi₁2
    have hlim' := isLimit_unmap_binaryFan e hlim
    have hj₀2 : e.inverse.map i₀ ≫ e.inverse.map snd ≫ e.unitInv.app D.sig =
        D.isTerminal.from (e.inverse.obj W) ≫ bot := by
      have hcomp : e.inverse.map i₀ ≫ e.inverse.map snd ≫ e.unitInv.app D.sig =
          e.inverse.map (i₀ ≫ snd) ≫ e.unitInv.app D.sig := by
        dsimp [D', mapDominance] at snd ⊢; rw [e.inverse.map_comp, Category.assoc]
      let tW : W ⟶ e.functor.obj D.term := D'.isTerminal.from W
      have step : (e.inverse.map tW ≫ e.inverse.map (e.functor.map bot)) ≫ e.unitInv.app D.sig =
          D.isTerminal.from (e.inverse.obj W) ≫ bot := by
        rw [Category.assoc, uInvNat e bot, ← Category.assoc]
        exact congrArg (· ≫ bot) (D.isTerminal.hom_ext _ _)
      exact hcomp.trans ((congrArg (· ≫ e.unitInv.app D.sig)
        ((congrArg e.inverse.map hi₀2).trans (e.inverse.map_comp tW (e.functor.map bot)))).trans
        step)
    have hj₁2 : e.inverse.map i₁ ≫ e.inverse.map snd ≫ e.unitInv.app D.sig =
        D.isTerminal.from (e.inverse.obj W) ≫ D.truth := by
      let tW : W ⟶ e.functor.obj D.term := D'.isTerminal.from W
      have hcomp : e.inverse.map i₁ ≫ e.inverse.map snd ≫ e.unitInv.app D.sig =
          e.inverse.map (i₁ ≫ snd) ≫ e.unitInv.app D.sig := by
        dsimp [D', mapDominance] at snd ⊢; rw [e.inverse.map_comp, Category.assoc]
      have step : (e.inverse.map tW ≫ e.inverse.map (e.functor.map D.truth)) ≫
          e.unitInv.app D.sig = D.isTerminal.from (e.inverse.obj W) ≫ D.truth := by
        rw [Category.assoc, uInvNat e D.truth, ← Category.assoc]
        exact congrArg (· ≫ D.truth) (D.isTerminal.hom_ext _ _)
      exact hcomp.trans ((congrArg (· ≫ e.unitInv.app D.sig)
        ((congrArg e.inverse.map hi₁2).trans
          (e.inverse.map_comp tW (e.functor.map D.truth)))).trans step)
    have ⟨hmon, hbij⟩ := hphoa (e.inverse.map fst) (e.inverse.map snd ≫ e.unitInv.app D.sig)
      (e.inverse.map i₀) (e.inverse.map i₁) hlim'
      (by rw [← e.inverse.map_comp, hi₀1, e.inverse.map_id]) hj₀2
      (by rw [← e.inverse.map_comp, hi₁1, e.inverse.map_id]) hj₁2
    have toBack : ∀ {A : E'} (k : A ⟶ e.functor.obj D.sig),
        e.counitInv.app A ≫ e.functor.map (e.inverse.map k ≫ e.unitInv.app D.sig) = k :=
      fun k => cInv_f_uInv e k
    refine ⟨fun g => ?_, fun p q hpq => ?_⟩
    · refine (impLe_iff_unmap e D (i₀ ≫ g) (i₁ ≫ g)).mpr ?_
      have e0 : e.inverse.map (i₀ ≫ g) ≫ e.unitInv.app D.sig =
          e.inverse.map i₀ ≫ e.inverse.map g ≫ e.unitInv.app D.sig := by
        dsimp [mapDominance] at g ⊢; rw [e.inverse.map_comp, Category.assoc]
      have e1 : e.inverse.map (i₁ ≫ g) ≫ e.unitInv.app D.sig =
          e.inverse.map i₁ ≫ e.inverse.map g ≫ e.unitInv.app D.sig := by
        dsimp [mapDominance] at g ⊢; rw [e.inverse.map_comp, Category.assoc]
      intro U₁ V₁ m u n vt hm hn
      exact hmon (e.inverse.map g ≫ e.unitInv.app D.sig) m u n vt (e0 ▸ hm) (e1 ▸ hn)
    · have hpq' : D.ImpLe _ _ := (impLe_iff_unmap e D p q).mp hpq
      obtain ⟨g₀, ⟨hg₀1, hg₀2⟩, huniq⟩ := hbij _ _ hpq'
      refine ⟨e.counitInv.app WS ≫ e.functor.map g₀, ⟨?_, ?_⟩, fun g' ⟨h1, h2⟩ => ?_⟩
      · dsimp [mapDominance] at p ⊢
        rw [← Category.assoc, cInvNat e i₀, Category.assoc, ← e.functor.map_comp, hg₀1, toBack p]
      · dsimp [mapDominance] at q ⊢
        rw [← Category.assoc, cInvNat e i₁, Category.assoc, ← e.functor.map_comp, hg₀2, toBack q]
      · dsimp [mapDominance] at g' p q h1 h2 ⊢
        have heq : e.inverse.map g' ≫ e.unitInv.app D.sig = g₀ :=
          huniq _ ⟨by rw [← Category.assoc, ← e.inverse.map_comp, h1],
            by rw [← Category.assoc, ← e.inverse.map_comp, h2]⟩
        rw [← heq, toBack g']

noncomputable def mapPMC (e : E ≌ E') {D : Dominance E} (P : PartialMapClassifier D) :
    PartialMapClassifier (mapDominance e D) where
  lift := e.inverse ⋙ P.lift ⋙ e.functor
  eta :=
    { app := fun X => e.counitInv.app X ≫ e.functor.map (P.eta.app (e.inverse.obj X))
      naturality := fun {X Y} f => by
        dsimp
        have hn : e.inverse.map f ≫ P.eta.app (e.inverse.obj Y) =
            P.eta.app (e.inverse.obj X) ≫ P.lift.map (e.inverse.map f) :=
          P.eta.naturality (e.inverse.map f)
        rw [Category.assoc, ← e.functor.map_comp, ← hn, e.functor.map_comp,
          ← Category.assoc, cInvNat e f, Category.assoc] }
  eta_classified := fun X => by
    change IsClassifiedBy (e.functor.map D.truth)
      (e.counitInv.app X ≫ e.functor.map (P.eta.app (e.inverse.obj X)))
    rw [isClassifiedBy_iff_map e]
    rcases P.eta_classified (e.inverse.obj X) with ⟨chi, u, hp⟩
    have heq : e.inverse.map (e.counitInv.app X ≫ e.functor.map (P.eta.app (e.inverse.obj X))) =
        P.eta.app (e.inverse.obj X) ≫ e.unit.app _ := by
      rw [e.inverse.map_comp, g_cInv_u e, ← uNat e]
    rw [heq]
    exact ⟨e.unitInv.app _ ≫ chi, u,
      isPullback_iso_horiz (e.unitIso.app _) (Iso.refl _) rfl
        (by dsimp; rw [Category.comp_id, ← Category.assoc, u_uInv e, Category.id_comp])
        (Category.comp_id _) hp⟩
  eta_cartesian := fun {X Y} f => by
    dsimp
    have hp0 := (P.eta_cartesian (e.inverse.map f)).map e.functor
    have hp1 : IsPullback (e.functor.map (P.eta.app (e.inverse.obj X)))
        (e.functor.map (e.inverse.map f) ≫ e.counit.app Y)
        (e.functor.map (P.lift.map (e.inverse.map f)))
        (e.counitInv.app Y ≫ e.functor.map (P.eta.app (e.inverse.obj Y))) :=
      (isPullback_iso_horiz (e.counitIso.app Y) (Iso.refl _) rfl
        (by dsimp; rw [Category.comp_id, ← Category.assoc, c_cInv e, Category.id_comp])
        (Category.comp_id _) hp0.flip).flip
    have h3 : IsPullback
        (e.counitInv.app X ≫ e.functor.map (P.eta.app (e.inverse.obj X)))
        (e.counitInv.app X ≫ e.functor.map (e.inverse.map f) ≫ e.counit.app Y)
        (e.functor.map (P.lift.map (e.inverse.map f)))
        (e.counitInv.app Y ≫ e.functor.map (P.eta.app (e.inverse.obj Y))) :=
      by simpa only [Category.id_comp] using (IsPullback.of_vert_isIso (show CommSq
        (e.counitInv.app X ≫ e.functor.map (P.eta.app (e.inverse.obj X)))
        (e.counitInv.app X)
        (𝟙 (e.functor.obj (P.lift.obj (e.inverse.obj X))))
        (e.functor.map (P.eta.app (e.inverse.obj X))) from
        ⟨Category.comp_id _⟩)).paste_vert hp1
    have htop : e.counitInv.app X ≫ e.functor.map (e.inverse.map f) ≫ e.counit.app Y = f := by
      rw [← Category.assoc, ← cInvNat e f, Category.assoc, cInv_c e, Category.comp_id]
    rwa [htop] at h3
  classify_partial := fun {X Y U} m h hm => by
    have hm' : IsClassifiedBy D.truth (e.inverse.map m) := (isClassifiedBy_iff_map e).mp hm
    obtain ⟨k₀, hk₀, huniq⟩ := P.classify_partial (e.inverse.map m) (e.inverse.map h) hm'
    have mkBack : ∀ (k : Y ⟶ e.functor.obj (P.lift.obj (e.inverse.obj X))),
        IsPullback m h k (e.counitInv.app X ≫ e.functor.map (P.eta.app (e.inverse.obj X))) →
        IsPullback (e.inverse.map m) (e.inverse.map h)
          (e.inverse.map k ≫ e.unitInv.app (P.lift.obj (e.inverse.obj X)))
          (P.eta.app (e.inverse.obj X)) := fun k hk => by
      have hk1 := (hk.map e.inverse).flip
      refine (isPullback_iso_horiz
        (Iso.refl (e.inverse.obj X)) (e.unitIso.symm.app (P.lift.obj (e.inverse.obj X)))
        (Category.comp_id _) ?_ rfl hk1).flip
      dsimp
      rw [Category.id_comp, e.inverse.map_comp, Category.assoc, uInvNat e,
        ← Category.assoc, g_cInv_u e, u_uInv e, Category.id_comp]
    refine ⟨e.counitInv.app Y ≫ e.functor.map k₀, ?_, fun k hk => ?_⟩
    · have hp1 : IsPullback (e.functor.map (e.inverse.map m))
          (e.functor.map (e.inverse.map h) ≫ e.counit.app X)
          (e.functor.map k₀)
          (e.counitInv.app X ≫ e.functor.map (P.eta.app (e.inverse.obj X))) :=
        (isPullback_iso_horiz (e.counitIso.app X) (Iso.refl _) rfl
          (by dsimp; rw [Category.comp_id, ← Category.assoc, c_cInv e, Category.id_comp])
          (Category.comp_id _) (hk₀.map e.functor).flip).flip
      have hp2 := isPullback_counit_left e hp1
      have htop : e.counitInv.app U ≫ e.functor.map (e.inverse.map h) ≫ e.counit.app X = h := by
        rw [← Category.assoc, ← cInvNat e h, Category.assoc,
          cInv_c e, Category.comp_id]
      rwa [htop] at hp2
    · have hk' := huniq _ (mkBack k hk)
      apply e.inverse.map_injective
      apply (cancel_mono (e.unitInv.app (P.lift.obj (e.inverse.obj X)))).mp
      rw [hk', Functor.map_comp, Category.assoc, uInvNat e k₀, ← Category.assoc,
        g_cInv_u e, u_uInv e, Category.id_comp]

noncomputable def iterLiftConjIso (e : E ≌ E') (L : E ⥤ E) (init : E) :
    ∀ n : ℕ, iterLiftObj (e.inverse ⋙ L ⋙ e.functor) (e.functor.obj init) n ≅
      e.functor.obj (iterLiftObj L init n)
  | 0 => Iso.refl (e.functor.obj init)
  | n + 1 =>
      e.functor.mapIso (L.mapIso
        (e.inverse.mapIso (iterLiftConjIso e L init n) ≪≫ e.unitIso.symm.app _))

lemma iterLiftConjIso_step (e : E ≌ E') (L : E ⥤ E) {init : E} (hI : IsInitial init)
    (hI' : IsInitial (e.functor.obj init)) :
    ∀ n : ℕ, iterLiftStep (e.inverse ⋙ L ⋙ e.functor) hI' n ≫
        (iterLiftConjIso e L init (n + 1)).hom =
      (iterLiftConjIso e L init n).hom ≫ e.functor.map (iterLiftStep L hI n)
  | 0 => hI'.hom_ext _ _
  | n + 1 => by
      have ih := iterLiftConjIso_step e L hI hI' n
      let F := e.inverse ⋙ L ⋙ e.functor
      let jn := (iterLiftConjIso e L init n).hom
      let jn1 := (iterLiftConjIso e L init (n + 1)).hom
      let sn := iterLiftStep F hI' n
      let tn := iterLiftStep L hI n
      let un := e.unitInv.app (iterLiftObj L init n)
      let un1 := e.unitInv.app (iterLiftObj L init (n + 1))
      have hmid : (e.inverse.map sn ≫ e.inverse.map jn1) ≫ un1 = (e.inverse.map jn ≫ un) ≫ tn := by
        have hcomp : e.inverse.map sn ≫ e.inverse.map jn1 =
            e.inverse.map jn ≫ e.inverse.map (e.functor.map tn) :=
          (e.inverse.map_comp sn jn1).symm.trans
            ((congrArg e.inverse.map (ih : sn ≫ jn1 = jn ≫ e.functor.map tn)).trans
              (e.inverse.map_comp jn (e.functor.map tn)))
        rw [hcomp, Category.assoc, uInvNat e tn, ← Category.assoc]
      change e.functor.map (L.map (e.inverse.map sn)) ≫
          e.functor.map (L.map (e.inverse.map jn1 ≫ un1)) =
        e.functor.map (L.map (e.inverse.map jn ≫ un)) ≫ e.functor.map (L.map tn)
      rw [← e.functor.map_comp, ← e.functor.map_comp, ← L.map_comp, ← L.map_comp,
        ← Category.assoc, hmid]

lemma mapInternallyComplete (e : E ≌ E') {X Y A : E} {f : X ⟶ Y}
    (hC : IsInternallyComplete f A) :
    IsInternallyComplete (e.functor.map f) (e.functor.obj A) := by
  intro Z ZX ZY pX qX pY qY zf hX hY hzp hzq g
  obtain ⟨g₀, hg₀, huniq⟩ :=
    hC _ _ _ _ (e.inverse.map zf) (isLimit_unmap_binaryFan e hX) (isLimit_unmap_binaryFan e hY)
    (by rw [← e.inverse.map_comp, hzp])
    (by rw [← Category.assoc, ← e.inverse.map_comp, hzq, e.inverse.map_comp, Category.assoc,
      uInvNat e f, ← Category.assoc])
    (e.inverse.map g ≫ e.unitInv.app A)
  have toBack : ∀ {T : E'} (k : T ⟶ e.functor.obj A),
      e.counitInv.app T ≫ e.functor.map (e.inverse.map k ≫ e.unitInv.app A) = k :=
    fun k => cInv_f_uInv e k
  refine ⟨e.counitInv.app ZY ≫ e.functor.map g₀, ?_, fun g' hg' => ?_⟩
  · dsimp; rw [← Category.assoc, cInvNat e zf, Category.assoc, ← e.functor.map_comp,
      hg₀, toBack g]
  · have : e.inverse.map g' ≫ e.unitInv.app A = g₀ :=
      huniq _ (by dsimp at hg' ⊢; rw [← Category.assoc, ← e.inverse.map_comp, hg'])
    rw [← this, toBack g']

lemma isInternallyComplete_of_iso {X Y A B : E} {f : X ⟶ Y} (i : A ≅ B)
    (hA : IsInternallyComplete f A) : IsInternallyComplete f B := by
  intro Z ZX ZY pX qX pY qY zf hX hY hzp hzq g
  obtain ⟨g₀, hg₀, huniq⟩ := hA pX qX pY qY zf hX hY hzp hzq (g ≫ i.inv)
  refine ⟨g₀ ≫ i.hom, by dsimp; rw [← Category.assoc, hg₀, Category.assoc, i.inv_hom_id,
    Category.comp_id], fun g' hg' => ?_⟩
  have := huniq (g' ≫ i.inv) (by dsimp at hg' ⊢; rw [← Category.assoc, hg'])
  rw [← this, Category.assoc, i.inv_hom_id, Category.comp_id]

noncomputable def mapSDTStructure (e : E ≌ E') (S : SDTStructure E) : SDTStructure E' := by
  let D' := mapDominance e S.dom
  let P' := mapPMC e S.pmc
  let L := S.pmc.lift
  let L' : E' ⥤ E' := e.inverse ⋙ L ⋙ e.functor
  let hI' : IsInitial (e.functor.obj S.init) := S.isInitial.isInitialObj e.functor
  let ω' : Endofunctor.Algebra L' :=
    { a := e.functor.obj S.omegaAlg.a
      str := e.functor.map (L.map (e.unitInv.app S.omegaAlg.a) ≫ S.omegaAlg.str) }
  have hωInit : IsInitial ω' :=
    IsInitial.ofUniqueHom
      (fun B =>
        { f := e.functor.map (S.omegaAlg_isInitial.to
            { a := e.inverse.obj B.a
              str := e.unit.app (L.obj (e.inverse.obj B.a)) ≫ e.inverse.map B.str }).f ≫
              e.counit.app B.a
          h := by
            let B₀ : Endofunctor.Algebra L :=
              { a := e.inverse.obj B.a
                str := e.unit.app (L.obj (e.inverse.obj B.a)) ≫ e.inverse.map B.str }
            let m₀ := S.omegaAlg_isInitial.to B₀
            have hm : S.omegaAlg.str ≫ m₀.f =
                L.map m₀.f ≫ e.unit.app (L.obj (e.inverse.obj B.a)) ≫ e.inverse.map B.str :=
                  m₀.h.symm
            have h1 : e.unitInv.app S.omegaAlg.a ≫ m₀.f =
                e.inverse.map (e.functor.map m₀.f ≫ e.counit.app B.a) := by
              rw [Functor.map_comp, g_c_uInv e, uInvNat e m₀.f]
            have hmid : e.functor.map S.omegaAlg.str ≫ e.functor.map m₀.f ≫ e.counit.app B.a =
                e.functor.map (L.map m₀.f) ≫ B.str := by
              calc e.functor.map S.omegaAlg.str ≫ e.functor.map m₀.f ≫ e.counit.app B.a
                  = e.functor.map (S.omegaAlg.str ≫ m₀.f) ≫ e.counit.app B.a := by
                    rw [e.functor.map_comp, Category.assoc]
                _ = e.functor.map (L.map m₀.f ≫ e.unit.app (L.obj (e.inverse.obj B.a)) ≫
                      e.inverse.map B.str) ≫ e.counit.app B.a := by rw [hm]
                _ = e.functor.map (L.map m₀.f) ≫
                      (e.functor.map (e.unit.app (L.obj (e.inverse.obj B.a))) ≫
                        e.counit.app (e.functor.obj (L.obj (e.inverse.obj B.a)))) ≫ B.str := by
                    let uB := e.unit.app (L.obj (e.inverse.obj B.a))
                    calc e.functor.map (L.map m₀.f ≫ uB ≫ e.inverse.map B.str) ≫ e.counit.app B.a
                        = e.functor.map (L.map m₀.f) ≫ e.functor.map uB ≫
                            (e.functor.map (e.inverse.map B.str) ≫ e.counit.app B.a) := by
                          rw [e.functor.map_comp, e.functor.map_comp, Category.assoc,
                            Category.assoc]
                      _ = e.functor.map (L.map m₀.f) ≫
                            (e.functor.map uB ≫
                              e.counit.app (e.functor.obj (L.obj (e.inverse.obj B.a)))) ≫
                            B.str := by
                          rw [cNat e B.str, ← Category.assoc (e.functor.map uB)]; rfl
                _ = e.functor.map (L.map m₀.f) ≫ B.str := by
                    rw [f_u_c e, Category.id_comp]
            change e.functor.map (L.map (e.inverse.map (e.functor.map m₀.f ≫ e.counit.app B.a))) ≫
                B.str =
              e.functor.map (L.map (e.unitInv.app S.omegaAlg.a) ≫ S.omegaAlg.str) ≫
                (e.functor.map m₀.f ≫ e.counit.app B.a)
            rw [← h1, L.map_comp, e.functor.map_comp, Category.assoc, ← hmid,
              e.functor.map_comp, Category.assoc] })
      (fun B m => by
        apply Endofunctor.Algebra.Hom.ext
        let B₀ : Endofunctor.Algebra L :=
          { a := e.inverse.obj B.a
            str := e.unit.app (L.obj (e.inverse.obj B.a)) ≫ e.inverse.map B.str }
        let m' : S.omegaAlg ⟶ B₀ :=
          { f := e.unit.app S.omegaAlg.a ≫ e.inverse.map m.f
            h := by
              dsimp [B₀]
              have hm : e.functor.map (L.map (e.unitInv.app S.omegaAlg.a) ≫ S.omegaAlg.str) ≫ m.f =
                  e.functor.map (L.map (e.inverse.map m.f)) ≫ B.str := m.h.symm
              have hL' : e.unit.app (L.obj (e.inverse.obj (e.functor.obj S.omegaAlg.a))) ≫
                  e.inverse.map (e.functor.map (L.map (e.unitInv.app S.omegaAlg.a) ≫
                    S.omegaAlg.str) ≫ m.f) =
                  L.map (e.unitInv.app S.omegaAlg.a) ≫ S.omegaAlg.str ≫
                    e.unit.app S.omegaAlg.a ≫ e.inverse.map m.f := by
                rw [e.inverse.map_comp, ← Category.assoc, ← uNat e, Category.assoc,
                  Category.assoc]
              have hR' : e.unit.app (L.obj (e.inverse.obj (e.functor.obj S.omegaAlg.a))) ≫
                  e.inverse.map (e.functor.map (L.map (e.inverse.map m.f)) ≫ B.str) =
                  L.map (e.inverse.map m.f) ≫ e.unit.app (L.obj (e.inverse.obj B.a)) ≫
                    e.inverse.map B.str := by
                rw [e.inverse.map_comp, ← Category.assoc, ← uNat e, Category.assoc]
              have hm' : L.map (e.unitInv.app S.omegaAlg.a) ≫ S.omegaAlg.str ≫
                    e.unit.app S.omegaAlg.a ≫ e.inverse.map m.f =
                  L.map (e.inverse.map m.f) ≫ e.unit.app (L.obj (e.inverse.obj B.a)) ≫
                    e.inverse.map B.str :=
                hL'.symm.trans ((congrArg (fun k => e.unit.app _ ≫ e.inverse.map k) hm).trans hR')
              have hm2 := congrArg (L.map (e.unit.app S.omegaAlg.a) ≫ ·) hm'
              dsimp at hm2
              have hll : L.map (e.unit.app S.omegaAlg.a) ≫ L.map (e.unitInv.app S.omegaAlg.a) =
                  𝟙 (L.obj S.omegaAlg.a) := by
                rw [← L.map_comp, u_uInv e]; exact L.map_id S.omegaAlg.a
              have hrr : L.map (e.unit.app S.omegaAlg.a) ≫ L.map (e.inverse.map m.f) =
                  L.map (e.unit.app S.omegaAlg.a ≫ e.inverse.map m.f) := (L.map_comp _ _).symm
              calc L.map (e.unit.app S.omegaAlg.a ≫ e.inverse.map m.f) ≫
                    e.unit.app (L.obj (e.inverse.obj B.a)) ≫ e.inverse.map B.str
                  = L.map (e.unit.app S.omegaAlg.a) ≫ L.map (e.inverse.map m.f) ≫
                      e.unit.app (L.obj (e.inverse.obj B.a)) ≫ e.inverse.map B.str := by
                    rw [← hrr, Category.assoc]
                _ = (L.map (e.unit.app S.omegaAlg.a) ≫ L.map (e.unitInv.app S.omegaAlg.a)) ≫
                      S.omegaAlg.str ≫ e.unit.app S.omegaAlg.a ≫ e.inverse.map m.f := by
                    rw [Category.assoc, hm2]
                _ = S.omegaAlg.str ≫ e.unit.app S.omegaAlg.a ≫ e.inverse.map m.f := by
                    rw [hll]; exact Category.id_comp _ }
        have heq : m'.f = (S.omegaAlg_isInitial.to B₀).f :=
          congrArg Endofunctor.Algebra.Hom.f (S.omegaAlg_isInitial.hom_ext m' _)
        refine Eq.trans ?_ (congrArg (fun k => e.functor.map k ≫ e.counit.app B.a) heq)
        symm
        change e.functor.map (e.unit.app S.omegaAlg.a ≫ e.inverse.map m.f) ≫
          e.counit.app B.a = m.f
        rw [e.functor.map_comp, Category.assoc, cNat e m.f, ← Category.assoc, f_u_c e]
        exact Category.id_comp m.f)
  have hincl : ∀ n : ℕ, iterLiftIncl L' hI' ω' n =
      (iterLiftConjIso e L S.init n).hom ≫
        e.functor.map (iterLiftIncl L S.isInitial S.omegaAlg n) := by
    intro n
    induction n with
    | zero =>
        exact hI'.hom_ext _ _
    | succ n ih =>
        let jn := (iterLiftConjIso e L S.init n).hom
        let kn := iterLiftIncl L S.isInitial S.omegaAlg n
        let un := e.unitInv.app (iterLiftObj L S.init n)
        change e.functor.map (L.map (e.inverse.map (iterLiftIncl L' hI' ω' n))) ≫
            e.functor.map (L.map (e.unitInv.app S.omegaAlg.a) ≫ S.omegaAlg.str) =
          e.functor.map (L.map (e.inverse.map jn ≫ un)) ≫ e.functor.map (L.map kn ≫ S.omegaAlg.str)
        rw [show iterLiftIncl L' hI' ω' n = jn ≫ e.functor.map kn from ih,
          ← e.functor.map_comp, ← e.functor.map_comp, ← Category.assoc, ← Category.assoc,
          ← L.map_comp, ← L.map_comp]
        refine congrArg (fun t => e.functor.map (L.map t ≫ S.omegaAlg.str)) ?_
        rw [e.inverse.map_comp, Category.assoc, uInvNat e kn, ← Category.assoc]
  have hωInd : IsInductiveChain L' hI' ω' := by
    intro X f hf
    let f₀ : ∀ n : ℕ, iterLiftObj L S.init n ⟶ e.inverse.obj X := fun n =>
      e.unit.app _ ≫ e.inverse.map ((iterLiftConjIso e L S.init n).inv ≫ f n)
    have hf₀ : ∀ n : ℕ, iterLiftStep L S.isInitial n ≫ f₀ (n + 1) = f₀ n := fun n => by
      let sn := iterLiftStep L S.isInitial n
      let gn1 := (iterLiftConjIso e L S.init (n + 1)).inv ≫ f (n + 1)
      change sn ≫ e.unit.app (iterLiftObj L S.init (n + 1)) ≫ e.inverse.map gn1 =
        e.unit.app (iterLiftObj L S.init n) ≫
          e.inverse.map ((iterLiftConjIso e L S.init n).inv ≫ f n)
      rw [← Category.assoc, uNat e sn, Category.assoc, ← e.inverse.map_comp]
      refine congrArg (fun k => e.unit.app _ ≫ e.inverse.map k) ?_
      have hstep : e.functor.map (iterLiftStep L S.isInitial n) ≫
          (iterLiftConjIso e L S.init (n + 1)).inv =
          (iterLiftConjIso e L S.init n).inv ≫ iterLiftStep L' hI' n := by
        rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp]
        exact (iterLiftConjIso_step e L S.isInitial hI' n).symm
      rw [← Category.assoc, hstep, Category.assoc, hf n]
    obtain ⟨u₀, hu₀, huniq⟩ := S.omegaAlg_inductive f₀ hf₀
    refine ⟨e.functor.map u₀ ≫ e.counit.app X, fun n => ?_, fun u hu => ?_⟩
    · change iterLiftIncl L' hI' ω' n ≫ e.functor.map u₀ ≫ e.counit.app X = f n
      let gn := (iterLiftConjIso e L S.init n).inv ≫ f n
      rw [hincl n, Category.assoc, ← Category.assoc (e.functor.map _), ← e.functor.map_comp,
        hu₀ n]
      change (iterLiftConjIso e L S.init n).hom ≫
        e.functor.map (e.unit.app (iterLiftObj L S.init n) ≫ e.inverse.map gn) ≫
          e.counit.app X = f n
      have hid : e.functor.map (e.unit.app (iterLiftObj L S.init n) ≫ e.inverse.map gn) ≫
          e.counit.app X = gn := by
        rw [e.functor.map_comp, Category.assoc, cNat e gn, ← Category.assoc, f_u_c e]
        exact Category.id_comp gn
      rw [hid]
      exact (iterLiftConjIso e L S.init n).hom_inv_id_assoc (f n)
    · have : e.unit.app S.omegaAlg.a ≫ e.inverse.map u = u₀ :=
        huniq _ (fun n => by
          let kn := iterLiftIncl L S.isInitial S.omegaAlg n
          change kn ≫ e.unit.app S.omegaAlg.a ≫ e.inverse.map u =
            e.unit.app (iterLiftObj L S.init n) ≫
              e.inverse.map ((iterLiftConjIso e L S.init n).inv ≫ f n)
          rw [← Category.assoc, uNat e kn, Category.assoc, ← e.inverse.map_comp]
          refine congrArg (fun k => e.unit.app _ ≫ e.inverse.map k) ?_
          have hun : iterLiftIncl L' hI' ω' n ≫ u = f n := hu n
          rw [← hun, hincl n, Category.assoc]
          exact ((iterLiftConjIso e L S.init n).inv_hom_id_assoc _).symm)
      rw [← this, e.functor.map_comp, Category.assoc, cNat e u, ← Category.assoc,
        f_u_c e, Category.id_comp]
  let ωbar' : Endofunctor.Coalgebra L' :=
    { V := e.functor.obj S.omegaBar.V
      str := e.functor.map (S.omegaBar.str ≫ L.map (e.unit.app S.omegaBar.V)) }
  have hωbarTerm : IsTerminal ωbar' :=
    IsTerminal.ofUniqueHom
      (fun B =>
        { f := e.counitInv.app B.V ≫ e.functor.map (S.omegaBar_isTerminal.from
            { V := e.inverse.obj B.V
              str := e.inverse.map B.str ≫ e.unitInv.app (L.obj (e.inverse.obj B.V)) }).f
          h := by
            let B₀ : Endofunctor.Coalgebra L :=
              { V := e.inverse.obj B.V
                str := e.inverse.map B.str ≫ e.unitInv.app (L.obj (e.inverse.obj B.V)) }
            let m₀ := S.omegaBar_isTerminal.from B₀
            have hm : (e.inverse.map B.str ≫ e.unitInv.app (L.obj (e.inverse.obj B.V))) ≫
                L.map m₀.f = m₀.f ≫ S.omegaBar.str := m₀.h
            have h1 : m₀.f ≫ e.unit.app S.omegaBar.V =
                e.inverse.map (e.counitInv.app B.V ≫ e.functor.map m₀.f) := by
              rw [Functor.map_comp, g_cInv_u e, ← uNat e m₀.f]
            change B.str ≫ e.functor.map (L.map (e.inverse.map (e.counitInv.app B.V ≫
                e.functor.map m₀.f))) =
              (e.counitInv.app B.V ≫ e.functor.map m₀.f) ≫
                e.functor.map (S.omegaBar.str ≫ L.map (e.unit.app S.omegaBar.V))
            symm
            have hstep : m₀.f ≫ S.omegaBar.str ≫ L.map (e.unit.app S.omegaBar.V) =
                (e.inverse.map B.str ≫ e.unitInv.app (L.obj (e.inverse.obj B.V))) ≫
                  L.map (e.inverse.map (e.counitInv.app B.V ≫ e.functor.map m₀.f)) := by
              calc m₀.f ≫ S.omegaBar.str ≫ L.map (e.unit.app S.omegaBar.V)
                  = (m₀.f ≫ S.omegaBar.str) ≫ L.map (e.unit.app S.omegaBar.V) :=
                    (Category.assoc _ _ _).symm
                _ = (e.inverse.map B.str ≫ e.unitInv.app (L.obj (e.inverse.obj B.V))) ≫
                      (L.map m₀.f ≫ L.map (e.unit.app S.omegaBar.V)) := by
                    rw [← hm, Category.assoc]
                _ = _ := by rw [← L.map_comp, h1]
            calc (e.counitInv.app B.V ≫ e.functor.map m₀.f) ≫
                  e.functor.map (S.omegaBar.str ≫ L.map (e.unit.app S.omegaBar.V))
                = e.counitInv.app B.V ≫
                    e.functor.map (m₀.f ≫ S.omegaBar.str ≫ L.map (e.unit.app S.omegaBar.V)) := by
                  rw [Category.assoc, ← e.functor.map_comp]
              _ = (e.counitInv.app B.V ≫
                    e.functor.map (e.inverse.map B.str ≫
                      e.unitInv.app (L.obj (e.inverse.obj B.V)))) ≫
                    e.functor.map (L.map (e.inverse.map
                      (e.counitInv.app B.V ≫ e.functor.map m₀.f))) := by
                  rw [hstep, e.functor.map_comp, ← Category.assoc]
              _ = _ := by rw [cInv_f_uInv e B.str] })
      (fun B m => by
        apply Endofunctor.Coalgebra.Hom.ext
        let B₀ : Endofunctor.Coalgebra L :=
          { V := e.inverse.obj B.V
            str := e.inverse.map B.str ≫ e.unitInv.app (L.obj (e.inverse.obj B.V)) }
        let m' : B₀ ⟶ S.omegaBar :=
          { f := e.inverse.map m.f ≫ e.unitInv.app S.omegaBar.V
            h := by
              dsimp [B₀]
              have hm : B.str ≫ e.functor.map (L.map (e.inverse.map m.f)) =
                  m.f ≫ e.functor.map (S.omegaBar.str ≫ L.map (e.unit.app S.omegaBar.V)) := m.h
              let uW := e.unitInv.app (L.obj (e.inverse.obj (e.functor.obj S.omegaBar.V)))
              have hm' := congrArg (fun k =>
                (e.inverse.map k ≫ uW) ≫ L.map (e.unitInv.app S.omegaBar.V)) hm
              dsimp at hm'
              have hL : (e.inverse.map (B.str ≫ e.functor.map (L.map (e.inverse.map m.f))) ≫
                    uW) ≫ L.map (e.unitInv.app S.omegaBar.V) =
                  (e.inverse.map B.str ≫ e.unitInv.app (L.obj (e.inverse.obj B.V))) ≫
                    L.map (e.inverse.map m.f ≫ e.unitInv.app S.omegaBar.V) := by
                dsimp [uW]
                rw [e.inverse.map_comp, Category.assoc (e.inverse.map B.str),
                  uInvNat e (L.map (e.inverse.map m.f)), L.map_comp]
                simp only [Category.assoc]
              have hR : (e.inverse.map (m.f ≫ e.functor.map (S.omegaBar.str ≫
                    L.map (e.unit.app S.omegaBar.V))) ≫ uW) ≫
                    L.map (e.unitInv.app S.omegaBar.V) =
                  (e.inverse.map m.f ≫ e.unitInv.app S.omegaBar.V) ≫ S.omegaBar.str := by
                dsimp [uW]
                rw [e.inverse.map_comp, Category.assoc (e.inverse.map m.f), uInvNat e,
                  Category.assoc, Category.assoc, Category.assoc, ← L.map_comp, u_uInv e,
                  L.map_id, Category.comp_id, ← Category.assoc]
              exact hL.symm.trans (hm'.trans hR) }
        have heq : m'.f = (S.omegaBar_isTerminal.from B₀).f :=
          congrArg Endofunctor.Coalgebra.Hom.f (S.omegaBar_isTerminal.hom_ext m' _)
        exact (cInv_f_uInv e m.f).symm.trans
          (congrArg (fun k => e.counitInv.app B.V ≫ e.functor.map k) heq))
  exact
    { dom := D'
      hasFiniteJoins := mapDominance_hasFiniteJoins e S.hasFiniteJoins
      phoa := mapDominance_phoa e S.phoa
      pmc := P'
      init := e.functor.obj S.init
      isInitial := hI'
      omegaAlg := ω'
      omegaAlg_isInitial := hωInit
      omegaAlg_inductive := hωInd
      omegaBar := ωbar'
      omegaBar_isTerminal := hωbarTerm
      iota := e.functor.map S.iota
      iota_comm := by
        dsimp [ω', ωbar', L', P', mapPMC]
        rw [← e.functor.map_comp, ← e.functor.map_comp]
        refine congrArg e.functor.map ?_
        have hic : S.omegaAlg.str ≫ S.iota ≫ S.omegaBar.str = L.map S.iota := S.iota_comm
        have hstep : S.omegaAlg.str ≫ S.iota ≫ S.omegaBar.str ≫ L.map (e.unit.app S.omegaBar.V) =
            L.map (S.iota ≫ e.unit.app S.omegaBar.V) := by
          rw [← Category.assoc S.iota, ← Category.assoc S.omegaAlg.str, hic, L.map_comp]
        rw [Category.assoc, hstep, ← L.map_comp, uNat e S.iota, ← Category.assoc,
          uInv_u e, Category.id_comp]
      sig_complete := mapInternallyComplete e S.sig_complete
      sig_predomain := isInternallyComplete_of_iso
        (e.functor.mapIso (L.mapIso (e.unitIso.app S.dom.sig)))
        (mapInternallyComplete e S.sig_predomain) }

end EquivTransport

/-! ### Section 2: Grothendieck construction and Grothendieck topos structure on internal
  presheaves -/

section GrothendieckConstruction

variable {S : Type u} [SmallCategory S] (J : GrothendieckTopology S)
variable (C : InternalCategory (Sheaf J (Type u)))

lemma sheaf_isPullback_eval {P X Y Z : Sheaf J (Type u)}
    {f : P ⟶ X} {g : P ⟶ Y} {h : X ⟶ Z} {k : Y ⟶ Z}
    (hp : IsPullback f g h k) (U : Sᵒᵖ) :
    IsPullback (f.hom.app U) (g.hom.app U) (h.hom.app U) (k.hom.app U) :=
  (hp.map (sheafToPresheaf J (Type u))).map ((evaluation Sᵒᵖ (Type u)).obj U)

lemma sheafHom_congr {X Y : Sheaf J (Type u)} {f g : X ⟶ Y} (h : f = g)
    (U : Sᵒᵖ) (x : X.obj.obj U) : f.hom.app U x = g.hom.app U x :=
  ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h) U) x

private lemma map_id_eval {T : Type u} [SmallCategory T] (F : Tᵒᵖ ⥤ Type u)
    (U : T) (x : F.obj (op U)) : F.map (𝟙 U).op x = x := by
  rw [op_id, F.map_id]; rfl

lemma map_comp_eval {T : Type u} [SmallCategory T] (F : Tᵒᵖ ⥤ Type u)
    {W V U : T} (σ : W ⟶ V) (ρ : V ⟶ U) (x : F.obj (op U)) :
    F.map (σ ≫ ρ).op x = F.map σ.op (F.map ρ.op x) := by
  rw [op_comp, F.map_comp]; rfl

lemma isSheaf_ext {T : Type u} [SmallCategory T] {K : GrothendieckTopology T}
    {F : Tᵒᵖ ⥤ Type u} (hF : Presieve.IsSheaf K F) {U : T} (R : Sieve U) (hR : R ∈ K U)
    (a b : F.obj (op U))
    (h : ∀ ⦃V : T⦄ (ρ : V ⟶ U), R ρ → F.map ρ.op a = F.map ρ.op b) : a = b :=
  (hF R hR (fun _ ρ _ => F.map ρ.op b)
    (fun _ _ _ _ _ _ _ _ _ hc => by
      rw [← map_comp_eval, ← map_comp_eval, hc])).unique
    (fun _ ρ hρ => h ρ hρ) (fun _ _ _ => rfl)

lemma sheaf_type_pullback_exists {P X Y Z : Sheaf J (Type u)}
    {f : P ⟶ X} {g : P ⟶ Y} {h : X ⟶ Z} {k : Y ⟶ Z}
    (hp : IsPullback f g h k) (U : Sᵒᵖ) (x : X.obj.obj U) (y : Y.obj.obj U)
    (hxy : h.hom.app U x = k.hom.app U y) :
    ∃! p : P.obj.obj U, f.hom.app U p = x ∧ g.hom.app U p = y := by
  have hpU := sheaf_isPullback_eval J hp U
  let a : PUnit.{u + 1} ⟶ X.obj.obj U := TypeCat.ofHom (fun _ => x)
  let b : PUnit.{u + 1} ⟶ Y.obj.obj U := TypeCat.ofHom (fun _ => y)
  have hab : a ≫ h.hom.app U = b ≫ k.hom.app U := by ext; exact hxy
  refine ⟨hpU.lift a b hab PUnit.unit,
    ⟨ConcreteCategory.congr_hom (hpU.lift_fst a b hab) PUnit.unit,
      ConcreteCategory.congr_hom (hpU.lift_snd a b hab) PUnit.unit⟩,
    fun p ⟨h1, h2⟩ => ?_⟩
  have heq : TypeCat.ofHom (fun _ : PUnit.{u + 1} => p) = hpU.lift a b hab :=
    hpU.hom_ext
      (ConcreteCategory.hom_ext _ _ fun _ =>
        h1.trans (ConcreteCategory.congr_hom (hpU.lift_fst a b hab) PUnit.unit).symm)
      (ConcreteCategory.hom_ext _ _ fun _ =>
        h2.trans (ConcreteCategory.congr_hom (hpU.lift_snd a b hab) PUnit.unit).symm)
  exact ConcreteCategory.congr_hom heq PUnit.unit

private noncomputable def yonedaSheafLift {X : Sheaf J (Type u)} (U : S)
    (x : X.obj.obj (op U)) : (presheafToSheaf J (Type u)).obj (yoneda.obj U) ⟶ X :=
  ((sheafificationAdjunction J (Type u)).homEquiv (yoneda.obj U) X).symm (yonedaEquiv.symm x)

private lemma yonedaSheafLift_eval {X : Sheaf J (Type u)} (U : S)
    (x : X.obj.obj (op U)) :
    (yonedaSheafLift J U x).hom.app (op U)
      (((sheafificationAdjunction J (Type u)).unit.app (yoneda.obj U)).app (op U) (𝟙 U)) = x := by
  let adj := sheafificationAdjunction J (Type u)
  have h1 : adj.unit.app (yoneda.obj U) ≫
      (sheafToPresheaf J (Type u)).map (yonedaSheafLift J U x) =
      yonedaEquiv.symm x :=
    (adj.homEquiv (yoneda.obj U) X).apply_symm_apply (yonedaEquiv.symm x)
  have h2 := ConcreteCategory.congr_hom (NatTrans.congr_app h1 (op U)) (𝟙 U)
  exact h2.trans (yonedaEquiv.apply_symm_apply x)

private lemma yonedaSheafLift_comp {X Y : Sheaf J (Type u)} (U : S)
    (x : X.obj.obj (op U)) (φ : X ⟶ Y) :
    yonedaSheafLift J U x ≫ φ = yonedaSheafLift J U (φ.hom.app (op U) x) := by
  dsimp [yonedaSheafLift]
  apply ((sheafificationAdjunction J (Type u)).homEquiv (yoneda.obj U) Y).injective
  rw [Adjunction.homEquiv_naturality_right, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  apply yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  change (yonedaEquiv.symm x ≫ φ.hom).app (op U) (𝟙 U) = φ.hom.app (op U) x
  exact congrArg (φ.hom.app (op U)) (Equiv.apply_symm_apply yonedaEquiv x)

private noncomputable def icPair (U : Sᵒᵖ) (g f : C.mor.obj.obj U)
    (h : C.tgt.hom.app U g = C.src.hom.app U f) : C.compObj.obj.obj U :=
  (sheaf_type_pullback_exists J C.isPullback U g f h).choose

private lemma icPair_fst (U : Sᵒᵖ) (g f : C.mor.obj.obj U)
    (h : C.tgt.hom.app U g = C.src.hom.app U f) :
    C.fst.hom.app U (icPair J C U g f h) = g :=
  (sheaf_type_pullback_exists J C.isPullback U g f h).choose_spec.1.1

private lemma icPair_snd (U : Sᵒᵖ) (g f : C.mor.obj.obj U)
    (h : C.tgt.hom.app U g = C.src.hom.app U f) :
    C.snd.hom.app U (icPair J C U g f h) = f :=
  (sheaf_type_pullback_exists J C.isPullback U g f h).choose_spec.1.2

private lemma icPair_map {U V : Sᵒᵖ} (ρ : U ⟶ V) (g f : C.mor.obj.obj U)
    (h : C.tgt.hom.app U g = C.src.hom.app U f)
    (h' : C.tgt.hom.app V (C.mor.obj.map ρ g) = C.src.hom.app V (C.mor.obj.map ρ f)) :
    C.compObj.obj.map ρ (icPair J C U g f h) =
      icPair J C V (C.mor.obj.map ρ g) (C.mor.obj.map ρ f) h' := by
  exact (sheaf_type_pullback_exists J C.isPullback V _ _ h').unique
    ⟨(ConcreteCategory.congr_hom (C.fst.hom.naturality ρ) (icPair J C U g f h)).trans
        (congrArg (C.mor.obj.map ρ) (icPair_fst J C U g f h)),
      (ConcreteCategory.congr_hom (C.snd.hom.naturality ρ) (icPair J C U g f h)).trans
        (congrArg (C.mor.obj.map ρ) (icPair_snd J C U g f h))⟩
    (sheaf_type_pullback_exists J C.isPullback V _ _ h').choose_spec.1

private noncomputable def icComp (U : Sᵒᵖ) (g f : C.mor.obj.obj U)
    (h : C.tgt.hom.app U g = C.src.hom.app U f) : C.mor.obj.obj U :=
  C.comp.hom.app U (icPair J C U g f h)

private lemma icComp_src (U : Sᵒᵖ) (g f : C.mor.obj.obj U)
    (h : C.tgt.hom.app U g = C.src.hom.app U f) :
    C.src.hom.app U (icComp J C U g f h) = C.src.hom.app U g := by
  dsimp [icComp]
  exact (sheafHom_congr J C.comp_src U (icPair J C U g f h)).trans
    (congrArg (C.src.hom.app U) (icPair_fst J C U g f h))

private lemma icComp_tgt (U : Sᵒᵖ) (g f : C.mor.obj.obj U)
    (h : C.tgt.hom.app U g = C.src.hom.app U f) :
    C.tgt.hom.app U (icComp J C U g f h) = C.tgt.hom.app U f := by
  dsimp [icComp]
  exact (sheafHom_congr J C.comp_tgt U (icPair J C U g f h)).trans
    (congrArg (C.tgt.hom.app U) (icPair_snd J C U g f h))

private lemma icComp_map {U V : Sᵒᵖ} (ρ : U ⟶ V) (g f : C.mor.obj.obj U)
    (h : C.tgt.hom.app U g = C.src.hom.app U f)
    (h' : C.tgt.hom.app V (C.mor.obj.map ρ g) = C.src.hom.app V (C.mor.obj.map ρ f)) :
    C.mor.obj.map ρ (icComp J C U g f h) =
      icComp J C V (C.mor.obj.map ρ g) (C.mor.obj.map ρ f) h' := by
  dsimp [icComp]
  exact (ConcreteCategory.congr_hom (C.comp.hom.naturality ρ) (icPair J C U g f h)).symm.trans
    (congrArg (C.comp.hom.app V) (icPair_map J C ρ g f h h'))

private lemma icId_src (U : Sᵒᵖ) (c : C.obj.obj.obj U) :
    C.src.hom.app U (C.idMor.hom.app U c) = c :=
  sheafHom_congr J C.id_src U c

private lemma icId_tgt (U : Sᵒᵖ) (c : C.obj.obj.obj U) :
    C.tgt.hom.app U (C.idMor.hom.app U c) = c :=
  sheafHom_congr J C.id_tgt U c

private lemma icComp_id_left (U : S) (f : C.mor.obj.obj (op U)) :
    icComp J C (op U) (C.idMor.hom.app (op U) (C.src.hom.app (op U) f)) f
      (icId_tgt J C (op U) _) = f := by
  let p := icPair J C (op U) (C.idMor.hom.app (op U) (C.src.hom.app (op U) f)) f
    (icId_tgt J C (op U) _)
  have key := C.id_comp (yonedaSheafLift J U f) (yonedaSheafLift J U p)
    (by rw [yonedaSheafLift_comp, icPair_fst, ← Category.assoc, yonedaSheafLift_comp,
      yonedaSheafLift_comp])
    (by rw [yonedaSheafLift_comp, icPair_snd])
  rw [yonedaSheafLift_comp] at key
  have h1 := yonedaSheafLift_eval J U (C.comp.hom.app (op U) p)
  have h2 := yonedaSheafLift_eval J U f
  rw [key] at h1
  exact h1.symm.trans h2

private lemma icComp_id_right (U : S) (f : C.mor.obj.obj (op U)) :
    icComp J C (op U) f (C.idMor.hom.app (op U) (C.tgt.hom.app (op U) f))
      (icId_src J C (op U) _).symm = f := by
  let p := icPair J C (op U) f (C.idMor.hom.app (op U) (C.tgt.hom.app (op U) f))
    (icId_src J C (op U) _).symm
  have key := C.comp_id (yonedaSheafLift J U f) (yonedaSheafLift J U p)
    (by rw [yonedaSheafLift_comp, icPair_fst])
    (by rw [yonedaSheafLift_comp, icPair_snd, ← Category.assoc, yonedaSheafLift_comp,
      yonedaSheafLift_comp])
  rw [yonedaSheafLift_comp] at key
  have h1 := yonedaSheafLift_eval J U (C.comp.hom.app (op U) p)
  have h2 := yonedaSheafLift_eval J U f
  rw [key] at h1
  exact h1.symm.trans h2

private lemma icComp_assoc (U : S) (h g f : C.mor.obj.obj (op U))
    (hhg : C.tgt.hom.app (op U) h = C.src.hom.app (op U) g)
    (hgf : C.tgt.hom.app (op U) g = C.src.hom.app (op U) f) :
    icComp J C (op U) (icComp J C (op U) h g hhg) f ((icComp_tgt J C _ _ _ _).trans hgf) =
      icComp J C (op U) h (icComp J C (op U) g f hgf) (hhg.trans (icComp_src J C _ _ _ _).symm) :=
        by
  let phg := icPair J C (op U) h g hhg
  let pgf := icPair J C (op U) g f hgf
  let phg_f := icPair J C (op U) (icComp J C (op U) h g hhg) f
    ((icComp_tgt J C _ _ _ _).trans hgf)
  let ph_gf := icPair J C (op U) h (icComp J C (op U) g f hgf)
    (hhg.trans (icComp_src J C _ _ _ _).symm)
  have key := C.assoc (yonedaSheafLift J U h) (yonedaSheafLift J U g) (yonedaSheafLift J U f)
    (yonedaSheafLift J U phg) (yonedaSheafLift J U pgf)
    (yonedaSheafLift J U phg_f) (yonedaSheafLift J U ph_gf)
    (by rw [yonedaSheafLift_comp, icPair_fst])
    (by rw [yonedaSheafLift_comp, icPair_snd])
    (by rw [yonedaSheafLift_comp, icPair_fst])
    (by rw [yonedaSheafLift_comp, icPair_snd])
    (by rw [yonedaSheafLift_comp, icPair_fst, yonedaSheafLift_comp]; rfl)
    (by rw [yonedaSheafLift_comp, icPair_snd])
    (by rw [yonedaSheafLift_comp, icPair_fst])
    (by rw [yonedaSheafLift_comp, icPair_snd, yonedaSheafLift_comp]; rfl)
  rw [yonedaSheafLift_comp, yonedaSheafLift_comp] at key
  have h1 := yonedaSheafLift_eval J U (C.comp.hom.app (op U) phg_f)
  have h2 := yonedaSheafLift_eval J U (C.comp.hom.app (op U) ph_gf)
  rw [key] at h1
  exact h1.symm.trans h2

private lemma icComp_congr (U : Sᵒᵖ) {g₁ g₂ f₁ f₂ : C.mor.obj.obj U}
    (hg : g₁ = g₂) (hf : f₁ = f₂)
    (h₁ : C.tgt.hom.app U g₁ = C.src.hom.app U f₁)
    (h₂ : C.tgt.hom.app U g₂ = C.src.hom.app U f₂) :
    icComp J C U g₁ f₁ h₁ = icComp J C U g₂ f₂ h₂ := by
  subst hg; subst hf; rfl

/-- Objects of the small Grothendieck site `∫_S C` associated to an internal category `C` in
`Sheaf J (Type u)`. -/
structure GrothSite : Type u where
  base : S
  fiber : C.obj.obj.obj (op base)

/-- Morphisms `(V, c') ⟶ (U, c)` in `∫_S C`: a base map `ρ : V ⟶ U` and `f ∈ C₁(V)` from `c'`
to `c|_ρ`. -/
structure GrothHom (A B : GrothSite J C) : Type u where
  base : A.base ⟶ B.base
  mor : C.mor.obj.obj (op A.base)
  src_eq : C.src.hom.app (op A.base) mor = A.fiber
  tgt_eq : C.tgt.hom.app (op A.base) mor = C.obj.obj.map base.op B.fiber

private lemma GrothHom_ext {A B : GrothSite J C} {α β : GrothHom J C A B}
    (hb : α.base = β.base) (hm : α.mor = β.mor) : α = β := by
  cases α; cases β; cases hb; cases hm; rfl

noncomputable instance instSmallCategoryGrothSite : SmallCategory (GrothSite J C) where
  Hom := GrothHom J C
  id A :=
    { base := 𝟙 A.base
      mor := C.idMor.hom.app (op A.base) A.fiber
      src_eq := icId_src J C (op A.base) A.fiber
      tgt_eq := (icId_tgt J C (op A.base) A.fiber).trans
        (map_id_eval C.obj.obj A.base A.fiber).symm }
  comp {X Y Z} α β :=
    { base := α.base ≫ β.base
      mor := icComp J C (op X.base) α.mor (C.mor.obj.map α.base.op β.mor) (by
        have h := ConcreteCategory.congr_hom (C.src.hom.naturality α.base.op) β.mor
        dsimp at h
        rw [α.tgt_eq, h, β.src_eq])
      src_eq := (icComp_src J C _ _ _ _).trans α.src_eq
      tgt_eq := by
        rw [icComp_tgt]
        have h := ConcreteCategory.congr_hom (C.tgt.hom.naturality α.base.op) β.mor
        dsimp at h
        rw [h, β.tgt_eq, op_comp, C.obj.obj.map_comp]
        rfl }
  id_comp {X Y} α := GrothHom_ext J C (Category.id_comp α.base) (by
    exact (icComp_congr J C (op X.base) (congrArg (C.idMor.hom.app (op X.base)) α.src_eq.symm)
      (map_id_eval C.mor.obj X.base α.mor) _ (icId_tgt J C (op X.base) _)).trans
      (icComp_id_left J C X.base α.mor))
  comp_id {X Y} α := GrothHom_ext J C (Category.comp_id α.base) (by
    have hm : C.mor.obj.map α.base.op (C.idMor.hom.app (op Y.base) Y.fiber) =
        C.idMor.hom.app (op X.base) (C.tgt.hom.app (op X.base) α.mor) :=
      (ConcreteCategory.congr_hom (C.idMor.hom.naturality α.base.op) Y.fiber).symm.trans
        (congrArg (C.idMor.hom.app (op X.base)) α.tgt_eq.symm)
    exact (icComp_congr J C (op X.base) rfl hm _ (icId_src J C (op X.base) _).symm).trans
      (icComp_id_right J C X.base α.mor))
  assoc {W X Y Z} α β γ := GrothHom_ext J C (Category.assoc α.base β.base γ.base) (by
    dsimp
    have hmap := icComp_map J C α.base.op β.mor (C.mor.obj.map β.base.op γ.mor)
      (by
        have h := ConcreteCategory.congr_hom (C.src.hom.naturality β.base.op) γ.mor
        dsimp at h; rw [β.tgt_eq, h, γ.src_eq])
      (by
        have ht := ConcreteCategory.congr_hom (C.tgt.hom.naturality α.base.op) β.mor
        have hs :=
            ConcreteCategory.congr_hom (C.src.hom.naturality α.base.op) (C.mor.obj.map β.base.op
              γ.mor)
        have hs2 := ConcreteCategory.congr_hom (C.src.hom.naturality β.base.op) γ.mor
        dsimp at ht hs hs2
        rw [ht, hs, hs2, β.tgt_eq, γ.src_eq, ← Functor.map_comp_apply])
    have hc : C.mor.obj.map (α.base ≫ β.base).op γ.mor =
        C.mor.obj.map α.base.op (C.mor.obj.map β.base.op γ.mor) := by
      rw [op_comp, C.mor.obj.map_comp]; rfl
    have h1 := icComp_assoc J C W.base α.mor (C.mor.obj.map α.base.op β.mor)
      (C.mor.obj.map α.base.op (C.mor.obj.map β.base.op γ.mor))
      (by
        have h := ConcreteCategory.congr_hom (C.src.hom.naturality α.base.op) β.mor
        dsimp at h; rw [α.tgt_eq, h, β.src_eq])
      (by
        have ht := ConcreteCategory.congr_hom (C.tgt.hom.naturality α.base.op) β.mor
        have hs :=
            ConcreteCategory.congr_hom (C.src.hom.naturality α.base.op) (C.mor.obj.map β.base.op
              γ.mor)
        have hs2 := ConcreteCategory.congr_hom (C.src.hom.naturality β.base.op) γ.mor
        dsimp at ht hs hs2
        rw [ht, hs, hs2, β.tgt_eq, γ.src_eq, ← Functor.map_comp_apply])
    exact (icComp_congr J C (op W.base) rfl hc _ _).trans
      (h1.trans (icComp_congr J C (op W.base) rfl hmap.symm _ _)))

private noncomputable def cartLift {A : GrothSite J C} {V : S} (ρ : V ⟶ A.base) :
    (⟨V, C.obj.obj.map ρ.op A.fiber⟩ : GrothSite J C) ⟶ A where
  base := ρ
  mor := C.idMor.hom.app (op V) (C.obj.obj.map ρ.op A.fiber)
  src_eq := icId_src J C (op V) _
  tgt_eq := icId_tgt J C (op V) _

private noncomputable def vertHom {U : S} {c' c : C.obj.obj.obj (op U)}
    (f : C.mor.obj.obj (op U)) (hs : C.src.hom.app (op U) f = c')
    (ht : C.tgt.hom.app (op U) f = c) :
    (⟨U, c'⟩ : GrothSite J C) ⟶ ⟨U, c⟩ where
  base := 𝟙 U
  mor := f
  src_eq := hs
  tgt_eq := ht.trans (map_id_eval C.obj.obj U c).symm

private noncomputable def eqFiberIso (U : S) {c₁ c₂ : C.obj.obj.obj (op U)} (h : c₁ = c₂) :
    (⟨U, c₁⟩ : GrothSite J C) ≅ ⟨U, c₂⟩ :=
  eqToIso (congrArg (GrothSite.mk U) h)

private lemma eqFiberIso_hom_base (U : S) {c₁ c₂ : C.obj.obj.obj (op U)} (h : c₁ = c₂) :
    (eqFiberIso J C U h).hom.base = 𝟙 U := by
  subst h; rfl

private lemma eqFiberIso_hom_mor (U : S) {c₁ c₂ : C.obj.obj.obj (op U)} (h : c₁ = c₂) :
    (eqFiberIso J C U h).hom.mor = C.idMor.hom.app (op U) c₁ := by
  subst h; rfl

private lemma cartLift_comp_fac {A : GrothSite J C} {W V : S} (σ : W ⟶ V) (ρ : V ⟶ A.base) :
    cartLift J C (σ ≫ ρ) =
      (eqFiberIso J C W (map_comp_eval C.obj.obj σ ρ A.fiber)).hom ≫
        cartLift J C (A := ⟨V, C.obj.obj.map ρ.op A.fiber⟩) σ ≫ cartLift J C ρ := by
  have hc := map_comp_eval C.obj.obj σ ρ A.fiber
  have heq : cartLift J C (A := ⟨V, C.obj.obj.map ρ.op A.fiber⟩) σ ≫ cartLift J C ρ =
      (eqFiberIso J C W hc.symm).hom ≫ cartLift J C (σ ≫ ρ) :=
    GrothHom_ext J C (by
      change σ ≫ ρ = (eqFiberIso J C W hc.symm).hom.base ≫ (σ ≫ ρ)
      rw [eqFiberIso_hom_base, Category.id_comp]) (by
      let c2 := C.obj.obj.map σ.op (C.obj.obj.map ρ.op A.fiber)
      have hm1 : C.mor.obj.map σ.op (C.idMor.hom.app (op V) (C.obj.obj.map ρ.op A.fiber)) =
          C.idMor.hom.app (op W) c2 :=
        (ConcreteCategory.congr_hom (C.idMor.hom.naturality σ.op)
          (C.obj.obj.map ρ.op A.fiber)).symm
      have hlhs : (cartLift J C (A := ⟨V, C.obj.obj.map ρ.op A.fiber⟩) σ ≫ cartLift J C ρ).mor =
          C.idMor.hom.app (op W) c2 :=
        (icComp_congr J C (op W)
          (congrArg (C.idMor.hom.app (op W)) (icId_src J C (op W) c2).symm) hm1 _
          (icId_tgt J C (op W) _)).trans (icComp_id_left J C W _)
      have hm2 : C.mor.obj.map ((eqFiberIso J C W hc.symm).hom.base).op
            (C.idMor.hom.app (op W) (C.obj.obj.map (σ ≫ ρ).op A.fiber)) =
          C.idMor.hom.app (op W) c2 := by
        rw [eqFiberIso_hom_base, map_id_eval, hc]
      have hrhs : ((eqFiberIso J C W hc.symm).hom ≫ cartLift J C (σ ≫ ρ)).mor =
          C.idMor.hom.app (op W) c2 :=
        (icComp_congr J C (op W)
          ((eqFiberIso_hom_mor J C W hc.symm).trans
            (congrArg (C.idMor.hom.app (op W)) (icId_src J C (op W) c2).symm))
          hm2 _ (icId_tgt J C (op W) _)).trans (icComp_id_left J C W _)
      exact hlhs.trans hrhs.symm)
  rw [heq, ← Category.assoc]
  have hid : (eqFiberIso J C W hc).hom ≫ (eqFiberIso J C W hc.symm).hom = 𝟙 _ := by
    simp [eqFiberIso]
  rw [hid, Category.id_comp]

private noncomputable def baseSieve {A : GrothSite J C} (R : Sieve A) : Sieve A.base where
  arrows V ρ := R (cartLift J C ρ)
  downward_closed {V W} ρ hρ σ := by
    rw [cartLift_comp_fac J C σ ρ, ← Category.assoc]
    exact R.downward_closed hρ _

private lemma hom_eq_vert_comp_cart {A B : GrothSite J C} (α : A ⟶ B) :
    α = vertHom J C α.mor α.src_eq α.tgt_eq ≫ cartLift J C α.base :=
  GrothHom_ext J C (Category.id_comp α.base).symm (by
    symm
    have hm : C.mor.obj.map (𝟙 A.base).op
        (C.idMor.hom.app (op A.base) (C.obj.obj.map α.base.op B.fiber)) =
        C.idMor.hom.app (op A.base) (C.tgt.hom.app (op A.base) α.mor) :=
      (map_id_eval C.mor.obj A.base _).trans (congrArg (C.idMor.hom.app (op A.base)) α.tgt_eq.symm)
    exact (icComp_congr J C (op A.base) rfl hm _ (icId_src J C (op A.base) _).symm).trans
      (icComp_id_right J C A.base α.mor))

private lemma cart_comp_hom {A B : GrothSite J C} (α : A ⟶ B) {W : S} (σ : W ⟶ A.base) :
    cartLift J C σ ≫ α =
      vertHom J C (C.mor.obj.map σ.op α.mor)
        ((ConcreteCategory.congr_hom (C.src.hom.naturality σ.op) α.mor).trans
          (congrArg (C.obj.obj.map σ.op) α.src_eq))
        ((ConcreteCategory.congr_hom (C.tgt.hom.naturality σ.op) α.mor).trans
          ((congrArg (C.obj.obj.map σ.op) α.tgt_eq).trans
            (map_comp_eval C.obj.obj σ α.base B.fiber).symm)) ≫
      cartLift J C (σ ≫ α.base) := by
  rw [hom_eq_vert_comp_cart J C (cartLift J C σ ≫ α)]
  refine congrArg (· ≫ cartLift J C (σ ≫ α.base)) (GrothHom_ext J C rfl ?_)
  have hs : C.src.hom.app (op W) (C.mor.obj.map σ.op α.mor) =
      C.obj.obj.map σ.op A.fiber :=
    (ConcreteCategory.congr_hom (C.src.hom.naturality σ.op) α.mor).trans
      (congrArg (C.obj.obj.map σ.op) α.src_eq)
  exact (icComp_congr J C (op W) (congrArg (C.idMor.hom.app (op W)) hs.symm) rfl _
    (icId_tgt J C (op W) _)).trans (icComp_id_left J C W _)

/-- The induced Grothendieck topology on `∫_S C`. -/
noncomputable def grothTopology : GrothendieckTopology (GrothSite J C) where
  sieves A := {R | baseSieve J C R ∈ J A.base}
  top_mem' A := by
    change baseSieve J C ⊤ ∈ J A.base
    have : baseSieve J C (⊤ : Sieve A) = ⊤ := by ext V ρ; simp [baseSieve]
    rw [this]; exact J.top_mem A.base
  pullback_stable' {A B} R α hR := by
    change baseSieve J C (R.pullback α) ∈ J B.base
    refine J.superset_covering ?_ (J.pullback_stable α.base hR)
    intro W σ hσ
    change R (cartLift J C σ ≫ α)
    rw [cart_comp_hom J C α σ]
    exact R.downward_closed hσ _
  transitive' {A} R hR T hT := by
    change baseSieve J C T ∈ J A.base
    exact J.transitive hR (baseSieve J C T) (fun V ρ hρ => by
      refine J.superset_covering ?_ (hT hρ)
      intro W σ hσ
      change T (cartLift J C (σ ≫ ρ))
      rw [cartLift_comp_fac J C σ ρ]
      exact T.downward_closed hσ _)

private noncomputable def ipAct (P : InternalPresheaf C) (U : Sᵒᵖ) (f : C.mor.obj.obj U)
    (x : P.carrier.obj.obj U) (h : C.tgt.hom.app U f = P.proj.hom.app U x) :
    P.carrier.obj.obj U :=
  P.act.hom.app U (sheaf_type_pullback_exists J P.isPullback U f x h).choose

private lemma ipAct_proj (P : InternalPresheaf C) (U : Sᵒᵖ) (f : C.mor.obj.obj U)
    (x : P.carrier.obj.obj U) (h : C.tgt.hom.app U f = P.proj.hom.app U x) :
    P.proj.hom.app U (ipAct J C P U f x h) = C.src.hom.app U f := by
  let q := (sheaf_type_pullback_exists J P.isPullback U f x h).choose
  have hq : P.actMor.hom.app U q = f :=
    (sheaf_type_pullback_exists J P.isPullback U f x h).choose_spec.1.1
  have hap := sheafHom_congr J P.act_proj U q
  exact hap.trans (congrArg (C.src.hom.app U) hq)

private lemma ipAct_map (P : InternalPresheaf C) {U V : Sᵒᵖ} (ρ : U ⟶ V)
    (f : C.mor.obj.obj U) (x : P.carrier.obj.obj U)
    (h : C.tgt.hom.app U f = P.proj.hom.app U x)
    (h' : C.tgt.hom.app V (C.mor.obj.map ρ f) = P.proj.hom.app V (P.carrier.obj.map ρ x)) :
    P.carrier.obj.map ρ (ipAct J C P U f x h) =
      ipAct J C P V (C.mor.obj.map ρ f) (P.carrier.obj.map ρ x) h' := by
  let q := (sheaf_type_pullback_exists J P.isPullback U f x h).choose
  have hq := (sheaf_type_pullback_exists J P.isPullback U f x h).choose_spec.1
  refine (ConcreteCategory.congr_hom (P.act.hom.naturality ρ) q).symm.trans
    (congrArg (P.act.hom.app V) ?_)
  exact (sheaf_type_pullback_exists J P.isPullback V _ _ h').unique
    ⟨(ConcreteCategory.congr_hom (P.actMor.hom.naturality ρ) q).trans
        (congrArg (C.mor.obj.map ρ) hq.1),
      (ConcreteCategory.congr_hom (P.actVal.hom.naturality ρ) q).trans
        (congrArg (P.carrier.obj.map ρ) hq.2)⟩
    (sheaf_type_pullback_exists J P.isPullback V _ _ h').choose_spec.1

private lemma ipAct_id (P : InternalPresheaf C) (U : S) (x : P.carrier.obj.obj (op U)) :
    ipAct J C P (op U) (C.idMor.hom.app (op U) (P.proj.hom.app (op U) x)) x
      (icId_tgt J C (op U) _) = x := by
  let q := (sheaf_type_pullback_exists J P.isPullback (op U)
    (C.idMor.hom.app (op U) (P.proj.hom.app (op U) x)) x (icId_tgt J C (op U) _)).choose
  have hq := (sheaf_type_pullback_exists J P.isPullback (op U)
    (C.idMor.hom.app (op U) (P.proj.hom.app (op U) x)) x (icId_tgt J C (op U) _)).choose_spec.1
  have key := P.id_act (yonedaSheafLift J U x) (yonedaSheafLift J U q)
    (by rw [yonedaSheafLift_comp, hq.1, ← Category.assoc, yonedaSheafLift_comp,
      yonedaSheafLift_comp])
    (by rw [yonedaSheafLift_comp, hq.2])
  rw [yonedaSheafLift_comp] at key
  have h1 := yonedaSheafLift_eval J U (P.act.hom.app (op U) q)
  have h2 := yonedaSheafLift_eval J U x
  rw [key] at h1
  exact h1.symm.trans h2

private lemma ipAct_comp (P : InternalPresheaf C) (U : S) (g f : C.mor.obj.obj (op U))
    (x : P.carrier.obj.obj (op U))
    (hgf : C.tgt.hom.app (op U) g = C.src.hom.app (op U) f)
    (hfx : C.tgt.hom.app (op U) f = P.proj.hom.app (op U) x) :
    ipAct J C P (op U) (icComp J C (op U) g f hgf) x ((icComp_tgt J C _ _ _ _).trans hfx) =
      ipAct J C P (op U) g (ipAct J C P (op U) f x hfx)
        (hgf.trans (ipAct_proj J C P _ _ _ _).symm) := by
  let pgf := icPair J C (op U) g f hgf
  let qfx := (sheaf_type_pullback_exists J P.isPullback (op U) f x hfx).choose
  have hqfx := (sheaf_type_pullback_exists J P.isPullback (op U) f x hfx).choose_spec.1
  let qg_fx := (sheaf_type_pullback_exists J P.isPullback (op U) g (ipAct J C P (op U) f x hfx)
    (hgf.trans (ipAct_proj J C P _ _ _ _).symm)).choose
  have hqg_fx := (sheaf_type_pullback_exists J P.isPullback (op U) g (ipAct J C P (op U) f x hfx)
    (hgf.trans (ipAct_proj J C P _ _ _ _).symm)).choose_spec.1
  let qgf_x := (sheaf_type_pullback_exists J P.isPullback (op U) (icComp J C (op U) g f hgf) x
    ((icComp_tgt J C _ _ _ _).trans hfx)).choose
  have hqgf_x := (sheaf_type_pullback_exists J P.isPullback (op U) (icComp J C (op U) g f hgf) x
    ((icComp_tgt J C _ _ _ _).trans hfx)).choose_spec.1
  have key := P.comp_act (yonedaSheafLift J U g) (yonedaSheafLift J U f) (yonedaSheafLift J U x)
    (yonedaSheafLift J U pgf) (yonedaSheafLift J U qfx) (yonedaSheafLift J U qg_fx)
    (yonedaSheafLift J U qgf_x)
    (by rw [yonedaSheafLift_comp, icPair_fst])
    (by rw [yonedaSheafLift_comp, icPair_snd])
    (by rw [yonedaSheafLift_comp, hqfx.1])
    (by rw [yonedaSheafLift_comp, hqfx.2])
    (by rw [yonedaSheafLift_comp, hqg_fx.1])
    (by rw [yonedaSheafLift_comp, hqg_fx.2, yonedaSheafLift_comp]; rfl)
    (by rw [yonedaSheafLift_comp, hqgf_x.1, yonedaSheafLift_comp]; rfl)
    (by rw [yonedaSheafLift_comp, hqgf_x.2])
  rw [yonedaSheafLift_comp, yonedaSheafLift_comp] at key
  have h1 := yonedaSheafLift_eval J U (P.act.hom.app (op U) qgf_x)
  have h2 := yonedaSheafLift_eval J U (P.act.hom.app (op U) qg_fx)
  rw [key] at h1
  exact h1.symm.trans h2

private lemma ipHom_act {P Q : InternalPresheaf C} (φ : P ⟶ Q) (U : Sᵒᵖ)
    (f : C.mor.obj.obj U) (x : P.carrier.obj.obj U)
    (h : C.tgt.hom.app U f = P.proj.hom.app U x)
    (h' : C.tgt.hom.app U f = Q.proj.hom.app U (φ.hom.hom.app U x)) :
    φ.hom.hom.app U (ipAct J C P U f x h) = ipAct J C Q U f (φ.hom.hom.app U x) h' := by
  let hq : P.actMor ≫ C.tgt = (P.actVal ≫ φ.hom) ≫ Q.proj := by
    rw [Category.assoc, φ.hom_proj, P.isPullback.w]
  let qx : P.actObj ⟶ Q.actObj := Q.isPullback.lift P.actMor (P.actVal ≫ φ.hom) hq
  have hact := sheafHom_congr J
    (φ.hom_act qx (Q.isPullback.lift_fst _ _ hq) (Q.isPullback.lift_snd _ _ hq)) U
    (sheaf_type_pullback_exists J P.isPullback U f x h).choose
  have hspec := (sheaf_type_pullback_exists J P.isPullback U f x h).choose_spec.1
  refine hact.trans (congrArg (Q.act.hom.app U) ?_)
  exact (sheaf_type_pullback_exists J Q.isPullback U f (φ.hom.hom.app U x) h').unique
    ⟨(sheafHom_congr J (Q.isPullback.lift_fst _ _ hq) U _).trans hspec.1,
      (sheafHom_congr J (Q.isPullback.lift_snd _ _ hq) U _).trans
        (congrArg (φ.hom.hom.app U) hspec.2)⟩
    (sheaf_type_pullback_exists J Q.isPullback U f (φ.hom.hom.app U x) h').choose_spec.1

private lemma ipAct_congr (P : InternalPresheaf C) (U : Sᵒᵖ) {f₁ f₂ : C.mor.obj.obj U}
    {x₁ x₂ : P.carrier.obj.obj U} (hf : f₁ = f₂) (hx : x₁ = x₂)
    (h₁ : C.tgt.hom.app U f₁ = P.proj.hom.app U x₁)
    (h₂ : C.tgt.hom.app U f₂ = P.proj.hom.app U x₂) :
    ipAct J C P U f₁ x₁ h₁ = ipAct J C P U f₂ x₂ h₂ := by
  subst hf; subst hx; rfl

private def GrothFiber (P : InternalPresheaf C) (A : GrothSite J C) : Type u :=
  {x : P.carrier.obj.obj (op A.base) // P.proj.hom.app (op A.base) x = A.fiber}

private noncomputable def toGrothPresheaf (P : InternalPresheaf C) :
    (GrothSite J C)ᵒᵖ ⥤ Type u where
  obj A := GrothFiber J C P A.unop
  map {A B} α := TypeCat.ofHom fun x =>
    ⟨ipAct J C P (op B.unop.base) α.unop.mor (P.carrier.obj.map α.unop.base.op x.1) (by
      have h := ConcreteCategory.congr_hom (P.proj.hom.naturality α.unop.base.op) x.1
      dsimp at h; rw [α.unop.tgt_eq, h, x.2]),
     (ipAct_proj J C P _ _ _ _).trans α.unop.src_eq⟩
  map_id A := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
    ((ipAct_congr J C P (op A.unop.base)
      (congrArg (C.idMor.hom.app (op A.unop.base)) x.2.symm)
      (map_id_eval P.carrier.obj A.unop.base x.1)
      (by
        have h := ConcreteCategory.congr_hom (P.proj.hom.naturality (𝟙 A.unop.base).op) x.1
        exact ((icId_tgt J C (op A.unop.base) A.unop.fiber).trans
          (map_id_eval C.obj.obj A.unop.base A.unop.fiber).symm).trans
          ((congrArg (C.obj.obj.map (𝟙 A.unop.base).op) x.2.symm).trans h.symm))
      (icId_tgt J C (op A.unop.base) _)).trans (ipAct_id J C P A.unop.base x.1))
  map_comp {X Y Z} α β := ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
    dsimp
    have hcomp := ipAct_comp J C P Z.unop.base β.unop.mor
      (C.mor.obj.map β.unop.base.op α.unop.mor)
      (P.carrier.obj.map β.unop.base.op (P.carrier.obj.map α.unop.base.op x.1))
      (by
        have h := ConcreteCategory.congr_hom (C.src.hom.naturality β.unop.base.op) α.unop.mor
        dsimp at h; rw [β.unop.tgt_eq, h, α.unop.src_eq])
      (by
        have ht := ConcreteCategory.congr_hom (C.tgt.hom.naturality β.unop.base.op) α.unop.mor
        have hp := ConcreteCategory.congr_hom (P.proj.hom.naturality β.unop.base.op)
          (P.carrier.obj.map α.unop.base.op x.1)
        have hp2 := ConcreteCategory.congr_hom (P.proj.hom.naturality α.unop.base.op) x.1
        dsimp at ht hp hp2
        rw [ht, hp, hp2, α.unop.tgt_eq, x.2, ← Functor.map_comp_apply])
    have hmap := ipAct_map J C P β.unop.base.op α.unop.mor
      (P.carrier.obj.map α.unop.base.op x.1)
      (by
        have h := ConcreteCategory.congr_hom (P.proj.hom.naturality α.unop.base.op) x.1
        dsimp at h; rw [α.unop.tgt_eq, h, x.2])
      (by
        have ht := ConcreteCategory.congr_hom (C.tgt.hom.naturality β.unop.base.op) α.unop.mor
        have hp := ConcreteCategory.congr_hom (P.proj.hom.naturality β.unop.base.op)
          (P.carrier.obj.map α.unop.base.op x.1)
        have hp2 := ConcreteCategory.congr_hom (P.proj.hom.naturality α.unop.base.op) x.1
        dsimp at ht hp hp2
        rw [ht, hp, hp2, α.unop.tgt_eq, x.2, ← Functor.map_comp_apply])
    have h₁ : C.tgt.hom.app (op Z.unop.base) (β.unop ≫ α.unop).mor =
        P.proj.hom.app (op Z.unop.base) (P.carrier.obj.map (β.unop ≫ α.unop).base.op x.1) :=
      (β.unop ≫ α.unop).tgt_eq.trans
        ((congrArg (C.obj.obj.map (β.unop ≫ α.unop).base.op) x.2.symm).trans
          (ConcreteCategory.congr_hom (P.proj.hom.naturality (β.unop ≫ α.unop).base.op) x.1).symm)
    have h₂ : C.tgt.hom.app (op Z.unop.base) (β.unop ≫ α.unop).mor =
        P.proj.hom.app (op Z.unop.base)
          (P.carrier.obj.map β.unop.base.op (P.carrier.obj.map α.unop.base.op x.1)) :=
      h₁.trans (congrArg (P.proj.hom.app (op Z.unop.base))
        (map_comp_eval P.carrier.obj β.unop.base α.unop.base x.1))
    exact (ipAct_congr J C P (op Z.unop.base) rfl
      (map_comp_eval P.carrier.obj β.unop.base α.unop.base x.1) h₁ h₂).trans
      (hcomp.trans (ipAct_congr J C P (op Z.unop.base) rfl hmap.symm
        (by
          have h := ConcreteCategory.congr_hom (C.src.hom.naturality β.unop.base.op) α.unop.mor
          exact β.unop.tgt_eq.trans
            ((congrArg (C.obj.obj.map β.unop.base.op) α.unop.src_eq.symm).trans
              (h.symm.trans (ipAct_proj J C P _ _ _ _).symm)))
        (by
          have hαx : C.tgt.hom.app (op Y.unop.base) α.unop.mor =
              P.proj.hom.app (op Y.unop.base) (P.carrier.obj.map α.unop.base.op x.1) :=
            α.unop.tgt_eq.trans ((congrArg _ x.2.symm).trans
              (ConcreteCategory.congr_hom (P.proj.hom.naturality α.unop.base.op) x.1).symm)
          have h := ConcreteCategory.congr_hom (P.proj.hom.naturality β.unop.base.op)
            (ipAct J C P (op Y.unop.base) α.unop.mor (P.carrier.obj.map α.unop.base.op x.1) hαx)
          exact β.unop.tgt_eq.trans
            ((congrArg (C.obj.obj.map β.unop.base.op)
              (α.unop.src_eq.symm.trans (ipAct_proj J C P _ _ _ hαx).symm)).trans h.symm)))))

private lemma toGrothPresheaf_isSheaf' (P : InternalPresheaf C) :
    Presieve.IsSheaf (grothTopology J C) (toGrothPresheaf J C P) := by
  intro A R hR x hx
  have hP : Presieve.IsSheaf J P.carrier.obj :=
    (isSheaf_iff_isSheaf_of_type J P.carrier.obj).mp P.carrier.property
  have hC : Presieve.IsSheaf J C.obj.obj :=
    (isSheaf_iff_isSheaf_of_type J C.obj.obj).mp C.obj.property
  let S₀ : Sieve A.base := baseSieve J C R
  have hS₀ : S₀ ∈ J A.base := hR
  let y : S₀.arrows.FamilyOfElements P.carrier.obj :=
      fun V ρ hρ => Subtype.val (x (cartLift J C ρ) hρ)
  have cart_map : ∀ {B : GrothSite J C} {V : S} (ρ : V ⟶ B.base)
      (z : GrothFiber J C P B),
      Subtype.val ((toGrothPresheaf J C P).map (cartLift J C ρ).op z) =
        P.carrier.obj.map ρ.op z.1 :=
    fun {B V} ρ z => by
      have hz : P.proj.hom.app (op V) (P.carrier.obj.map ρ.op z.1) =
          C.obj.obj.map ρ.op B.fiber :=
        (ConcreteCategory.congr_hom (P.proj.hom.naturality ρ.op) z.1).trans
          (congrArg (C.obj.obj.map ρ.op) z.2)
      exact (ipAct_congr J C P (op V) (congrArg (C.idMor.hom.app (op V)) hz.symm) rfl
        ((icId_tgt J C (op V) _).trans hz.symm)
        (icId_tgt J C (op V) _)).trans (ipAct_id J C P V _)
  have eq_map : ∀ (U : S) {c₁ c₂ : C.obj.obj.obj (op U)} (hc : c₁ = c₂)
      (z : (toGrothPresheaf J C P).obj (op ⟨U, c₂⟩)),
      Subtype.val ((toGrothPresheaf J C P).map (eqFiberIso J C U hc).hom.op z) =
        Subtype.val z := by
    rintro U c _ rfl z
    have hid : (eqFiberIso J C U (rfl : c = c)).hom = 𝟙 (⟨U, c⟩ : GrothSite J C) := rfl
    rw [hid, op_id, (toGrothPresheaf J C P).map_id]; rfl
  have id_map : ∀ {B D : GrothSite J C} (g : D ⟶ B)
      (hg : g.mor = C.idMor.hom.app (op D.base) D.fiber) (z : GrothFiber J C P B),
      Subtype.val ((toGrothPresheaf J C P).map g.op z) = P.carrier.obj.map g.base.op z.1 := by
    intro B D g hg z
    have hgt : C.tgt.hom.app (op D.base) g.mor = D.fiber :=
      (congrArg (C.tgt.hom.app (op D.base)) hg).trans (icId_tgt J C (op D.base) D.fiber)
    have hz : P.proj.hom.app (op D.base) (P.carrier.obj.map g.base.op z.1) = D.fiber :=
      (ConcreteCategory.congr_hom (P.proj.hom.naturality g.base.op) z.1).trans
        ((congrArg (C.obj.obj.map g.base.op) z.2).trans (g.tgt_eq.symm.trans hgt))
    exact (ipAct_congr J C P (op D.base)
      (hg.trans (congrArg (C.idMor.hom.app (op D.base)) hz.symm)) rfl
      (hgt.trans hz.symm)
      (icId_tgt J C (op D.base) _)).trans (ipAct_id J C P D.base _)
  have hy : y.Compatible := by
    intro V₁ V₂ W σ₁ σ₂ ρ₁ ρ₂ hρ₁ hρ₂ hcomm
    let cW : C.obj.obj.obj (op W) := C.obj.obj.map (σ₁ ≫ ρ₁).op A.fiber
    have h1eq : cW = C.obj.obj.map σ₁.op (C.obj.obj.map ρ₁.op A.fiber) :=
      map_comp_eval C.obj.obj σ₁ ρ₁ A.fiber
    have h2eq : cW = C.obj.obj.map σ₂.op (C.obj.obj.map ρ₂.op A.fiber) := by
      change C.obj.obj.map (σ₁ ≫ ρ₁).op A.fiber = _
      rw [hcomm]; exact map_comp_eval C.obj.obj σ₂ ρ₂ A.fiber
    let f₁ : (⟨W, cW⟩ : GrothSite J C) ⟶ ⟨V₁, C.obj.obj.map ρ₁.op A.fiber⟩ :=
      { base := σ₁
        mor := C.idMor.hom.app (op W) cW
        src_eq := icId_src J C (op W) cW
        tgt_eq := (icId_tgt J C (op W) cW).trans h1eq }
    let f₂ : (⟨W, cW⟩ : GrothSite J C) ⟶ ⟨V₂, C.obj.obj.map ρ₂.op A.fiber⟩ :=
      { base := σ₂
        mor := C.idMor.hom.app (op W) cW
        src_eq := icId_src J C (op W) cW
        tgt_eq := (icId_tgt J C (op W) cW).trans h2eq }
    have hfcomm : f₁ ≫ cartLift J C ρ₁ = f₂ ≫ cartLift J C ρ₂ :=
      GrothHom_ext J C hcomm (by
        have m1 : (f₁ ≫ cartLift J C ρ₁).mor = C.idMor.hom.app (op W) cW :=
          (icComp_congr J C (op W)
            (congrArg (C.idMor.hom.app (op W)) (icId_src J C (op W) cW).symm)
            ((ConcreteCategory.congr_hom (C.idMor.hom.naturality σ₁.op) _).symm.trans
              (congrArg (C.idMor.hom.app (op W)) h1eq.symm)) _
            (icId_tgt J C (op W) _)).trans (icComp_id_left J C W (C.idMor.hom.app (op W) cW))
        have m2 : (f₂ ≫ cartLift J C ρ₂).mor = C.idMor.hom.app (op W) cW :=
          (icComp_congr J C (op W)
            (congrArg (C.idMor.hom.app (op W)) (icId_src J C (op W) cW).symm)
            ((ConcreteCategory.congr_hom (C.idMor.hom.naturality σ₂.op) _).symm.trans
              (congrArg (C.idMor.hom.app (op W)) h2eq.symm)) _
            (icId_tgt J C (op W) _)).trans (icComp_id_left J C W (C.idMor.hom.app (op W) cW))
        exact m1.trans m2.symm)
    exact (id_map f₁ rfl (x (cartLift J C ρ₁) hρ₁)).symm.trans
      ((congrArg Subtype.val (hx f₁ f₂ hρ₁ hρ₂ hfcomm)).trans
        (id_map f₂ rfl (x (cartLift J C ρ₂) hρ₂)))
  obtain ⟨z₀, hz₀, hzuniq⟩ := hP S₀ hS₀ y hy
  have hproj : P.proj.hom.app (op A.base) z₀ = A.fiber :=
    isSheaf_ext hC S₀ hS₀ _ _ fun V ρ hρ => by
      have hn := ConcreteCategory.congr_hom (P.proj.hom.naturality ρ.op) z₀
      exact hn.symm.trans ((congrArg (P.proj.hom.app (op V)) (hz₀ ρ hρ)).trans
        (Subtype.property (x (cartLift J C ρ) hρ)))
  refine ⟨⟨z₀, hproj⟩, ?_, ?_⟩
  · intro B α hα
    apply Subtype.ext
    have hpull : S₀.pullback α.base ∈ J B.base := J.pullback_stable α.base hS₀
    refine isSheaf_ext hP _ hpull _ _ fun W σ hσ => ?_
    have hσR : R (cartLift J C (σ ≫ α.base)) := hσ
    have hca := cart_comp_hom J C α σ
    let vh := vertHom J C (C.mor.obj.map σ.op α.mor)
      ((ConcreteCategory.congr_hom (C.src.hom.naturality σ.op) α.mor).trans
        (congrArg (C.obj.obj.map σ.op) α.src_eq))
      ((ConcreteCategory.congr_hom (C.tgt.hom.naturality σ.op) α.mor).trans
        ((congrArg (C.obj.obj.map σ.op) α.tgt_eq).trans
          (map_comp_eval C.obj.obj σ α.base A.fiber).symm))
    have hcomp_x := congrArg Subtype.val (hx (cartLift J C σ) vh hα hσR hca)
    have hcomp_x' : P.carrier.obj.map σ.op (Subtype.val (x α hα)) =
        Subtype.val ((toGrothPresheaf J C P).map vh.op (x (cartLift J C (σ ≫ α.base)) hσR)) :=
      (cart_map σ (x α hα)).symm.trans hcomp_x
    rw [hcomp_x']
    have hnat := congrArg Subtype.val
      (ConcreteCategory.congr_hom ((toGrothPresheaf J C P).map_comp α.op (cartLift J C σ).op) ⟨z₀,
        hproj⟩)
    dsimp [Functor.comp] at hnat
    have h1 : P.carrier.obj.map σ.op (Subtype.val ((toGrothPresheaf J C P).map α.op ⟨z₀, hproj⟩)) =
        Subtype.val ((toGrothPresheaf J C P).map (cartLift J C σ ≫ α).op ⟨z₀, hproj⟩) :=
      (cart_map σ ((toGrothPresheaf J C P).map α.op ⟨z₀, hproj⟩)).symm.trans hnat.symm
    have h1' : Subtype.val ((toGrothPresheaf J C P).map (cartLift J C σ ≫ α).op ⟨z₀, hproj⟩) =
        Subtype.val ((toGrothPresheaf J C P).map vh.op
          ((toGrothPresheaf J C P).map (cartLift J C (σ ≫ α.base)).op ⟨z₀, hproj⟩)) := by
      exact (congrArg (fun k => Subtype.val ((toGrothPresheaf J C P).map k.op ⟨z₀,
        hproj⟩)) hca).trans
        (congrArg Subtype.val (ConcreteCategory.congr_hom
          ((toGrothPresheaf J C P).map_comp (cartLift J C (σ ≫ α.base)).op vh.op) ⟨z₀, hproj⟩))
    rw [h1, h1']
    refine congrArg (fun t => Subtype.val ((toGrothPresheaf J C P).map vh.op t)) (Subtype.ext ?_)
    exact (cart_map (σ ≫ α.base) ⟨z₀, hproj⟩).trans (hz₀ (σ ≫ α.base) hσR)
  · intro z' hz'
    apply Subtype.ext
    exact hzuniq (Subtype.val z') (fun V ρ hρ => (cart_map ρ z').symm.trans
      (congrArg Subtype.val (hz' _ hρ)))

private noncomputable def fromGrothCarrier (F : Sheaf (grothTopology J C) (Type u)) :
    Sheaf J (Type u) where
  obj :=
    { obj := fun U => Σ c : C.obj.obj.obj U, F.obj.obj (op ⟨U.unop, c⟩)
      map := fun {U V} ρ => TypeCat.ofHom fun p =>
        ⟨C.obj.obj.map ρ p.1, F.obj.map (cartLift J C (A := ⟨U.unop, p.1⟩) ρ.unop).op p.2⟩
      map_id := fun U => ConcreteCategory.hom_ext _ _ fun ⟨c, s⟩ => by
        have hc : C.obj.obj.map (𝟙 U) c = c := ConcreteCategory.congr_hom (C.obj.obj.map_id U) c
        refine Sigma.ext hc ?_
        have : ∀ (c' : C.obj.obj.obj U) (hc' : c' = c)
            (α : (⟨U.unop, c'⟩ : GrothSite J C) ⟶ ⟨U.unop, c⟩),
            α.base = 𝟙 U.unop → α.mor = C.idMor.hom.app U c' →
            HEq (F.obj.map α.op s) s := by
          rintro c₁ rfl α hb hm
          have hα : α = 𝟙 (⟨U.unop, c₁⟩ : GrothSite J C) := GrothHom_ext J C hb hm
          rw [hα, op_id, F.obj.map_id]; rfl
        exact this _ hc _ rfl rfl
      map_comp := fun {U V W} ρ σ => ConcreteCategory.hom_ext _ _ fun ⟨c, s⟩ => by
        have hc : C.obj.obj.map (ρ ≫ σ) c = C.obj.obj.map σ (C.obj.obj.map ρ c) := by
          rw [C.obj.obj.map_comp]; rfl
        refine Sigma.ext hc ?_
        have hval : F.obj.map (cartLift J C (A := ⟨U.unop, c⟩) (σ.unop ≫ ρ.unop)).op s =
            F.obj.map (eqFiberIso J C W.unop
                (map_comp_eval C.obj.obj σ.unop ρ.unop c)).hom.op
              (F.obj.map (cartLift J C (A := ⟨V.unop, C.obj.obj.map ρ c⟩) σ.unop).op
                (F.obj.map (cartLift J C (A := ⟨U.unop, c⟩) ρ.unop).op s)) := by
          have := congrArg (fun k => F.obj.map k.op s)
            (cartLift_comp_fac J C (A := ⟨U.unop, c⟩) σ.unop ρ.unop)
          simpa only [op_comp, Functor.map_comp_apply] using this
        change HEq (F.obj.map (cartLift J C (A := ⟨U.unop, c⟩) (σ.unop ≫ ρ.unop)).op s) _
        rw [hval]
        have hcast : ∀ {c₁ c₂ : C.obj.obj.obj W} (h : c₁ = c₂)
            (t : F.obj.obj (op ⟨W.unop, c₂⟩)),
            HEq (F.obj.map (eqFiberIso J C W.unop h).hom.op t) t := by
          rintro c₁ _ rfl t
          change HEq (F.obj.map (𝟙 (op (⟨W.unop, c₁⟩ : GrothSite J C))) t) t
          rw [F.obj.map_id]; rfl
        exact hcast _ _ }
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro U R hR x hx
    have hC : Presieve.IsSheaf J C.obj.obj :=
      (isSheaf_iff_isSheaf_of_type J C.obj.obj).mp C.obj.property
    have hF : Presieve.IsSheaf (grothTopology J C) F.obj :=
      (isSheaf_iff_isSheaf_of_type _ F.obj).mp F.property
    obtain ⟨c₀, hc₀, hcuniq⟩ := hC R hR (fun V ρ hρ => (x ρ hρ).1)
      (fun V₁ V₂ W σ₁ σ₂ ρ₁ ρ₂ hρ₁ hρ₂ hcomm => congrArg Sigma.fst (hx σ₁ σ₂ hρ₁ hρ₂ hcomm))
    let A₀ : GrothSite J C := ⟨U, c₀⟩
    let R' : Sieve A₀ :=
      { arrows := fun B α => R α.base
        downward_closed := fun {B D} α hα β => R.downward_closed hα β.base }
    have hR' : R' ∈ (grothTopology J C) A₀ := hR
    let y : R'.arrows.FamilyOfElements F.obj := fun B α hα =>
      F.obj.map (vertHom J C α.mor α.src_eq (α.tgt_eq.trans (hc₀ α.base hα))).op
        (x α.base hα).2
    have hy : y.Compatible := by
      intro B₁ B₂ D β₁ β₂ α₁ α₂ hα₁ hα₂ hcomm
      have hbase : β₁.base ≫ α₁.base = β₂.base ≫ α₂.base := congrArg GrothHom.base hcomm
      have hmor : (β₁ ≫ α₁).mor = (β₂ ≫ α₂).mor := congrArg GrothHom.mor hcomm
      have hx_eq := hx β₁.base β₂.base hα₁ hα₂ hbase
      have step : ∀ (B : GrothSite J C) (β : D ⟶ B) (α : B ⟶ A₀) (hα : R α.base),
          F.obj.map β.op (y α hα) =
            F.obj.map (vertHom J C (β ≫ α).mor (β ≫ α).src_eq
              ((β ≫ α).tgt_eq.trans ((map_comp_eval C.obj.obj β.base α.base c₀).trans
                (congrArg (C.obj.obj.map β.base.op) (hc₀ α.base hα))))).op
              (F.obj.map (cartLift J C (A := ⟨B.base, (x α.base hα).1⟩) β.base).op
                (x α.base hα).2) := by
        intro B β α hα
        dsimp [y]
        rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp]
        have ht : C.tgt.hom.app (op D.base) (β ≫ α).mor =
            C.obj.obj.map β.base.op (x α.base hα).1 :=
          (β ≫ α).tgt_eq.trans ((map_comp_eval C.obj.obj β.base α.base c₀).trans
            (congrArg (C.obj.obj.map β.base.op) (hc₀ α.base hα)))
        refine congrArg (fun k : D ⟶ (⟨B.base, (x α.base hα).1⟩ : GrothSite J C) =>
          F.obj.map k.op (x α.base hα).2) (GrothHom_ext J C
          ((Category.comp_id β.base).trans (Category.id_comp β.base).symm) ?_)
        have hl : (β ≫ vertHom J C α.mor α.src_eq (α.tgt_eq.trans (hc₀ α.base hα))).mor =
            (β ≫ α).mor := rfl
        have hr : (vertHom J C (β ≫ α).mor (β ≫ α).src_eq ht ≫
              cartLift J C (A := ⟨B.base, (x α.base hα).1⟩) β.base).mor = (β ≫ α).mor :=
          (icComp_congr J C (op D.base) rfl
            ((map_id_eval C.mor.obj D.base _).trans
              (congrArg (C.idMor.hom.app (op D.base)) ht.symm)) _
            (icId_src J C (op D.base) _).symm).trans (icComp_id_right J C D.base (β ≫ α).mor)
        exact hl.trans hr.symm
      rw [step B₁ β₁ α₁ hα₁, step B₂ β₂ α₂ hα₂]
      have cast_step : ∀ (p₁ p₂ : Σ c : C.obj.obj.obj (op D.base), F.obj.obj (op ⟨D.base, c⟩))
          (hp : p₁ = p₂) (m₁ m₂ : C.mor.obj.obj (op D.base)) (hm : m₁ = m₂)
          (hs₁ : C.src.hom.app (op D.base) m₁ = D.fiber)
          (hs₂ : C.src.hom.app (op D.base) m₂ = D.fiber)
          (ht₁ : C.tgt.hom.app (op D.base) m₁ = p₁.1)
          (ht₂ : C.tgt.hom.app (op D.base) m₂ = p₂.1),
          F.obj.map (vertHom J C m₁ hs₁ ht₁).op p₁.2 =
            F.obj.map (vertHom J C m₂ hs₂ ht₂).op p₂.2 := by
        rintro ⟨c, s⟩ _ rfl m _ rfl _ _ _ _; rfl
      exact cast_step
        ⟨C.obj.obj.map β₁.base.op (x α₁.base hα₁).1,
          F.obj.map (cartLift J C (A :=
            ⟨B₁.base, (x α₁.base hα₁).1⟩) β₁.base).op (x α₁.base hα₁).2⟩
        ⟨C.obj.obj.map β₂.base.op (x α₂.base hα₂).1,
          F.obj.map (cartLift J C (A :=
            ⟨B₂.base, (x α₂.base hα₂).1⟩) β₂.base).op (x α₂.base hα₂).2⟩
        hx_eq (β₁ ≫ α₁).mor (β₂ ≫ α₂).mor hmor _ _ _ _
    obtain ⟨s₀, hs₀, hsuniq⟩ := hF R' hR' y hy
    refine ⟨⟨c₀, s₀⟩, fun V ρ hρ => ?_, fun ⟨c', s'⟩ hcs => ?_⟩
    · have h1 : C.obj.obj.map ρ.op c₀ = (x ρ hρ).1 := hc₀ ρ hρ
      have h2 := hs₀ (cartLift J C (A := A₀) ρ) hρ
      dsimp [y] at h2
      have : ∀ (c₁ c₂ : C.obj.obj.obj (op V)) (hc : c₁ = c₂)
          (t₁ : F.obj.obj (op ⟨V, c₁⟩)) (t₂ : F.obj.obj (op ⟨V, c₂⟩))
          (hs : C.src.hom.app (op V) (C.idMor.hom.app (op V) c₁) = c₁)
          (ht : C.tgt.hom.app (op V) (C.idMor.hom.app (op V) c₁) = c₂),
          t₁ = F.obj.map (vertHom J C (C.idMor.hom.app (op V) c₁) hs ht).op t₂ →
          (⟨c₁, t₁⟩ : Σ c : C.obj.obj.obj (op V), F.obj.obj (op ⟨V, c⟩)) = ⟨c₂, t₂⟩ := by
        rintro c _ rfl t₁ t₂ hs ht h
        have hv : vertHom J C (C.idMor.hom.app (op V) c) hs ht = 𝟙 (⟨V, c⟩ : GrothSite J C) :=
          GrothHom_ext J C rfl rfl
        rw [hv, op_id, F.obj.map_id] at h
        exact congrArg (Sigma.mk c) h
      exact this _ _ h1 _ _ _ _ h2
    · have hc' : c' = c₀ := hcuniq c' (fun V ρ hρ => congrArg Sigma.fst (hcs ρ hρ))
      subst hc'
      refine congrArg (Sigma.mk c') (hsuniq s' fun B α hα => ?_)
      have hαeq : F.obj.map α.op s' =
          F.obj.map (vertHom J C α.mor α.src_eq α.tgt_eq).op
            (F.obj.map (cartLift J C (A := A₀) α.base).op s') := by
        have := congrArg (fun k => F.obj.map k.op s') (hom_eq_vert_comp_cart J C α)
        simpa only [op_comp, Functor.map_comp_apply] using this
      rw [hαeq]
      have hρ := hcs α.base hα
      dsimp [y]
      have : ∀ (p₁ p₂ : Σ c : C.obj.obj.obj (op B.base), F.obj.obj (op ⟨B.base, c⟩))
          (hp : p₁ = p₂) (ht₁ : C.tgt.hom.app (op B.base) α.mor = p₁.1)
          (ht₂ : C.tgt.hom.app (op B.base) α.mor = p₂.1),
          F.obj.map (vertHom J C α.mor α.src_eq ht₁).op p₁.2 =
            F.obj.map (vertHom J C α.mor α.src_eq ht₂).op p₂.2 := by
        rintro ⟨c, t⟩ _ rfl _ _; rfl
      exact this ⟨C.obj.obj.map α.base.op c', F.obj.map (cartLift J C (A := A₀) α.base).op s'⟩
        (x α.base hα) hρ _ _

private noncomputable def fromGrothActPresheaf (F : Sheaf (grothTopology J C) (Type u)) :
    Sᵒᵖ ⥤ Type u :=
      { obj := fun U => Σ f : C.mor.obj.obj U, F.obj.obj (op ⟨U.unop, C.tgt.hom.app U f⟩)
        map := fun {U V} ρ => TypeCat.ofHom fun q =>
          ⟨C.mor.obj.map ρ q.1,
            F.obj.map (Quiver.Hom.op (show
              (⟨V.unop, C.tgt.hom.app V (C.mor.obj.map ρ q.1)⟩ : GrothSite J C) ⟶
                ⟨U.unop, C.tgt.hom.app U q.1⟩ from
              { base := ρ.unop
                mor := C.idMor.hom.app V (C.tgt.hom.app V (C.mor.obj.map ρ q.1))
                src_eq := icId_src J C V _
                tgt_eq := (icId_tgt J C V _).trans
                  (ConcreteCategory.congr_hom (C.tgt.hom.naturality ρ) q.1) })) q.2⟩
        map_id := fun U => ConcreteCategory.hom_ext _ _ fun ⟨f, s⟩ => by
          have hf : C.mor.obj.map (𝟙 U) f = f := ConcreteCategory.congr_hom (C.mor.obj.map_id U) f
          refine Sigma.ext hf ?_
          have : ∀ (f' : C.mor.obj.obj U) (hf' : f' = f)
              (α : (⟨U.unop, C.tgt.hom.app U f'⟩ : GrothSite J C) ⟶
                ⟨U.unop, C.tgt.hom.app U f⟩),
              α.base = 𝟙 U.unop → α.mor = C.idMor.hom.app U (C.tgt.hom.app U f') →
              HEq (F.obj.map α.op s) s := by
            rintro _ rfl α hb hm
            have hα : α = 𝟙 _ := GrothHom_ext J C hb hm
            rw [hα, op_id, F.obj.map_id]; rfl
          exact this _ hf _ rfl rfl
        map_comp := fun {U V W} ρ σ => ConcreteCategory.hom_ext _ _ fun ⟨f, s⟩ => by
          have hc : C.mor.obj.map (ρ ≫ σ) f = C.mor.obj.map σ (C.mor.obj.map ρ f) := by
            rw [C.mor.obj.map_comp]; rfl
          refine Sigma.ext hc ?_
          let β₁ : (⟨V.unop, C.tgt.hom.app V (C.mor.obj.map ρ f)⟩ : GrothSite J C) ⟶
              ⟨U.unop, C.tgt.hom.app U f⟩ :=
            { base := ρ.unop
              mor := C.idMor.hom.app V (C.tgt.hom.app V (C.mor.obj.map ρ f))
              src_eq := icId_src J C V _
              tgt_eq := (icId_tgt J C V _).trans
                (ConcreteCategory.congr_hom (C.tgt.hom.naturality ρ) f) }
          let β₂ : (⟨W.unop, C.tgt.hom.app W (C.mor.obj.map σ (C.mor.obj.map ρ f))⟩ :
              GrothSite J C) ⟶ ⟨V.unop, C.tgt.hom.app V (C.mor.obj.map ρ f)⟩ :=
            { base := σ.unop
              mor := C.idMor.hom.app W (C.tgt.hom.app W (C.mor.obj.map σ (C.mor.obj.map ρ f)))
              src_eq := icId_src J C W _
              tgt_eq := (icId_tgt J C W _).trans
                (ConcreteCategory.congr_hom (C.tgt.hom.naturality σ) (C.mor.obj.map ρ f)) }
          have hrw : F.obj.map β₂.op (F.obj.map β₁.op s) = F.obj.map (β₂ ≫ β₁).op s := by
            rw [op_comp, Functor.map_comp_apply]
          change HEq _ (F.obj.map β₂.op (F.obj.map β₁.op s))
          rw [hrw]
          have hcast : ∀ (f₁ f₂ : C.mor.obj.obj W) (hf : f₁ = f₂)
              (α : (⟨W.unop, C.tgt.hom.app W f₁⟩ : GrothSite J C) ⟶
                ⟨U.unop, C.tgt.hom.app U f⟩)
              (β : (⟨W.unop, C.tgt.hom.app W f₂⟩ : GrothSite J C) ⟶
                ⟨U.unop, C.tgt.hom.app U f⟩),
              α.base = σ.unop ≫ ρ.unop → β.base = σ.unop ≫ ρ.unop →
              α.mor = C.idMor.hom.app W (C.tgt.hom.app W f₁) →
              β.mor = C.idMor.hom.app W (C.tgt.hom.app W f₂) →
              HEq (F.obj.map α.op s) (F.obj.map β.op s) := by
            rintro f₁ _ rfl α β hb₁ hb₂ hm₁ hm₂
            rw [GrothHom_ext J C (hb₁.trans hb₂.symm) (hm₁.trans hm₂.symm)]
          refine hcast _ _ hc _ _ rfl rfl rfl ?_
          let cW := C.tgt.hom.app W (C.mor.obj.map σ (C.mor.obj.map ρ f))
          have hm : C.mor.obj.map σ
              (C.idMor.hom.app V (C.tgt.hom.app V (C.mor.obj.map ρ f))) =
              C.idMor.hom.app W cW :=
            (ConcreteCategory.congr_hom (C.idMor.hom.naturality σ) _).symm.trans
              (congrArg (C.idMor.hom.app W)
                (ConcreteCategory.congr_hom (C.tgt.hom.naturality σ) _).symm)
          exact (icComp_congr J C W
            (congrArg (C.idMor.hom.app W) (icId_src J C W cW).symm) hm _
            (icId_tgt J C W _)).trans (icComp_id_left J C W.unop _) }

private noncomputable def fromGrothAct (F : Sheaf (grothTopology J C) (Type u)) :
    Sheaf J (Type u) :=
  let X₀ := fromGrothCarrier J C F
  { obj := fromGrothActPresheaf J C F
    property := by
      rw [isSheaf_iff_isSheaf_of_type]
      intro U R hR x hx
      have hM : Presieve.IsSheaf J C.mor.obj :=
        (isSheaf_iff_isSheaf_of_type J C.mor.obj).mp C.mor.property
      have hX : Presieve.IsSheaf J X₀.obj :=
        (isSheaf_iff_isSheaf_of_type J X₀.obj).mp X₀.property
      obtain ⟨f₀, hf₀, hfuniq⟩ := hM R hR (fun V ρ hρ => (x ρ hρ).1)
        (fun _ _ _ σ₁ σ₂ _ _ h₁ h₂ hc => congrArg Sigma.fst (hx σ₁ σ₂ h₁ h₂ hc))
      let xX : R.arrows.FamilyOfElements X₀.obj :=
        fun V ρ hρ => ⟨C.tgt.hom.app (op V) (x ρ hρ).1, (x ρ hρ).2⟩
      have hxX : xX.Compatible := fun V₁ V₂ W σ₁ σ₂ ρ₁ ρ₂ h₁ h₂ hc => by
        have h := hx σ₁ σ₂ h₁ h₂ hc
        have step : ∀ {V : S} (σ : W ⟶ V) (q : Σ f : C.mor.obj.obj (op V),
            F.obj.obj (op ⟨V, C.tgt.hom.app (op V) f⟩)),
            (⟨C.tgt.hom.app (op W) (C.mor.obj.map σ.op q.1),
              F.obj.map (Quiver.Hom.op (show
                (⟨W, C.tgt.hom.app (op W) (C.mor.obj.map σ.op q.1)⟩ : GrothSite J C) ⟶
                  ⟨V, C.tgt.hom.app (op V) q.1⟩ from
                { base := σ
                  mor := C.idMor.hom.app (op W)
                    (C.tgt.hom.app (op W) (C.mor.obj.map σ.op q.1))
                  src_eq := icId_src J C (op W) _
                  tgt_eq := (icId_tgt J C (op W) _).trans
                    (ConcreteCategory.congr_hom (C.tgt.hom.naturality σ.op) q.1) })) q.2⟩ :
              X₀.obj.obj (op W)) =
            X₀.obj.map σ.op ⟨C.tgt.hom.app (op V) q.1, q.2⟩ := by
          intro V σ q
          have ht := ConcreteCategory.congr_hom (C.tgt.hom.naturality σ.op) q.1
          dsimp at ht
          refine Sigma.ext ht ?_
          have : ∀ (c₁ c₂ : C.obj.obj.obj (op W)) (hc' : c₁ = c₂)
              (α₁ : (⟨W, c₁⟩ : GrothSite J C) ⟶ ⟨V, C.tgt.hom.app (op V) q.1⟩)
              (α₂ : (⟨W, c₂⟩ : GrothSite J C) ⟶ ⟨V, C.tgt.hom.app (op V) q.1⟩),
              α₁.base = σ → α₂.base = σ →
              α₁.mor = C.idMor.hom.app (op W) c₁ → α₂.mor = C.idMor.hom.app (op W) c₂ →
              HEq (F.obj.map α₁.op q.2) (F.obj.map α₂.op q.2) := by
            rintro c _ rfl α₁ α₂ hb₁ hb₂ hm₁ hm₂
            have : α₁ = α₂ := GrothHom_ext J C (hb₁.trans hb₂.symm) (hm₁.trans hm₂.symm)
            rw [this]
          exact this _ _ ht _ _ rfl rfl rfl rfl
        let projX : (Σ f : C.mor.obj.obj (op W),
            F.obj.obj (op ⟨W, C.tgt.hom.app (op W) f⟩)) → X₀.obj.obj (op W) :=
          fun q => ⟨C.tgt.hom.app (op W) q.1, q.2⟩
        exact (step σ₁ (x ρ₁ h₁)).symm.trans
          ((congrArg projX h).trans (step σ₂ (x ρ₂ h₂)))
      obtain ⟨⟨c₀, s₀⟩, hs₀, _⟩ := hX R hR xX hxX
      have hcf : c₀ = C.tgt.hom.app (op U) f₀ := by
        have hC : Presieve.IsSheaf J C.obj.obj :=
          (isSheaf_iff_isSheaf_of_type J C.obj.obj).mp C.obj.property
        refine isSheaf_ext hC R hR _ _ fun V ρ hρ => ?_
        have h1 : C.obj.obj.map ρ.op c₀ = C.tgt.hom.app (op V) (x ρ hρ).1 :=
          congrArg Sigma.fst (hs₀ ρ hρ)
        have ht := ConcreteCategory.congr_hom (C.tgt.hom.naturality ρ.op) f₀
        exact h1.trans ((congrArg (C.tgt.hom.app (op V)) (hf₀ ρ hρ).symm).trans ht)
      subst hcf
      refine ⟨⟨f₀, s₀⟩, fun V ρ hρ => ?_, fun ⟨f', s'⟩ hfs => ?_⟩
      · have hf1 : C.mor.obj.map ρ.op f₀ = (x ρ hρ).1 := hf₀ ρ hρ
        have hs1 := hs₀ ρ hρ
        dsimp [X₀, fromGrothCarrier, xX] at hs1
        have : ∀ (f₁ f₂ : C.mor.obj.obj (op V)) (hf' : f₁ = f₂)
            (α : (⟨V, C.tgt.hom.app (op V) f₁⟩ : GrothSite J C) ⟶
              ⟨U, C.tgt.hom.app (op U) f₀⟩)
            (β : (⟨V, C.obj.obj.map ρ.op (C.tgt.hom.app (op U) f₀)⟩ : GrothSite J C) ⟶
              ⟨U, C.tgt.hom.app (op U) f₀⟩)
            (t₂ : F.obj.obj (op ⟨V, C.tgt.hom.app (op V) f₂⟩)),
            α.base = ρ → β.base = ρ →
            α.mor = C.idMor.hom.app (op V) (C.tgt.hom.app (op V) f₁) →
            β.mor = C.idMor.hom.app (op V) (C.obj.obj.map ρ.op (C.tgt.hom.app (op U) f₀)) →
            (⟨C.obj.obj.map ρ.op (C.tgt.hom.app (op U) f₀), F.obj.map β.op s₀⟩ :
              Σ c : C.obj.obj.obj (op V), F.obj.obj (op ⟨V, c⟩)) =
              ⟨C.tgt.hom.app (op V) f₂, t₂⟩ →
            (⟨f₁, F.obj.map α.op s₀⟩ :
              Σ f : C.mor.obj.obj (op V), F.obj.obj (op ⟨V, C.tgt.hom.app (op V) f⟩)) =
              ⟨f₂, t₂⟩ := by
          rintro f₁ _ rfl α β t₂ hb₁ hb₂ hm₁ hm₂ heq
          refine congrArg (Sigma.mk f₁) ?_
          have sub : ∀ (c₁ c₂ : C.obj.obj.obj (op V))
              (γ : (⟨V, c₂⟩ : GrothSite J C) ⟶ ⟨U, C.tgt.hom.app (op U) f₀⟩)
              (δ : (⟨V, c₁⟩ : GrothSite J C) ⟶ ⟨U, C.tgt.hom.app (op U) f₀⟩)
              (t : F.obj.obj (op ⟨V, c₂⟩)),
              γ.base = ρ → δ.base = ρ →
              γ.mor = C.idMor.hom.app (op V) c₂ → δ.mor = C.idMor.hom.app (op V) c₁ →
              (⟨c₁, F.obj.map δ.op s₀⟩ : Σ c, F.obj.obj (op ⟨V, c⟩)) = ⟨c₂, t⟩ →
              F.obj.map γ.op s₀ = t := by
            rintro c₁ c₂ γ δ t g1 g2 m1 m2 h
            have hc : c₁ = c₂ := (Sigma.mk.inj h).1
            subst hc
            rw [GrothHom_ext J C (g1.trans g2.symm) (m1.trans m2.symm)]
            exact eq_of_heq (Sigma.mk.inj h).2
          exact sub _ _ α β t₂ hb₁ hb₂ hm₁ hm₂ heq
        exact this _ _ hf1 _ _ _ rfl rfl rfl rfl hs1
      · have hf' : f' = f₀ := hfuniq f' (fun V ρ hρ => congrArg Sigma.fst (hfs ρ hρ))
        subst hf'
        refine congrArg (Sigma.mk f') ?_
        have hF : Presieve.IsSheaf (grothTopology J C) F.obj :=
          (isSheaf_iff_isSheaf_of_type _ F.obj).mp F.property
        let A₁ : GrothSite J C := ⟨U, C.tgt.hom.app (op U) f'⟩
        let R₁ : Sieve A₁ :=
          { arrows := fun B α => R α.base
            downward_closed := fun {_ _} α hα β => R.downward_closed hα β.base }
        refine isSheaf_ext hF R₁ hR s' s₀ fun B α hα => ?_
        rw [hom_eq_vert_comp_cart J C α, op_comp, Functor.map_comp_apply,
          Functor.map_comp_apply]
        refine congrArg (F.obj.map (vertHom J C α.mor α.src_eq α.tgt_eq).op) ?_
        let c₁₀ := C.tgt.hom.app (op B.base) (C.mor.obj.map α.base.op f')
        let γ₀ : (⟨B.base, c₁₀⟩ : GrothSite J C) ⟶ A₁ :=
          { base := α.base
            mor := C.idMor.hom.app (op B.base) c₁₀
            src_eq := icId_src J C (op B.base) c₁₀
            tgt_eq := (icId_tgt J C (op B.base) c₁₀).trans
              (ConcreteCategory.congr_hom (C.tgt.hom.naturality α.base.op) f') }
        have h1' : (⟨c₁₀, F.obj.map γ₀.op s'⟩ : Σ c, F.obj.obj (op ⟨B.base, c⟩)) =
            ⟨C.tgt.hom.app (op B.base) (x α.base hα).1, (x α.base hα).2⟩ :=
          congrArg (fun q : Σ f : C.mor.obj.obj (op B.base),
              F.obj.obj (op ⟨B.base, C.tgt.hom.app (op B.base) f⟩) =>
            (⟨C.tgt.hom.app (op B.base) q.1, q.2⟩ : Σ c, F.obj.obj (op ⟨B.base, c⟩)))
            (hfs α.base hα)
        have h2' : (⟨C.obj.obj.map α.base.op A₁.fiber,
            F.obj.map (cartLift J C (A := A₁) α.base).op s₀⟩ :
              Σ c, F.obj.obj (op ⟨B.base, c⟩)) =
            ⟨C.tgt.hom.app (op B.base) (x α.base hα).1, (x α.base hα).2⟩ :=
          hs₀ α.base hα
        have step2 : ∀ (c₁ c₂ c₃ : C.obj.obj.obj (op B.base))
            (γ : (⟨B.base, c₁⟩ : GrothSite J C) ⟶ A₁)
            (δ : (⟨B.base, c₂⟩ : GrothSite J C) ⟶ A₁)
            (t : F.obj.obj (op ⟨B.base, c₃⟩)),
            γ.base = α.base → δ.base = α.base →
            γ.mor = C.idMor.hom.app (op B.base) c₁ →
            δ.mor = C.idMor.hom.app (op B.base) c₂ →
            (⟨c₁, F.obj.map γ.op s'⟩ : Σ c, F.obj.obj (op ⟨B.base, c⟩)) = ⟨c₃, t⟩ →
            (⟨c₂, F.obj.map δ.op s₀⟩ : Σ c, F.obj.obj (op ⟨B.base, c⟩)) = ⟨c₃, t⟩ →
            F.obj.map δ.op s' = F.obj.map δ.op s₀ := by
          rintro c₁ c₂ c₃ γ δ t hb₁ hb₂ hm₁ hm₂ e₁ e₂
          have hc13 : c₁ = c₃ := (Sigma.mk.inj e₁).1
          have hc23 : c₂ = c₃ := (Sigma.mk.inj e₂).1
          subst hc13; subst hc23
          have hγδ : γ = δ := GrothHom_ext J C (hb₁.trans hb₂.symm) (hm₁.trans hm₂.symm)
          subst hγδ
          exact (eq_of_heq (Sigma.mk.inj e₁).2).trans (eq_of_heq (Sigma.mk.inj e₂).2).symm
        exact step2 c₁₀ _ (C.tgt.hom.app (op B.base) (x α.base hα).1) γ₀
          (cartLift J C (A := A₁) α.base) (x α.base hα).2 rfl rfl rfl rfl h1' h2' }

private noncomputable def fromGrothObj (F : Sheaf (grothTopology J C) (Type u)) :
    InternalPresheaf C :=
  let X₀ := fromGrothCarrier J C F
  let pF : X₀ ⟶ C.obj := ⟨{ app := fun _ => TypeCat.ofHom fun p => p.1, naturality :=
      fun _ _ _ => rfl }⟩
  let A₀ : Sheaf J (Type u) := fromGrothAct J C F
  let aMor : A₀ ⟶ C.mor := ⟨{ app := fun _ => TypeCat.ofHom fun q => Sigma.fst q, naturality :=
      fun _ _ _ => rfl }⟩
  let aVal : A₀ ⟶ X₀ :=
    ⟨{ app := fun U => TypeCat.ofHom fun q => ⟨C.tgt.hom.app U (Sigma.fst q), Sigma.snd q⟩
       naturality := fun {U V} ρ => ConcreteCategory.hom_ext _ _ fun q => by
        dsimp [A₀, fromGrothAct, fromGrothActPresheaf] at q
        have ht := ConcreteCategory.congr_hom (C.tgt.hom.naturality ρ) q.1
        dsimp [A₀, fromGrothAct, fromGrothActPresheaf, X₀, fromGrothCarrier] at ht ⊢
        refine Sigma.ext ht ?_
        have : ∀ (c₁ c₂ : C.obj.obj.obj V) (hc' : c₁ = c₂)
            (α₁ : (⟨V.unop, c₁⟩ : GrothSite J C) ⟶ ⟨U.unop, C.tgt.hom.app U q.1⟩)
            (α₂ : (⟨V.unop, c₂⟩ : GrothSite J C) ⟶ ⟨U.unop, C.tgt.hom.app U q.1⟩),
            α₁.base = ρ.unop → α₂.base = ρ.unop →
            α₁.mor = C.idMor.hom.app V c₁ → α₂.mor = C.idMor.hom.app V c₂ →
            HEq (F.obj.map α₁.op q.2) (F.obj.map α₂.op q.2) := by
          rintro c _ rfl α₁ α₂ hb₁ hb₂ hm₁ hm₂
          rw [GrothHom_ext J C (hb₁.trans hb₂.symm) (hm₁.trans hm₂.symm)]
        exact this _ _ ht _ _ rfl rfl rfl rfl }⟩
  let actF : A₀ ⟶ X₀ :=
    ⟨{ app := fun U => TypeCat.ofHom fun q =>
        ⟨C.src.hom.app U (Sigma.fst q),
          F.obj.map (vertHom J C (Sigma.fst q) rfl rfl).op (Sigma.snd q)⟩
       naturality := fun {U V} ρ => ConcreteCategory.hom_ext _ _ fun q => by
        dsimp [A₀, fromGrothAct, fromGrothActPresheaf] at q
        have hs := ConcreteCategory.congr_hom (C.src.hom.naturality ρ) q.1
        dsimp [A₀, fromGrothAct, fromGrothActPresheaf, X₀, fromGrothCarrier] at hs ⊢
        refine Sigma.ext hs ?_
        have : ∀ (c₁ c₂ : C.obj.obj.obj V) (hc' : c₁ = c₂)
            (α₁ : (⟨V.unop, c₁⟩ : GrothSite J C) ⟶ ⟨U.unop, C.tgt.hom.app U q.1⟩)
            (α₂ : (⟨V.unop, c₂⟩ : GrothSite J C) ⟶ ⟨U.unop, C.tgt.hom.app U q.1⟩),
            α₁.base = ρ.unop → α₂.base = ρ.unop →
            α₁.mor = C.mor.obj.map ρ q.1 → α₂.mor = C.mor.obj.map ρ q.1 →
            HEq (F.obj.map α₁.op q.2) (F.obj.map α₂.op q.2) := by
          rintro c _ rfl α₁ α₂ hb₁ hb₂ hm₁ hm₂
          rw [GrothHom_ext J C (hb₁.trans hb₂.symm) (hm₁.trans hm₂.symm)]
        let β₁ : (⟨V.unop, C.tgt.hom.app V (C.mor.obj.map ρ q.1)⟩ : GrothSite J C) ⟶
            ⟨U.unop, C.tgt.hom.app U q.1⟩ :=
          { base := ρ.unop
            mor := C.idMor.hom.app V (C.tgt.hom.app V (C.mor.obj.map ρ q.1))
            src_eq := icId_src J C V _
            tgt_eq := (icId_tgt J C V _).trans
              (ConcreteCategory.congr_hom (C.tgt.hom.naturality ρ) q.1) }
        let α₁ := vertHom J C (C.mor.obj.map ρ q.1) rfl rfl ≫ β₁
        let α₂ := cartLift J C (A := ⟨U.unop, C.src.hom.app U q.1⟩) ρ.unop ≫
          vertHom J C q.1 rfl rfl
        have he₁ : F.obj.map α₁.op q.2 =
            F.obj.map (vertHom J C (C.mor.obj.map ρ q.1) rfl rfl).op (F.obj.map β₁.op q.2) :=
          Functor.map_comp_apply F.obj β₁.op (vertHom J C (C.mor.obj.map ρ q.1) rfl rfl).op q.2
        have he₂ : F.obj.map α₂.op q.2 =
            F.obj.map (cartLift J C (A := ⟨U.unop, C.src.hom.app U q.1⟩) ρ.unop).op
              (F.obj.map (vertHom J C q.1 rfl rfl).op q.2) :=
          Functor.map_comp_apply F.obj (vertHom J C q.1 rfl rfl).op
            (cartLift J C (A := ⟨U.unop, C.src.hom.app U q.1⟩) ρ.unop).op q.2
        refine (heq_of_eq he₁.symm).trans
          ((this _ _ hs α₁ α₂ (Category.id_comp ρ.unop) (Category.comp_id ρ.unop) ?_ ?_).trans
            (heq_of_eq he₂))
        · exact (icComp_congr J C V rfl (map_id_eval C.mor.obj V.unop _) _
            (icId_src J C V _).symm).trans (icComp_id_right J C V.unop _)
        · exact (icComp_congr J C V (congrArg (C.idMor.hom.app V) hs.symm) rfl _
            (icId_tgt J C V _)).trans (icComp_id_left J C V.unop _) }⟩
  { carrier := X₀
    proj := pF
    actObj := A₀
    actMor := aMor
    actVal := aVal
    isPullback := IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (f := C.tgt) (g := pF) (fst := aMor) (snd := aVal) rfl
      (fun s : PullbackCone C.tgt pF =>
        (⟨{ app := fun U => TypeCat.ofHom fun z : s.pt.obj.obj U =>
              (⟨s.fst.hom.app U z,
                (show (s.snd.hom.app U z).1 = C.tgt.hom.app U (s.fst.hom.app U z) from
                  (sheafHom_congr J s.condition U z).symm) ▸ (s.snd.hom.app U z).2⟩ :
                Σ f : C.mor.obj.obj U, F.obj.obj (op ⟨U.unop, C.tgt.hom.app U f⟩))
            naturality := fun {U V} ρ => ConcreteCategory.hom_ext _ _ fun z => by
              have h1 := ConcreteCategory.congr_hom (s.fst.hom.naturality ρ) z
              have h2 := ConcreteCategory.congr_hom (s.snd.hom.naturality ρ) z
              dsimp [A₀, fromGrothAct, fromGrothActPresheaf, X₀, fromGrothCarrier] at h1 h2 ⊢
              refine Sigma.ext h1 ?_
              let cVz := C.tgt.hom.app V (C.mor.obj.map ρ (s.fst.hom.app U z))
              let cVz' := C.tgt.hom.app V (s.fst.hom.app V (s.pt.obj.map ρ z))
              let γz : (⟨V.unop, cVz⟩ : GrothSite J C) ⟶
                  ⟨U.unop, C.tgt.hom.app U (s.fst.hom.app U z)⟩ :=
                { base := ρ.unop
                  mor := C.idMor.hom.app V cVz
                  src_eq := icId_src J C V cVz
                  tgt_eq := (icId_tgt J C V cVz).trans
                    (ConcreteCategory.congr_hom (C.tgt.hom.naturality ρ) (s.fst.hom.app U z)) }
              let γz' : (⟨V.unop, cVz'⟩ : GrothSite J C) ⟶
                  ⟨U.unop, C.tgt.hom.app U (s.fst.hom.app U z)⟩ :=
                { base := ρ.unop
                  mor := C.idMor.hom.app V cVz'
                  src_eq := icId_src J C V cVz'
                  tgt_eq := (icId_tgt J C V cVz').trans ((congrArg (C.tgt.hom.app V) h1).trans
                    (ConcreteCategory.congr_hom (C.tgt.hom.naturality ρ) (s.fst.hom.app U z))) }
              have nat_help : ∀ (pU : Σ c : C.obj.obj.obj U, F.obj.obj (op ⟨U.unop, c⟩))
                  (pV : Σ c : C.obj.obj.obj V, F.obj.obj (op ⟨V.unop, c⟩))
                  (hcU : pU.1 = C.tgt.hom.app U (s.fst.hom.app U z))
                  (hcV : pV.1 = C.tgt.hom.app V (s.fst.hom.app V (s.pt.obj.map ρ z))),
                  pV = ⟨C.obj.obj.map ρ pU.1,
                    F.obj.map (cartLift J C (A := ⟨U.unop, pU.1⟩) ρ.unop).op pU.2⟩ →
                  HEq (hcV ▸ pV.2) (F.obj.map γz.op (hcU ▸ pU.2)) := by
                rintro ⟨cU, tU⟩ ⟨cV, tV⟩ hcU hcV h2'
                dsimp at hcU hcV h2' ⊢
                subst hcU; subst hcV
                have : ∀ (c₁ c₂ : C.obj.obj.obj V) (hc' : c₁ = c₂)
                    (α₁ : (⟨V.unop, c₁⟩ : GrothSite J C) ⟶
                      ⟨U.unop, C.tgt.hom.app U (s.fst.hom.app U z)⟩)
                    (α₂ : (⟨V.unop, c₂⟩ : GrothSite J C) ⟶
                      ⟨U.unop, C.tgt.hom.app U (s.fst.hom.app U z)⟩)
                    (r : F.obj.obj (op ⟨V.unop, c₁⟩)),
                    α₁.base = ρ.unop → α₂.base = ρ.unop →
                    α₁.mor = C.idMor.hom.app V c₁ → α₂.mor = C.idMor.hom.app V c₂ →
                    (⟨c₁, r⟩ : Σ c, F.obj.obj (op ⟨V.unop, c⟩)) = ⟨c₂, F.obj.map α₂.op tU⟩ →
                    HEq r (F.obj.map α₁.op tU) := by
                  rintro c _ rfl α₁ α₂ r hb₁ hb₂ hm₁ hm₂ heq
                  rw [GrothHom_ext J C (hb₁.trans hb₂.symm) (hm₁.trans hm₂.symm)]
                  exact heq_of_eq (eq_of_heq (Sigma.mk.inj heq).2)
                have hsame : HEq (F.obj.map γz'.op tU) (F.obj.map γz.op tU) := by
                  have hcc : cVz' = cVz := congrArg (C.tgt.hom.app V) h1
                  have : ∀ (d₁ d₂ : C.obj.obj.obj V) (hd : d₁ = d₂)
                      (δ₁ : (⟨V.unop, d₁⟩ : GrothSite J C) ⟶
                        ⟨U.unop, C.tgt.hom.app U (s.fst.hom.app U z)⟩)
                      (δ₂ : (⟨V.unop, d₂⟩ : GrothSite J C) ⟶
                        ⟨U.unop, C.tgt.hom.app U (s.fst.hom.app U z)⟩),
                      δ₁.base = ρ.unop → δ₂.base = ρ.unop →
                      δ₁.mor = C.idMor.hom.app V d₁ → δ₂.mor = C.idMor.hom.app V d₂ →
                      HEq (F.obj.map δ₁.op tU) (F.obj.map δ₂.op tU) := by
                    rintro d _ rfl δ₁ δ₂ b1 b2 m1 m2
                    rw [GrothHom_ext J C (b1.trans b2.symm) (m1.trans m2.symm)]
                  exact this cVz' cVz hcc γz' γz rfl rfl rfl rfl
                exact (this cVz' _ (Sigma.mk.inj h2').1 γz'
                  (cartLift J C (A := ⟨U.unop, C.tgt.hom.app U (s.fst.hom.app U z)⟩) ρ.unop)
                  tV rfl rfl rfl rfl h2').trans hsame
              exact nat_help (s.snd.hom.app U z) (s.snd.hom.app V (s.pt.obj.map ρ z))
                (sheafHom_congr J s.condition U z).symm
                (sheafHom_congr J s.condition V (s.pt.obj.map ρ z)).symm h2 }⟩ : s.pt ⟶ A₀))
      (fun _ => InducedCategory.hom_ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _
        fun _ => rfl)))
      (fun s => InducedCategory.hom_ext (NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _
        fun z => by
        dsimp [aVal, X₀, fromGrothCarrier]
        have hc : (s.snd.hom.app U z).1 = C.tgt.hom.app U (s.fst.hom.app U z) :=
          (sheafHom_congr J s.condition U z).symm
        have : ∀ (p : X₀.obj.obj U) (h : p.1 = C.tgt.hom.app U (s.fst.hom.app U z)),
            (⟨C.tgt.hom.app U (s.fst.hom.app U z), h ▸ p.2⟩ : X₀.obj.obj U) = p := by
          rintro ⟨c, t⟩ h; change c = _ at h; subst h; rfl
        exact this (s.snd.hom.app U z) hc)))
      (fun s m hm₁ hm₂ => InducedCategory.hom_ext (NatTrans.ext (funext fun U =>
        ConcreteCategory.hom_ext _ _ fun z => by
        have help : ∀ (q : Σ f : C.mor.obj.obj U, F.obj.obj (op ⟨U.unop, C.tgt.hom.app U f⟩))
            (p : Σ c : C.obj.obj.obj U, F.obj.obj (op ⟨U.unop, c⟩))
            (f₀ : C.mor.obj.obj U) (hc : p.1 = C.tgt.hom.app U f₀),
            q.1 = f₀ → (⟨C.tgt.hom.app U q.1, q.2⟩ : Σ c, F.obj.obj (op ⟨U.unop, c⟩)) = p →
            q = ⟨f₀, hc ▸ p.2⟩ := by
          rintro ⟨fm, tm⟩ ⟨cs, ts⟩ _ hc rfl e2
          dsimp at hc
          cases e2; rfl
        exact help (m.hom.app U z) (s.snd.hom.app U z) (s.fst.hom.app U z)
          (sheafHom_congr J s.condition U z).symm
          (sheafHom_congr J hm₁ U z) (sheafHom_congr J hm₂ U z)))))
    act := actF
    act_proj := rfl
    id_act :=
      fun {W} x a h1 h2 => InducedCategory.hom_ext (NatTrans.ext (funext fun U =>
        ConcreteCategory.hom_ext _ _ fun z => by
      have id_help : ∀ (az : Σ f : C.mor.obj.obj U, F.obj.obj (op ⟨U.unop, C.tgt.hom.app U f⟩))
          (xz : Σ c : C.obj.obj.obj U, F.obj.obj (op ⟨U.unop, c⟩)),
          az.1 = C.idMor.hom.app U xz.1 →
          (⟨C.tgt.hom.app U az.1, az.2⟩ : Σ c, F.obj.obj (op ⟨U.unop, c⟩)) = xz →
          (⟨C.src.hom.app U az.1, F.obj.map (vertHom J C az.1 rfl rfl).op az.2⟩ :
            Σ c, F.obj.obj (op ⟨U.unop, c⟩)) = xz := by
        rintro ⟨fa, ta⟩ ⟨cx, tx⟩ hfa e2
        dsimp at hfa e2 ⊢
        subst hfa
        have hcx : C.tgt.hom.app U (C.idMor.hom.app U cx) = cx := icId_tgt J C U cx
        have hsc : C.src.hom.app U (C.idMor.hom.app U cx) = cx := icId_src J C U cx
        refine Sigma.ext hsc ?_
        have : ∀ (c₁ c₂ : C.obj.obj.obj U) (hc₁ : c₁ = cx) (hc₂ : c₂ = cx)
            (α : (⟨U.unop, c₁⟩ : GrothSite J C) ⟶ ⟨U.unop, c₂⟩)
            (t : F.obj.obj (op ⟨U.unop, c₂⟩)),
            α.base = 𝟙 U.unop → α.mor = C.idMor.hom.app U cx →
            (⟨c₂, t⟩ : Σ c, F.obj.obj (op ⟨U.unop, c⟩)) = ⟨cx, tx⟩ →
            HEq (F.obj.map α.op t) tx := by
          rintro _ _ rfl rfl α t hb hm heq
          cases heq
          have : α = 𝟙 _ := GrothHom_ext J C hb hm
          rw [this, op_id, F.obj.map_id]; rfl
        exact this _ _ hsc hcx (vertHom J C (C.idMor.hom.app U cx) rfl rfl) ta rfl rfl e2
      exact id_help (a.hom.app U z) (x.hom.app U z)
        (sheafHom_congr J h1 U z) (sheafHom_congr J h2 U z)))
    comp_act := fun {W} g f x gf fx g_fx gf_x h1 h2 h3 h4 h5 h6 h7 h8 =>
      InducedCategory.hom_ext (NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun z =>
        by
        have e1 := sheafHom_congr J h1 U z
        have e2 := sheafHom_congr J h2 U z
        have e3 := sheafHom_congr J h3 U z
        have e4 := sheafHom_congr J h4 U z
        have e5 := sheafHom_congr J h5 U z
        have e6 := sheafHom_congr J h6 U z
        have e7 := sheafHom_congr J h7 U z
        have e8 := sheafHom_congr J h8 U z
        dsimp [actF, aMor, aVal] at e1 e2 e3 e4 e5 e6 e7 e8 ⊢
        let fxz : Σ f : C.mor.obj.obj U, F.obj.obj (op ⟨U.unop, C.tgt.hom.app U f⟩) :=
            fx.hom.app U z
        let gfxz : Σ f : C.mor.obj.obj U, F.obj.obj (op ⟨U.unop, C.tgt.hom.app U f⟩) :=
            g_fx.hom.app U z
        let gf_xz : Σ f : C.mor.obj.obj U, F.obj.obj (op ⟨U.unop, C.tgt.hom.app U f⟩) :=
            gf_x.hom.app U z
        have e3' : fxz.1 = f.hom.app U z := e3
        have e4' : (⟨C.tgt.hom.app U fxz.1, fxz.2⟩ : X₀.obj.obj U) = x.hom.app U z := e4
        have e5' : gfxz.1 = g.hom.app U z := e5
        have e6' : (⟨C.tgt.hom.app U gfxz.1, gfxz.2⟩ : X₀.obj.obj U) =
            ⟨C.src.hom.app U fxz.1, F.obj.map (vertHom J C fxz.1 rfl rfl).op fxz.2⟩ := e6
        have e7' : gf_xz.1 = C.comp.hom.app U (gf.hom.app U z) := e7
        have e8' : (⟨C.tgt.hom.app U gf_xz.1, gf_xz.2⟩ : X₀.obj.obj U) = x.hom.app U z := e8
        change (⟨C.src.hom.app U gf_xz.1, F.obj.map (vertHom J C gf_xz.1 rfl rfl).op gf_xz.2⟩ :
            X₀.obj.obj U) =
          ⟨C.src.hom.app U gfxz.1, F.obj.map (vertHom J C gfxz.1 rfl rfl).op gfxz.2⟩
        clear e3 e4 e5 e6 e7 e8
        rcases fxz with ⟨ffx, tfx⟩
        rcases gfxz with ⟨fgfx, tgf⟩
        rcases gf_xz with ⟨fgf, tgf2⟩
        dsimp at e3' e4' e5' e6' e7' e8' ⊢
        have e3 := e3'; have e4 := e4'; have e5 := e5'
        have e6 := e6'; have e7 := e7'; have e8 := e8'
        have hsrc : C.src.hom.app U fgf = C.src.hom.app U fgfx := by
          rw [e7, e5, ← e1]
          exact sheafHom_congr J C.comp_src U (gf.hom.app U z)
        have hgf_w : C.tgt.hom.app U fgfx = C.src.hom.app U ffx := by
          rw [e5, e3, ← e1, ← e2]
          exact sheafHom_congr J C.isPullback.w U (gf.hom.app U z)
        have hpair : gf.hom.app U z = icPair J C U fgfx ffx hgf_w :=
          (sheaf_type_pullback_exists J C.isPullback U fgfx ffx hgf_w).unique
            ⟨e1.trans e5.symm, e2.trans e3.symm⟩
            (sheaf_type_pullback_exists J C.isPullback U fgfx ffx hgf_w).choose_spec.1
        have hfgf : fgf = icComp J C U fgfx ffx hgf_w := by
          rw [e7, hpair]; rfl
        have he48 : (⟨C.tgt.hom.app U fgf, tgf2⟩ : X₀.obj.obj U) =
            ⟨C.tgt.hom.app U ffx, tfx⟩ := e8.trans e4.symm
        refine Sigma.ext hsrc ?_
        have step : ∀ (c₁ c₂ c₃ c₄ c₅ : C.obj.obj.obj U) (hc12 : c₁ = c₂) (hc34 : c₃ = c₄)
            (t₂ : F.obj.obj (op ⟨U.unop, c₃⟩)) (t₁ : F.obj.obj (op ⟨U.unop, c₄⟩))
            (t₃ : F.obj.obj (op ⟨U.unop, c₅⟩))
            (α : (⟨U.unop, c₁⟩ : GrothSite J C) ⟶ ⟨U.unop, c₃⟩)
            (β₁ : (⟨U.unop, c₂⟩ : GrothSite J C) ⟶ ⟨U.unop, c₅⟩)
            (β₂' : (⟨U.unop, C.src.hom.app U ffx⟩ : GrothSite J C) ⟶ ⟨U.unop, c₄⟩),
            (⟨c₃, t₂⟩ : Σ c, F.obj.obj (op ⟨U.unop, c⟩)) = ⟨c₄, t₁⟩ →
            (⟨c₅, t₃⟩ : Σ c, F.obj.obj (op ⟨U.unop, c⟩)) =
              ⟨C.src.hom.app U ffx, F.obj.map β₂'.op t₁⟩ →
            β₂'.base = 𝟙 U.unop → β₂'.mor = ffx →
            α.base = 𝟙 U.unop → β₁.base = 𝟙 U.unop →
            α.mor = fgf → β₁.mor = fgfx →
            HEq (F.obj.map α.op t₂) (F.obj.map β₁.op t₃) := by
          rintro c₁ _ c₃ _ c₅ rfl rfl t₂ t₁ t₃ α β₁ β₂' he1 he2 hb2' hm2' hba hb1 hma hm1
          cases he1; cases he2
          rw [← Functor.map_comp_apply, ← op_comp]
          refine heq_of_eq (congrArg
            (fun k : (⟨U.unop, c₁⟩ : GrothSite J C) ⟶ ⟨U.unop, c₃⟩ => F.obj.map k.op t₂)
            (GrothHom_ext J C (hba.trans (by
              change 𝟙 U.unop = β₁.base ≫ β₂'.base
              rw [hb1, hb2', Category.id_comp])) ?_))
          rw [hma, hfgf]
          exact (icComp_congr J C U hm1
            (by change C.mor.obj.map β₁.base.op β₂'.mor = ffx
                rw [hb1, hm2']; exact map_id_eval C.mor.obj U.unop ffx) _ _).symm
        exact step _ _ _ _ _ hsrc (Sigma.mk.inj he48).1 tgf2 tfx tgf
          (vertHom J C fgf rfl rfl) (vertHom J C fgfx rfl rfl)
          (vertHom J C ffx rfl rfl) he48 e6 rfl rfl rfl rfl rfl rfl)) }

/-- Equivalence between internal presheaves on `C` in `Sheaf J (Type u)` and set-valued sheaves on
the small Grothendieck construction site `(GrothSite J C, grothTopology J C)`. -/
noncomputable def internalPresheafEquivGrothSheaf :
    InternalPresheaf C ≌ Sheaf (grothTopology J C) (Type u) := by
  let Φ : InternalPresheaf C ⥤ Sheaf (grothTopology J C) (Type u) :=
    { obj := fun P =>
        { obj := toGrothPresheaf J C P
          property := (isSheaf_iff_isSheaf_of_type _ _).mpr (toGrothPresheaf_isSheaf' J C P) }
      map := fun {P Q} φ =>
        ⟨{ app := fun A => TypeCat.ofHom fun x : GrothFiber J C P A.unop =>
            (⟨φ.hom.hom.app (op A.unop.base) x.1,
              (sheafHom_congr J φ.hom_proj (op A.unop.base) x.1).trans x.2⟩ :
              GrothFiber J C Q A.unop)
           naturality := fun {A B} α => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
            dsimp [toGrothPresheaf]
            have hn := ConcreteCategory.congr_hom (φ.hom.hom.naturality α.unop.base.op) x.1
            dsimp at hn
            have hP1 : C.tgt.hom.app (op B.unop.base) α.unop.mor =
                P.proj.hom.app (op B.unop.base) (P.carrier.obj.map α.unop.base.op x.1) :=
              α.unop.tgt_eq.trans ((congrArg _ x.2.symm).trans
                (ConcreteCategory.congr_hom (P.proj.hom.naturality α.unop.base.op) x.1).symm)
            have hQ1 : C.tgt.hom.app (op B.unop.base) α.unop.mor =
                Q.proj.hom.app (op B.unop.base)
                  (φ.hom.hom.app (op B.unop.base) (P.carrier.obj.map α.unop.base.op x.1)) :=
              hP1.trans (sheafHom_congr J φ.hom_proj (op B.unop.base) _).symm
            have hQ2 : C.tgt.hom.app (op B.unop.base) α.unop.mor =
                Q.proj.hom.app (op B.unop.base)
                  (Q.carrier.obj.map α.unop.base.op (φ.hom.hom.app (op A.unop.base) x.1)) :=
              hQ1.trans (congrArg (Q.proj.hom.app (op B.unop.base)) hn)
            exact (ipHom_act J C φ (op B.unop.base) α.unop.mor
              (P.carrier.obj.map α.unop.base.op x.1) hP1 hQ1).trans
              (ipAct_congr J C Q (op B.unop.base) rfl hn hQ1 hQ2)) }⟩
      map_id :=
        fun _ => InducedCategory.hom_ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _
          _ fun _ => rfl))
      map_comp :=
        fun _ _ => InducedCategory.hom_ext (NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext
          _ _ fun _ => rfl)) }
  let mkObj := fromGrothObj J C
  have hFull : Φ.Full :=
    { map_surjective := fun {P Q} ψ =>
        ⟨{ hom :=
            ⟨{ app :=
              fun U => TypeCat.ofHom fun x => (ψ.hom.app (op ⟨U.unop, P.proj.hom.app U x⟩) ⟨x,
                rfl⟩).1
               naturality := fun {U V} ρ => ConcreteCategory.hom_ext _ _ fun x => by
                rcases U with ⟨u₀⟩; rcases V with ⟨v₀⟩
                let U := op u₀; let V := op v₀
                have hp := ConcreteCategory.congr_hom (P.proj.hom.naturality ρ) x
                dsimp at hp
                let α : (⟨V.unop, P.proj.hom.app V (P.carrier.obj.map ρ x)⟩ : GrothSite J C) ⟶
                    ⟨U.unop, P.proj.hom.app U x⟩ :=
                  { base := ρ.unop
                    mor := C.idMor.hom.app V (P.proj.hom.app V (P.carrier.obj.map ρ x))
                    src_eq := icId_src J C V _
                    tgt_eq := (icId_tgt J C V _).trans hp }
                have hn := congrArg Subtype.val
                  (ConcreteCategory.congr_hom (ψ.hom.naturality α.op) ⟨x, rfl⟩)
                have hpl : (⟨ipAct J C P V α.mor (P.carrier.obj.map ρ x)
                    ((icId_tgt J C V _).trans rfl),
                    (ipAct_proj J C P V α.mor _ _).trans α.src_eq⟩ :
                    GrothFiber J C P ⟨v₀, P.proj.hom.app V (P.carrier.obj.map ρ x)⟩) =
                  ⟨P.carrier.obj.map ρ x, rfl⟩ :=
                  Subtype.ext (ipAct_id J C P v₀ (P.carrier.obj.map ρ x))
                have hn' : (ψ.hom.app (op ⟨v₀, P.proj.hom.app V (P.carrier.obj.map ρ x)⟩)
                    ⟨P.carrier.obj.map ρ x, rfl⟩).1 =
                  ipAct J C Q V α.mor
                    (Q.carrier.obj.map ρ (ψ.hom.app (op ⟨u₀, P.proj.hom.app U x⟩) ⟨x, rfl⟩).1)
                    (α.tgt_eq.trans ((congrArg (C.obj.obj.map ρ)
                      (ψ.hom.app (op ⟨u₀, P.proj.hom.app U x⟩) ⟨x, rfl⟩).2.symm).trans
                      (ConcreteCategory.congr_hom (Q.proj.hom.naturality ρ) _).symm)) :=
                  (congrArg (fun t => (ψ.hom.app _ t).1) hpl.symm).trans hn
                refine hn'.trans ?_
                have hq := (ψ.hom.app (op ⟨U.unop, P.proj.hom.app U x⟩) ⟨x, rfl⟩).2
                have hqn := ConcreteCategory.congr_hom (Q.proj.hom.naturality ρ)
                  (ψ.hom.app (op ⟨U.unop, P.proj.hom.app U x⟩) ⟨x, rfl⟩).1
                dsimp at hqn
                exact (ipAct_congr J C Q V
                  (congrArg (C.idMor.hom.app V) (hp.trans
                    ((congrArg (C.obj.obj.map ρ) hq.symm).trans hqn.symm))) rfl _
                  (icId_tgt J C V _)).trans (ipAct_id J C Q V.unop _) }⟩
           hom_proj :=
             InducedCategory.hom_ext (NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _
               fun x =>
            (ψ.hom.app (op ⟨U.unop, P.proj.hom.app U x⟩) ⟨x, rfl⟩).2))
           hom_act := fun qx hqm hqv => InducedCategory.hom_ext (NatTrans.ext (funext fun U => by
            rcases U with ⟨u₀⟩
            exact ConcreteCategory.hom_ext _ _ fun q => by
              let U := op u₀
              let f := P.actMor.hom.app U q
              let x := P.actVal.hom.app U q
              have hfx : C.tgt.hom.app U f = P.proj.hom.app U x :=
                sheafHom_congr J P.isPullback.w U q
              let α : (⟨U.unop, C.src.hom.app U f⟩ : GrothSite J C) ⟶
                  ⟨U.unop, P.proj.hom.app U x⟩ := vertHom J C f rfl hfx
              have hn :=
                  congrArg Subtype.val (ConcreteCategory.congr_hom (ψ.hom.naturality α.op) ⟨x,
                    rfl⟩)
              dsimp [Φ, toGrothPresheaf, α, vertHom] at hn
              have hq_eq : q = (sheaf_type_pullback_exists J P.isPullback U f x hfx).choose :=
                (sheaf_type_pullback_exists J P.isPullback U f x hfx).unique ⟨rfl, rfl⟩
                  (sheaf_type_pullback_exists J P.isPullback U f x hfx).choose_spec.1
              let yx := (ψ.hom.app (op ⟨u₀, P.proj.hom.app U x⟩) ⟨x, rfl⟩).1
              have hfy : C.tgt.hom.app U f = Q.proj.hom.app U yx :=
                hfx.trans (ψ.hom.app (op ⟨u₀, P.proj.hom.app U x⟩) ⟨x, rfl⟩).2.symm
              have hqx_eq : qx.hom.app U q =
                  (sheaf_type_pullback_exists J Q.isPullback U f yx hfy).choose :=
                (sheaf_type_pullback_exists J Q.isPullback U f yx hfy).unique
                  ⟨sheafHom_congr J hqm U q, sheafHom_congr J hqv U q⟩
                  (sheaf_type_pullback_exists J Q.isPullback U f yx hfy).choose_spec.1
              have hfx1 : C.tgt.hom.app U f =
                  P.proj.hom.app U (P.carrier.obj.map (𝟙 u₀).op x) :=
                hfx.trans (congrArg (P.proj.hom.app U) (map_id_eval P.carrier.obj u₀ x)).symm
              have h1 : (⟨P.act.hom.app U q,
                  sheafHom_congr J P.act_proj U q⟩ :
                  GrothFiber J C P ⟨u₀, C.src.hom.app U f⟩) =
                ⟨ipAct J C P U f (P.carrier.obj.map (𝟙 u₀).op x) hfx1,
                  ipAct_proj J C P U f _ hfx1⟩ :=
                Subtype.ext ((congrArg (P.act.hom.app U) hq_eq).trans (congrArg (P.act.hom.app U)
                    ((sheaf_type_pullback_exists J P.isPullback U f x hfx).unique
                      (sheaf_type_pullback_exists J P.isPullback U f x hfx).choose_spec.1
                      ⟨(sheaf_type_pullback_exists J P.isPullback U f _ hfx1).choose_spec.1.1,
                        (sheaf_type_pullback_exists J P.isPullback U f _
                          hfx1).choose_spec.1.2.trans
                          (map_id_eval P.carrier.obj u₀ x)⟩)))
              have hpa : P.proj.hom.app U (P.act.hom.app U q) = C.src.hom.app U f :=
                sheafHom_congr J P.act_proj U q
              have lhs_eq : (ψ.hom.app (op ⟨U.unop, P.proj.hom.app U (P.act.hom.app U q)⟩)
                  ⟨P.act.hom.app U q, rfl⟩).1 =
                (ψ.hom.app (op ⟨U.unop, C.src.hom.app U f⟩)
                  ⟨P.act.hom.app U q, hpa⟩).1 := by
                have : ∀ (c : C.obj.obj.obj U) (hc : P.proj.hom.app U (P.act.hom.app U q) = c),
                    (ψ.hom.app (op ⟨U.unop, P.proj.hom.app U (P.act.hom.app U q)⟩)
                      ⟨P.act.hom.app U q, rfl⟩).1 =
                    (ψ.hom.app (op ⟨U.unop, c⟩) ⟨P.act.hom.app U q, hc⟩).1 := by
                  rintro _ rfl; rfl
                exact this _ hpa
              have hgoal : (ψ.hom.app (op ⟨u₀, P.proj.hom.app U (P.act.hom.app U q)⟩)
                  ⟨P.act.hom.app U q, rfl⟩).1 = Q.act.hom.app U (qx.hom.app U q) := by
                refine lhs_eq.trans ((congrArg (fun t => (ψ.hom.app _ t).1) h1).trans (hn.trans
                  ?_))
                rw [hqx_eq]
                have hfy1 : C.tgt.hom.app U f =
                    Q.proj.hom.app U (Q.carrier.obj.map (𝟙 u₀).op yx) :=
                  hfy.trans (congrArg (Q.proj.hom.app U) (map_id_eval Q.carrier.obj u₀ yx)).symm
                exact congrArg (Q.act.hom.app U)
                  ((sheaf_type_pullback_exists J Q.isPullback U f _ hfy1).unique
                    (sheaf_type_pullback_exists J Q.isPullback U f _ hfy1).choose_spec.1
                    ⟨(sheaf_type_pullback_exists J Q.isPullback U f yx hfy).choose_spec.1.1,
                      (sheaf_type_pullback_exists J Q.isPullback U f yx hfy).choose_spec.1.2.trans
                        (map_id_eval Q.carrier.obj u₀ yx).symm⟩)
              exact hgoal)) },
         InducedCategory.hom_ext (NatTrans.ext (funext fun A =>
          ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (by
            have : ∀ (c₁ c₂ : C.obj.obj.obj (op A.unop.base)) (hc : c₁ = c₂)
                (h₁ : P.proj.hom.app (op A.unop.base) z.1 = c₁)
                (h₂ : P.proj.hom.app (op A.unop.base) z.1 = c₂),
                (ψ.hom.app (op ⟨A.unop.base, c₁⟩) ⟨z.1, h₁⟩).1 =
                  (ψ.hom.app (op ⟨A.unop.base, c₂⟩) ⟨z.1, h₂⟩).1 := by
              rintro c _ rfl _ _; rfl
            exact this _ _ z.2 rfl z.2)))⟩ }
  have hFaith : Φ.Faithful :=
    { map_injective := fun {P Q} φ₁ φ₂ h =>
        InternalPresheafHom_ext (InducedCategory.hom_ext (NatTrans.ext (funext fun U =>
          ConcreteCategory.hom_ext _ _ fun x =>
          congrArg Subtype.val
            (ConcreteCategory.congr_hom (NatTrans.congr_app (congrArg InducedCategory.Hom.hom h)
              (op ⟨U.unop, P.proj.hom.app U x⟩)) ⟨x, rfl⟩)))) }
  have hEss : Φ.EssSurj :=
    { mem_essImage := fun F =>
        ⟨mkObj F,
          ⟨(fullyFaithfulSheafToPresheaf (grothTopology J C) (Type u)).preimageIso
            (NatIso.ofComponents
          (fun A =>
            { hom := TypeCat.ofHom fun x : GrothFiber J C (mkObj F) A.unop =>
                cast (congrArg (fun c => F.obj.obj (op ⟨A.unop.base, c⟩))
                  (x.2 : x.1.1 = A.unop.fiber)) x.1.2
              inv := TypeCat.ofHom fun s : F.obj.obj A =>
                (⟨⟨A.unop.fiber, s⟩, rfl⟩ : GrothFiber J C (mkObj F) A.unop)
              hom_inv_id := by
                rcases A with ⟨⟨bA, cA⟩⟩
                exact ConcreteCategory.hom_ext _ _ fun x => Subtype.ext (by
                  have : ∀ (c : C.obj.obj.obj (op bA)) (s : F.obj.obj (op ⟨bA, c⟩)) (hc : c = cA),
                      (⟨cA, cast (congrArg (fun d => F.obj.obj (op ⟨bA, d⟩)) hc) s⟩ :
                        Σ d, F.obj.obj (op ⟨bA, d⟩)) = ⟨c, s⟩ := by
                    rintro c s rfl; rfl
                  exact this x.1.1 x.1.2 x.2)
              inv_hom_id := rfl })
          (fun {A B} α => by
            rcases A with ⟨⟨bA, cA⟩⟩; rcases B with ⟨⟨bB, cB⟩⟩
            have nat_sub : ∀ (s : F.obj.obj (op ⟨bA, cA⟩)),
                cast (congrArg (fun d => F.obj.obj (op ⟨bB, d⟩))
                  ((Φ.obj (mkObj F)).obj.map α ⟨⟨cA, s⟩, rfl⟩).2)
                  ((Φ.obj (mkObj F)).obj.map α ⟨⟨cA, s⟩, rfl⟩).1.2 =
                F.obj.map α s := fun s => by
              let P := mkObj F
              let y : P.carrier.obj.obj (op bB) :=
                P.carrier.obj.map α.unop.base.op ⟨cA, s⟩
              have hy : C.tgt.hom.app (op bB) α.unop.mor =
                  P.proj.hom.app (op bB) y := α.unop.tgt_eq
              let q : Σ f : C.mor.obj.obj (op bB),
                  F.obj.obj (op ⟨bB, C.tgt.hom.app (op bB) f⟩) :=
                (sheaf_type_pullback_exists J P.isPullback (op bB) α.unop.mor y hy).choose
              have hq := (sheaf_type_pullback_exists J P.isPullback (op bB)
                α.unop.mor y hy).choose_spec.1
              have step : ∀ (q' : Σ f : C.mor.obj.obj (op bB),
                    F.obj.obj (op ⟨bB, C.tgt.hom.app (op bB) f⟩))
                  (hs : C.src.hom.app (op bB) q'.1 = cB)
                  (hf : q'.1 = α.unop.mor)
                  (ht : (⟨C.tgt.hom.app (op bB) q'.1, q'.2⟩ : Σ c, F.obj.obj (op ⟨bB, c⟩)) =
                    ⟨C.obj.obj.map α.unop.base.op cA,
                      F.obj.map (cartLift J C (A := ⟨bA, cA⟩) α.unop.base).op s⟩),
                  cast (congrArg (fun c => F.obj.obj (op ⟨bB, c⟩)) hs)
                    (F.obj.map (vertHom J C q'.1 rfl rfl).op q'.2) = F.obj.map α s := by
                rintro ⟨f, t⟩ hs rfl ht
                rcases α with ⟨⟨b, m, hms, hmt⟩⟩
                dsimp at hs ht ⊢
                refine (@Eq.rec _ (C.src.hom.app (op bB) m)
                  (fun c₀ (hc₀ : C.src.hom.app (op bB) m = c₀) =>
                    ∀ (hms' : C.src.hom.app (op bB) m = c₀),
                      cast (congrArg (fun c => F.obj.obj (op ⟨bB, c⟩)) hc₀)
                        (F.obj.map (vertHom J C m rfl rfl).op t) =
                      F.obj.map (Opposite.op (show (⟨bB, c₀⟩ : GrothSite J C) ⟶ ⟨bA, cA⟩ from
                        ⟨b, m, hms', hmt⟩)) s)
                  (fun _ => ?_) cB hs) hms
                have h1 : ∀ (c₁ c₂ : C.obj.obj.obj (op bB)) (hc' : c₁ = c₂)
                    (t₁ : F.obj.obj (op ⟨bB, c₁⟩)) (t₂ : F.obj.obj (op ⟨bB, c₂⟩))
                    (vh₁ : (⟨bB, C.src.hom.app (op bB) m⟩ : GrothSite J C) ⟶ ⟨bB, c₁⟩)
                    (vh₂ : (⟨bB, C.src.hom.app (op bB) m⟩ : GrothSite J C) ⟶ ⟨bB, c₂⟩),
                    (⟨c₁, t₁⟩ : Σ c, F.obj.obj (op ⟨bB, c⟩)) = ⟨c₂, t₂⟩ →
                    vh₁.base = 𝟙 bB → vh₂.base = 𝟙 bB →
                    vh₁.mor = m → vh₂.mor = m →
                    F.obj.map vh₁.op t₁ = F.obj.map vh₂.op t₂ := by
                  rintro c _ rfl t₁ t₂ vh₁ vh₂ he hb₁ hb₂ hm₁ hm₂
                  cases he
                  rw [GrothHom_ext J C (hb₁.trans hb₂.symm) (hm₁.trans hm₂.symm)]
                change F.obj.map (vertHom J C m rfl rfl).op t = _
                rw [h1 _ _ hmt t _ (vertHom J C m rfl rfl) (vertHom J C m rfl hmt) ht rfl rfl rfl
                  rfl,
                  ← Functor.map_comp_apply, ← op_comp]
                exact congrArg (fun k => F.obj.map (Opposite.op k) s)
                  (hom_eq_vert_comp_cart J C _).symm
              exact step q ((congrArg (C.src.hom.app (op bB)) hq.1).trans α.unop.src_eq)
                hq.1 hq.2
            exact ConcreteCategory.hom_ext _ _ fun x =>
              (@Eq.rec _ cA (fun c₀ (h : cA = c₀) =>
                ∀ (s : F.obj.obj (op ⟨bA, c₀⟩)),
                  cast (congrArg (fun d => F.obj.obj (op ⟨bB, d⟩))
                    ((Φ.obj (mkObj F)).obj.map α ⟨⟨c₀, s⟩, h.symm⟩).2)
                    ((Φ.obj (mkObj F)).obj.map α ⟨⟨c₀, s⟩, h.symm⟩).1.2 =
                  F.obj.map α (cast (congrArg (fun d => F.obj.obj (op ⟨bA, d⟩)) h.symm) s))
                nat_sub x.1.1 (x.2 : x.1.1 = cA).symm) x.1.2))⟩⟩ }
  have : Φ.Full := hFull
  have : Φ.Faithful := hFaith
  have : Φ.EssSurj := hEss
  have : Φ.IsEquivalence := {}
  exact Φ.asEquivalence

theorem isGrothendieckTopos_internalPresheaf :
    IsGrothendieckTopos.{u} (InternalPresheaf C) :=
  ⟨GrothSite J C, inferInstance, grothTopology J C, ⟨internalPresheafEquivGrothSheaf J C⟩⟩

end GrothendieckConstruction

private lemma ip_id_hom {E : Type v} [Category.{u} E] {C : InternalCategory E}
    (P : InternalPresheaf C) : InternalPresheaf.Hom.hom (𝟙 P) = 𝟙 P.carrier := rfl

private lemma ip_comp_hom {E : Type v} [Category.{u} E] {C : InternalCategory E}
    {P Q R : InternalPresheaf C} (α : P ⟶ Q) (β : Q ⟶ R) : InternalPresheaf.Hom.hom (α ≫
      β) = α.hom ≫ β.hom := rfl

/-! ### Section 3: Locally connected morphism `π_! ⊣ π^*`, Frobenius reciprocity,
  and SDT lifting -/

section LiftSDT

variable {S : Type u} [SmallCategory S] (J : GrothendieckTopology S)
variable (C : InternalCategory (Sheaf J (Type u)))

private noncomputable def pmap {X Y A B : Sheaf J (Type u)} (f : X ⟶ Y) (g : A ⟶ B) :
    X ⨯ A ⟶ Y ⨯ B :=
  prod.lift (prod.fst ≫ f) (prod.snd ≫ g)

private lemma pmap_fst {X Y A B : Sheaf J (Type u)} (f : X ⟶ Y) (g : A ⟶ B) :
    pmap J f g ≫ prod.fst = prod.fst ≫ f := prod.lift_fst _ _

private lemma pmap_snd {X Y A B : Sheaf J (Type u)} (f : X ⟶ Y) (g : A ⟶ B) :
    pmap J f g ≫ prod.snd = prod.snd ≫ g := prod.lift_snd _ _

private lemma pmap_fst_assoc {X Y A B Z : Sheaf J (Type u)} (f : X ⟶ Y) (g : A ⟶ B) (h : Y ⟶ Z) :
    pmap J f g ≫ prod.fst ≫ h = (prod.fst ≫ f) ≫ h := by
  rw [← Category.assoc, pmap_fst]

private lemma pmap_snd_assoc {X Y A B Z : Sheaf J (Type u)} (f : X ⟶ Y) (g : A ⟶ B) (h : B ⟶ Z) :
    pmap J f g ≫ prod.snd ≫ h = (prod.snd ≫ g) ≫ h := by
  rw [← Category.assoc, pmap_snd]

private lemma isPullback_prod_right {X Y : Sheaf J (Type u)} (f : X ⟶ Y) (A : Sheaf J (Type u)) :
    IsPullback (prod.fst : X ⨯ A ⟶ X) (pmap J f (𝟙 A)) f (prod.fst : Y ⨯ A ⟶ Y) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (pmap_fst J f (𝟙 A)).symm
    (fun s => prod.lift s.fst (s.snd ≫ prod.snd))
    (fun _ => prod.lift_fst _ _)
    (fun s => prod.hom_ext
      (by rw [Category.assoc, pmap_fst, prod.lift_fst_assoc, s.condition])
      (by rw [Category.assoc, pmap_snd, Category.comp_id, prod.lift_snd]))
    (fun s m hm₁ hm₂ => prod.hom_ext
      (by rw [prod.lift_fst, hm₁])
      (by rw [prod.lift_snd, ← hm₂, Category.assoc, pmap_snd, Category.comp_id])))

private lemma isPullback_prod_ctx {P X Y Z : Sheaf J (Type u)} {f : P ⟶ X} {g : P ⟶ Y} {h : X ⟶ Z}
    {k : Y ⟶ Z} (hp : IsPullback f g h k) (A : Sheaf J (Type u)) :
    IsPullback (prod.fst ≫ f : P ⨯ A ⟶ X) (pmap J g (𝟙 A)) h (prod.fst ≫ k : Y ⨯ A ⟶ Z) :=
  by
  have hw : (prod.fst ≫ f : P ⨯ A ⟶ X) ≫ h = pmap J g (𝟙 A) ≫ prod.fst ≫ k := by
    rw [pmap_fst_assoc, Category.assoc, Category.assoc, hp.w]
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s => prod.lift (hp.lift s.fst (s.snd ≫ prod.fst) (by rw [Category.assoc, ← s.condition]))
      (s.snd ≫ prod.snd))
    (fun _ => by rw [prod.lift_fst_assoc, hp.lift_fst])
    (fun s => prod.hom_ext
      (by
        rw [Category.assoc, pmap_fst, prod.lift_fst_assoc, hp.lift_snd])
      (by
        rw [Category.assoc, pmap_snd, Category.comp_id, prod.lift_snd]))
    (fun s m hm₁ hm₂ => prod.hom_ext
      (hp.hom_ext
        (by rw [prod.lift_fst, hp.lift_fst, ← hm₁, Category.assoc])
        (by
          have h2 : m ≫ pmap J g (𝟙 A) = s.snd := hm₂
          rw [prod.lift_fst, hp.lift_snd, ← h2]
          exact ((Category.assoc m _ _).trans ((congrArg (m ≫
            ·) (pmap_fst J g (𝟙 A))).trans (Category.assoc _ _ _).symm)).symm))
      (by
        have h2 : m ≫ pmap J g (𝟙 A) = s.snd := hm₂
        rw [prod.lift_snd, ← h2, Category.assoc, pmap_snd, Category.comp_id])))

/-- The inverse-image functor `π^* : Sheaf J (Type u) ⥤ InternalPresheaf C` sending `A` to the
  constant internal
presheaf `C.obj ⨯ A`. -/
private lemma pmap_comp {X Y Z A B D : Sheaf J (Type u)}
    (f₁ : X ⟶ Y) (g₁ : A ⟶ B) (f₂ : Y ⟶ Z) (g₂ : B ⟶ D) :
    pmap J f₁ g₁ ≫ pmap J f₂ g₂ = pmap J (f₁ ≫ f₂) (g₁ ≫ g₂) :=
  prod.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg _ (pmap_fst J f₂ g₂)).trans
      ((pmap_fst_assoc J f₁ g₁ f₂).trans ((Category.assoc _ _ _).trans (pmap_fst J _ _).symm))))
    ((Category.assoc _ _ _).trans ((congrArg _ (pmap_snd J f₂ g₂)).trans
      ((pmap_snd_assoc J f₁ g₁ g₂).trans ((Category.assoc _ _ _).trans (pmap_snd J _ _).symm))))

private lemma plift_comp {W X A B : Sheaf J (Type u)} (h : W ⟶ X) (f : X ⟶ A) (g : X ⟶ B) :
    h ≫ prod.lift f g = prod.lift (h ≫ f) (h ≫ g) :=
  prod.hom_ext
    ((Category.assoc _ _ _).trans ((congrArg (h ≫
      ·) (prod.lift_fst f g)).trans (prod.lift_fst _ _).symm))
    ((Category.assoc _ _ _).trans ((congrArg (h ≫
      ·) (prod.lift_snd f g)).trans (prod.lift_snd _ _).symm))

noncomputable def piStar : Sheaf J (Type u) ⥤ InternalPresheaf C where
  obj A :=
    { carrier := C.obj ⨯ A
      proj := prod.fst
      actObj := C.mor ⨯ A
      actMor := prod.fst
      actVal := pmap J C.tgt (𝟙 A)
      isPullback := isPullback_prod_right J C.tgt A
      act := pmap J C.src (𝟙 A)
      act_proj := by rw [pmap_fst]
      id_act := fun {W} x a h1 h2 => prod.hom_ext
        (by
          rw [Category.assoc, pmap_fst, ← Category.assoc, h1, Category.assoc, Category.assoc,
            C.id_src, Category.comp_id])
        (by
          have h2' : a ≫ prod.snd = x ≫ prod.snd := by
            have e := congrArg (· ≫ prod.snd) h2
            rwa [Category.assoc, pmap_snd, Category.comp_id] at e
          rw [Category.assoc, pmap_snd, Category.comp_id, h2'])
      comp_act := fun {W} g f x gf fx g_fx gf_x h1 h2 h3 h4 h5 h6 h7 h8 => prod.hom_ext
        (by
          rw [Category.assoc, pmap_fst, Category.assoc, pmap_fst, ← Category.assoc, h7,
            Category.assoc, C.comp_src, ← Category.assoc, h1, ← Category.assoc, h5])
        (by
          have e8 : gf_x ≫ prod.snd = x ≫ prod.snd := by
            have e := congrArg (· ≫ prod.snd) h8
            rwa [Category.assoc, pmap_snd, Category.comp_id] at e
          have e6 : g_fx ≫ prod.snd = fx ≫ prod.snd := by
            have e := congrArg (· ≫ prod.snd) h6
            rwa [Category.assoc, pmap_snd, Category.comp_id, Category.assoc, pmap_snd,
              Category.comp_id] at e
          have e4 : fx ≫ prod.snd = x ≫ prod.snd := by
            have e := congrArg (· ≫ prod.snd) h4
            rwa [Category.assoc, pmap_snd, Category.comp_id] at e
          rw [Category.assoc, pmap_snd, Category.comp_id, Category.assoc, pmap_snd,
            Category.comp_id, e8, e6, e4]) }
  map {A B} φ :=
    { hom := pmap J (𝟙 C.obj) φ
      hom_proj := by dsimp; rw [pmap_fst, Category.comp_id]
      hom_act := fun qx hqm hqv => prod.hom_ext
        (by dsimp
            have hm' : qx ≫ prod.fst = prod.fst := hqm
            simp only [Category.assoc, pmap_fst, Category.comp_id]
            rw [← Category.assoc, hm'])
        (by
          have e := congrArg (· ≫ prod.snd) hqv
          dsimp at e ⊢
          rw [Category.assoc, pmap_snd, Category.comp_id, Category.assoc, pmap_snd,
            pmap_snd_assoc, Category.comp_id] at e
          rw [Category.assoc, pmap_snd, pmap_snd_assoc, Category.comp_id, ← e,
            Category.assoc, pmap_snd, Category.comp_id]) }
  map_id A := InternalPresheafHom_ext (prod.hom_ext
    (by change pmap J (𝟙 C.obj) (𝟙 A) ≫ prod.fst = 𝟙 (C.obj ⨯ A) ≫ prod.fst
        rw [pmap_fst, Category.comp_id, Category.id_comp])
    (by change pmap J (𝟙 C.obj) (𝟙 A) ≫ prod.snd = 𝟙 (C.obj ⨯ A) ≫ prod.snd
        rw [pmap_snd, Category.comp_id, Category.id_comp]))
  map_comp {A B D} α β := InternalPresheafHom_ext (prod.hom_ext
    (by change pmap J (𝟙 C.obj) (α ≫ β) ≫ prod.fst =
          (pmap J (𝟙 C.obj) α ≫ pmap J (𝟙 C.obj) β) ≫ prod.fst
        rw [pmap_fst, Category.comp_id, Category.assoc, pmap_fst, Category.comp_id,
          pmap_fst, Category.comp_id])
    (by change pmap J (𝟙 C.obj) (α ≫ β) ≫ prod.snd =
          (pmap J (𝟙 C.obj) α ≫ pmap J (𝟙 C.obj) β) ≫ prod.snd
        rw [pmap_snd, Category.assoc, pmap_snd, pmap_snd_assoc, Category.assoc]))
/-- The left adjoint `π_! : InternalPresheaf C ⥤ Sheaf J (Type u)` taking connected components
  (colimit)
`coequalizer P.actVal P.act`. -/
noncomputable def piShriek : InternalPresheaf C ⥤ Sheaf J (Type u) where
  obj P := coequalizer P.actVal P.act
  map {P Q} α :=
    let hq : P.actMor ≫ C.tgt = (P.actVal ≫ α.hom) ≫ Q.proj := by
      rw [Category.assoc, α.hom_proj, P.isPullback.w]
    let qx : P.actObj ⟶ Q.actObj := Q.isPullback.lift P.actMor (P.actVal ≫ α.hom) hq
    coequalizer.desc (α.hom ≫ coequalizer.π Q.actVal Q.act) (by
      calc (P.actVal ≫ α.hom) ≫ coequalizer.π Q.actVal Q.act
          = (qx ≫ Q.actVal) ≫ coequalizer.π Q.actVal Q.act := by
            rw [Q.isPullback.lift_snd]
        _ = qx ≫ Q.act ≫ coequalizer.π Q.actVal Q.act := by
            rw [Category.assoc, coequalizer.condition]
        _ = (P.act ≫ α.hom) ≫ coequalizer.π Q.actVal Q.act := by
            rw [← Category.assoc, ← α.hom_act qx (Q.isPullback.lift_fst _ _ hq)
              (Q.isPullback.lift_snd _ _ hq)])
  map_id P := coequalizer.hom_ext (by simp [ip_id_hom])
  map_comp {X Y Z} α β := coequalizer.hom_ext (by
    have h1 : ∀ w, coequalizer.π X.actVal X.act ≫
        coequalizer.desc ((α.hom ≫ β.hom) ≫ coequalizer.π Z.actVal Z.act) w =
        (α.hom ≫ β.hom) ≫ coequalizer.π Z.actVal Z.act := coequalizer.π_desc _
    have hβ : ∀ w, coequalizer.π Y.actVal Y.act ≫
        coequalizer.desc (β.hom ≫ coequalizer.π Z.actVal Z.act) w =
        β.hom ≫ coequalizer.π Z.actVal Z.act := coequalizer.π_desc _
    have hα : ∀ w, coequalizer.π X.actVal X.act ≫
        coequalizer.desc (α.hom ≫ coequalizer.π Y.actVal Y.act) w =
        α.hom ≫ coequalizer.π Y.actVal Y.act := coequalizer.π_desc _
    exact (h1 _).trans ((Category.assoc α.hom β.hom _).trans
      ((congrArg (α.hom ≫ ·) (hβ _).symm).trans
        (((Category.assoc α.hom _ _).symm.trans
          (congrArg (· ≫ _) (hα _).symm)).trans (Category.assoc _ _ _)))))

/-- Bijection between morphisms `P ⟶ piStar A` and invariant morphisms `P.carrier ⟶ A`. -/
noncomputable def homToPiStarEquiv (P : InternalPresheaf C) (A : Sheaf J (Type u)) :
    (P ⟶ (piStar J C).obj A) ≃ {k : P.carrier ⟶ A // P.actVal ≫ k = P.act ≫ k} where
  toFun α :=
    ⟨α.hom ≫ prod.snd, by
      let qx : P.actObj ⟶ C.mor ⨯ A := prod.lift P.actMor (P.actVal ≫ α.hom ≫ prod.snd)
      have hpr : α.hom ≫ prod.fst = P.proj := α.hom_proj
      have hact := α.hom_act qx (prod.lift_fst _ _) (prod.hom_ext
        (by dsimp [qx, piStar]
            calc (prod.lift P.actMor _ ≫ pmap J C.tgt (𝟙 A)) ≫ prod.fst
                = P.actMor ≫ C.tgt := by rw [Category.assoc, pmap_fst, prod.lift_fst_assoc]
              _ = P.actVal ≫ α.hom ≫ prod.fst := by rw [P.isPullback.w, hpr]
              _ = _ := (Category.assoc _ _ _).symm)
        (by dsimp [qx, piStar]
            rw [Category.assoc, pmap_snd, Category.comp_id, prod.lift_snd, Category.assoc]))
      have ha := congrArg (· ≫ prod.snd) hact
      dsimp [qx, piStar] at ha
      rw [Category.assoc, Category.assoc, pmap_snd, Category.comp_id, prod.lift_snd] at ha
      exact ha.symm⟩
  invFun k :=
    { hom := prod.lift P.proj k.1
      hom_proj := prod.lift_fst _ _
      hom_act := fun qx hqm hqv => prod.hom_ext
        (by have h1 : (P.act ≫ prod.lift P.proj k.1) ≫ prod.fst = P.actMor ≫ C.src := by
              rw [Category.assoc, prod.lift_fst, P.act_proj]
            have h2 : (qx ≫ pmap J C.src (𝟙 A)) ≫ prod.fst = P.actMor ≫ C.src :=
              (Category.assoc qx _ _).trans ((congrArg (qx ≫ ·) (pmap_fst J C.src (𝟙 A))).trans
                ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ C.src) hqm)))
            exact h1.trans h2.symm)
        (by
          have hq_s : ∀ (v : C.mor ⟶ C.obj), (qx ≫ pmap J v (𝟙 A)) ≫ prod.snd = qx ≫ prod.snd :=
            fun v => (Category.assoc qx _ _).trans
              ((congrArg (qx ≫ ·) (pmap_snd J v (𝟙 A))).trans (congrArg _ (Category.comp_id _)))
          have e3 : qx ≫ prod.snd = P.actVal ≫ k.1 :=
            (hq_s C.tgt).symm.trans ((congrArg (· ≫ prod.snd) hqv).trans
              ((Category.assoc _ _ _).trans (congrArg _ (prod.lift_snd _ _))))
          exact (Category.assoc P.act _ _).trans ((congrArg _ (prod.lift_snd _ _)).trans
            (k.2.symm.trans (e3.symm.trans (hq_s C.src).symm)))) }
  left_inv α := InternalPresheafHom_ext (prod.hom_ext
    (by dsimp; rw [prod.lift_fst]; exact α.hom_proj.symm)
    (by dsimp; exact prod.lift_snd _ _))
  right_inv k := Subtype.ext (prod.lift_snd _ _)

noncomputable def piShriekHomEquiv (P : InternalPresheaf C) (A : Sheaf J (Type u)) :
    ((piShriek J C).obj P ⟶ A) ≃ (P ⟶ (piStar J C).obj A) where
  toFun f := (homToPiStarEquiv J C P A).symm
    ⟨coequalizer.π P.actVal P.act ≫ f, by
      dsimp [piShriek] at f
      rw [← Category.assoc, ← Category.assoc, coequalizer.condition P.actVal P.act]⟩
  invFun α :=
    let k := homToPiStarEquiv J C P A α
    coequalizer.desc k.1 k.2
  left_inv f := coequalizer.hom_ext (by
    dsimp [homToPiStarEquiv]; rw [coequalizer.π_desc]; exact prod.lift_snd _ _)
  right_inv α := (homToPiStarEquiv J C P A).injective (Subtype.ext (by
    exact (prod.lift_snd _ _).trans (coequalizer.π_desc _ _)))

noncomputable def prodPiStarObj (P : InternalPresheaf C) (A : Sheaf J (Type u)) :
    InternalPresheaf C where
  carrier := P.carrier ⨯ A
  proj := prod.fst ≫ P.proj
  actObj := P.actObj ⨯ A
  actMor := prod.fst ≫ P.actMor
  actVal := pmap J P.actVal (𝟙 A)
  isPullback := isPullback_prod_ctx J P.isPullback A
  act := pmap J P.act (𝟙 A)
  act_proj := by rw [pmap_fst_assoc, Category.assoc, P.act_proj, Category.assoc]
  id_act := fun {W} x a h1 h2 => prod.hom_ext
    (by
      have h2f : (a ≫ prod.fst) ≫ P.actVal = x ≫ prod.fst := by
        rw [Category.assoc, ← pmap_fst J P.actVal (𝟙 A), ← Category.assoc, h2]
      rw [Category.assoc, pmap_fst, ← Category.assoc]
      exact P.id_act (x ≫ prod.fst) (a ≫ prod.fst) (by rwa [← Category.assoc] at h1) h2f)
    (by
      have h2s := congrArg (· ≫ prod.snd) h2
      rw [Category.assoc, pmap_snd, Category.comp_id] at h2s
      rw [Category.assoc, pmap_snd, Category.comp_id, h2s])
  comp_act := fun {W} g f x gf fx g_fx gf_x h1 h2 h3 h4 h5 h6 h7 h8 => prod.hom_ext
    (by
      have fst_of : ∀ {Z : Sheaf J (Type u)} {u : W ⟶ P.actObj ⨯ A} {v : P.actObj ⟶ Z}
          {r : W ⟶ Z ⨯ A}, u ≫ pmap J v (𝟙 A) = r → (u ≫ prod.fst) ≫ v = r ≫ prod.fst :=
        fun hu => by rw [Category.assoc, ← pmap_fst J _ (𝟙 A), ← Category.assoc, hu]
      have h6f : (g_fx ≫ prod.fst) ≫ P.actVal = (fx ≫ prod.fst) ≫ P.act := by
        rw [fst_of h6, Category.assoc, pmap_fst, Category.assoc]
      have hc := P.comp_act g f (x ≫ prod.fst) gf (fx ≫ prod.fst) (g_fx ≫ prod.fst)
        (gf_x ≫ prod.fst) h1 h2 (by rwa [← Category.assoc] at h3) (fst_of h4)
        (by rwa [← Category.assoc] at h5) h6f (by rwa [← Category.assoc] at h7) (fst_of h8)
      rw [Category.assoc, pmap_fst, Category.assoc, pmap_fst, ← Category.assoc, hc,
        Category.assoc])
    (by
      have snd_of : ∀ {Z : Sheaf J (Type u)} {u : W ⟶ P.actObj ⨯ A} {v : P.actObj ⟶ Z}
          {r : W ⟶ Z ⨯ A}, u ≫ pmap J v (𝟙 A) = r → u ≫ prod.snd = r ≫ prod.snd :=
        fun hu => by rw [← hu, Category.assoc, pmap_snd, Category.comp_id]
      rw [Category.assoc, pmap_snd, Category.comp_id, Category.assoc, pmap_snd, Category.comp_id,
        snd_of h8, snd_of h6, Category.assoc, pmap_snd, Category.comp_id, snd_of h4])

noncomputable def prodPiStarFst (P : InternalPresheaf C) (A : Sheaf J (Type u)) :
    prodPiStarObj J C P A ⟶ P where
  hom := prod.fst
  hom_proj := rfl
  hom_act := fun qx hqm hqv => by
    have hqx : qx = prod.fst := P.isPullback.hom_ext hqm
      (hqv.trans (pmap_fst J P.actVal (𝟙 A)))
    dsimp [prodPiStarObj]; rw [hqx, pmap_fst]

noncomputable def prodPiStarSnd (P : InternalPresheaf C) (A : Sheaf J (Type u)) :
    prodPiStarObj J C P A ⟶ (piStar J C).obj A where
  hom := pmap J P.proj (𝟙 A)
  hom_proj := pmap_fst J P.proj (𝟙 A)
  hom_act := fun qx hqm hqv => prod.hom_ext
    (by
      have h1 : (pmap J P.act (𝟙 A) ≫ pmap J P.proj (𝟙 A)) ≫ prod.fst =
          (prod.fst ≫ P.actMor) ≫ C.src := by
        rw [Category.assoc, pmap_fst, pmap_fst_assoc, Category.assoc, P.act_proj, Category.assoc]
      have h2 : (qx ≫ pmap J C.src (𝟙 A)) ≫ prod.fst = (prod.fst ≫ P.actMor) ≫ C.src :=
        (Category.assoc qx _ _).trans ((congrArg (qx ≫ ·) (pmap_fst J C.src (𝟙 A))).trans
          ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ C.src) hqm)))
      exact h1.trans h2.symm)
    (by
      have hq_s : ∀ (v : C.mor ⟶ C.obj), (qx ≫ pmap J v (𝟙 A)) ≫ prod.snd = qx ≫ prod.snd :=
        fun v => (Category.assoc qx _ _).trans
          ((congrArg (qx ≫ ·) (pmap_snd J v (𝟙 A))).trans (congrArg _ (Category.comp_id _)))
      have hp_s : ∀ (v : P.actObj ⟶ P.carrier),
          (pmap J v (𝟙 A) ≫ pmap J P.proj (𝟙 A)) ≫ prod.snd = prod.snd := fun v => by
        rw [Category.assoc, pmap_snd, Category.comp_id, pmap_snd, Category.comp_id]
      have e1 : qx ≫ prod.snd = prod.snd :=
        (hq_s C.tgt).symm.trans ((congrArg (· ≫ prod.snd) hqv).trans (hp_s P.actVal))
      exact (hp_s P.act).symm.symm.trans (e1.symm.trans (hq_s C.src).symm))

noncomputable def prodPiStarIsLimit (P : InternalPresheaf C) (A : Sheaf J (Type u)) :
    IsLimit (BinaryFan.mk (prodPiStarFst J C P A) (prodPiStarSnd J C P A)) :=
  BinaryFan.IsLimit.mk _
    (fun {T} l r =>
      { hom := prod.lift l.hom (r.hom ≫ prod.snd)
        hom_proj := by change prod.lift l.hom (r.hom ≫ prod.snd) ≫ prod.fst ≫ P.proj = T.proj
                       rw [prod.lift_fst_assoc, l.hom_proj]
        hom_act := fun qx hqm hqv => prod.hom_ext
          (by
            have h1 : (qx ≫ prod.fst) ≫ P.actMor = T.actMor := by
              exact (Category.assoc qx prod.fst P.actMor).trans hqm
            have h2 : (qx ≫ prod.fst) ≫ P.actVal = T.actVal ≫ l.hom :=
              (Category.assoc qx prod.fst P.actVal).trans
                ((congrArg (qx ≫ ·) (pmap_fst J P.actVal (𝟙 A)).symm).trans
                  ((Category.assoc qx _ _).symm.trans ((congrArg (· ≫ prod.fst) hqv).trans
                    ((Category.assoc _ _ _).trans (congrArg _ (prod.lift_fst _ _))))))
            have hR : (qx ≫ pmap J P.act (𝟙 A)) ≫ prod.fst = (qx ≫ prod.fst) ≫ P.act :=
              (Category.assoc qx _ _).trans
                ((congrArg (qx ≫ ·) (pmap_fst J P.act (𝟙 A))).trans (Category.assoc _ _ _).symm)
            exact (Category.assoc T.act _ _).trans
              ((congrArg _ (prod.lift_fst _ _)).trans
                ((l.hom_act (qx ≫ prod.fst) h1 h2).trans hR.symm)))
          (by
            have hr : T.actVal ≫ r.hom ≫ prod.snd = T.act ≫ r.hom ≫ prod.snd :=
              (homToPiStarEquiv J C T A r).2
            have hq_snd : ∀ (v : P.actObj ⟶ P.carrier),
                (qx ≫ pmap J v (𝟙 A)) ≫ prod.snd = qx ≫ prod.snd := fun v =>
              (Category.assoc qx _ _).trans
                ((congrArg (qx ≫ ·) (pmap_snd J v (𝟙 A))).trans
                  (congrArg (qx ≫ ·) (Category.comp_id _)))
            have e : qx ≫ prod.snd = T.actVal ≫ r.hom ≫ prod.snd :=
              (hq_snd P.actVal).symm.trans ((congrArg (· ≫ prod.snd) hqv).trans
                ((Category.assoc T.actVal _ _).trans (congrArg _ (prod.lift_snd _ _))))
            exact (Category.assoc T.act _ _).trans ((congrArg _ (prod.lift_snd _ _)).trans
              (hr.symm.trans (e.symm.trans (hq_snd P.act).symm)))) })
    (fun _ _ => InternalPresheafHom_ext (prod.lift_fst _ _))
    (fun l r => InternalPresheafHom_ext (prod.hom_ext
      (by change (prod.lift l.hom (r.hom ≫ prod.snd) ≫ pmap J P.proj (𝟙 A)) ≫ prod.fst =
            r.hom ≫ prod.fst
          rw [Category.assoc, pmap_fst, prod.lift_fst_assoc, l.hom_proj]; exact r.hom_proj.symm)
      (by change (prod.lift l.hom (r.hom ≫ prod.snd) ≫ pmap J P.proj (𝟙 A)) ≫ prod.snd =
            r.hom ≫ prod.snd
          rw [Category.assoc, pmap_snd, Category.comp_id, prod.lift_snd])))
    (fun l r m hm₁ hm₂ => InternalPresheafHom_ext (prod.hom_ext
      (by rw [prod.lift_fst]; exact congrArg InternalPresheaf.Hom.hom hm₁)
      (by
        refine (Eq.trans ?_ (congrArg (fun k => k.hom ≫ prod.snd) hm₂)).trans
          (prod.lift_snd l.hom (r.hom ≫ prod.snd)).symm
        exact ((Category.assoc m.hom _ _).trans ((congrArg (m.hom ≫ ·)
          (pmap_snd J P.proj (𝟙 A))).trans (congrArg (m.hom ≫ ·) (Category.comp_id _)))).symm)))

private noncomputable def tensorSwapIso (A X : Sheaf J (Type u)) :
    MonoidalCategory.tensorObj A X ≅ X ⨯ A where
  hom := prod.lift (CartesianMonoidalCategory.snd A X) (CartesianMonoidalCategory.fst A X)
  inv := CartesianMonoidalCategory.lift prod.snd prod.fst
  hom_inv_id := CartesianMonoidalCategory.hom_ext _ _
    (by rw [Category.assoc, CartesianMonoidalCategory.lift_fst, prod.lift_snd, Category.id_comp])
    (by rw [Category.assoc, CartesianMonoidalCategory.lift_snd, prod.lift_fst, Category.id_comp])
  inv_hom_id := prod.hom_ext
    (by rw [Category.assoc, prod.lift_fst, CartesianMonoidalCategory.lift_snd, Category.id_comp])
    (by rw [Category.assoc, prod.lift_snd, CartesianMonoidalCategory.lift_fst, Category.id_comp])

noncomputable def tensorProdIso (B A : Sheaf J (Type u)) :
    MonoidalCategory.tensorObj B A ≅ B ⨯ A :=
  tensorSwapIso J B A ≪≫ prod.braiding A B

lemma tensorProdIso_whisker (B : Sheaf J (Type u)) {A₁ A₂ : Sheaf J (Type u)} (k : A₁ ⟶ A₂) :
    MonoidalCategory.whiskerLeft B k ≫ (tensorProdIso J B A₂).hom =
      (tensorProdIso J B A₁).hom ≫ pmap J (𝟙 B) k := by
  have hf := CartesianMonoidalCategory.whiskerLeft_fst B k
  have hs := CartesianMonoidalCategory.whiskerLeft_snd B k
  have h1 : ∀ (X : Sheaf J (Type u)),
      (tensorProdIso J B X).hom ≫ prod.fst = CartesianMonoidalCategory.fst B X := fun X => by
    dsimp [tensorProdIso, tensorSwapIso]
    rw [Category.assoc, prod.braiding_hom, prod.lift_fst, prod.lift_snd]
  have h2 : ∀ (X : Sheaf J (Type u)),
      (tensorProdIso J B X).hom ≫ prod.snd = CartesianMonoidalCategory.snd B X := fun X => by
    dsimp [tensorProdIso, tensorSwapIso]
    rw [Category.assoc, prod.braiding_hom, prod.lift_snd, prod.lift_fst]
  exact prod.hom_ext
    (((Category.assoc _ _ _).trans ((congrArg _ (h1 A₂)).trans hf)).trans
      ((Category.assoc _ _ _).trans ((congrArg _ (pmap_fst J _ _)).trans
        ((congrArg _ (Category.comp_id _)).trans (h1 A₁)))).symm)
    (((Category.assoc _ _ _).trans ((congrArg _ (h2 A₂)).trans hs)).trans
      ((Category.assoc _ _ _).trans ((congrArg _ (pmap_snd J _ _)).trans
        ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ k) (h2 A₁))))).symm)

noncomputable def frobeniusIso (P : InternalPresheaf C) (A : Sheaf J (Type u)) :
    (piShriek J C).obj (prodPiStarObj J C P A) ≅ (piShriek J C).obj P ⨯ A := by
  let c' : Cofork (pmap J P.actVal (𝟙 A)) (pmap J P.act (𝟙 A)) :=
    Cofork.ofπ (pmap J (coequalizer.π P.actVal P.act) (𝟙 A)) (prod.hom_ext
      (by rw [Category.assoc, pmap_fst, pmap_fst_assoc, Category.assoc,
            coequalizer.condition P.actVal P.act, Category.assoc, pmap_fst, pmap_fst_assoc,
            Category.assoc])
      (by rw [Category.assoc, pmap_snd, Category.comp_id, pmap_snd, Category.comp_id,
            Category.assoc, pmap_snd, Category.comp_id, pmap_snd, Category.comp_id]))
  have swap_nat : ∀ {X Y : Sheaf J (Type u)} (f : X ⟶ Y),
      MonoidalCategory.whiskerLeft A f ≫ (tensorSwapIso J A Y).hom =
        (tensorSwapIso J A X).hom ≫ pmap J f (𝟙 A) := fun {X Y} f => prod.hom_ext
    (by rw [Category.assoc, Category.assoc, pmap_fst]
        change MonoidalCategory.whiskerLeft A f ≫
            prod.lift (CartesianMonoidalCategory.snd A Y) (CartesianMonoidalCategory.fst A Y) ≫
            prod.fst =
          prod.lift (CartesianMonoidalCategory.snd A X) (CartesianMonoidalCategory.fst A X) ≫
            prod.fst ≫ f
        rw [prod.lift_fst, prod.lift_fst_assoc]
        exact CartesianMonoidalCategory.whiskerLeft_snd A f)
    (by rw [Category.assoc, Category.assoc, pmap_snd, Category.comp_id]
        change MonoidalCategory.whiskerLeft A f ≫
            prod.lift (CartesianMonoidalCategory.snd A Y) (CartesianMonoidalCategory.fst A Y) ≫
            prod.snd =
          prod.lift (CartesianMonoidalCategory.snd A X) (CartesianMonoidalCategory.fst A X) ≫
            prod.snd
        rw [prod.lift_snd, prod.lift_snd]
        exact CartesianMonoidalCategory.whiskerLeft_fst A f)
  have hc' : IsColimit c' :=
    Cofork.IsColimit.mk _
      (fun s => (tensorSwapIso J A _).inv ≫ MonoidalClosed.uncurry
        (coequalizer.desc (MonoidalClosed.curry ((tensorSwapIso J A P.carrier).hom ≫ s.π)) (by
          apply MonoidalClosed.uncurry_injective
          have huc : ∀ (v : P.actObj ⟶ P.carrier),
              MonoidalClosed.uncurry (v ≫ MonoidalClosed.curry ((tensorSwapIso J A P.carrier).hom ≫
                s.π)) =
                (tensorSwapIso J A P.actObj).hom ≫ pmap J v (𝟙 A) ≫ s.π := fun v => by
            rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
              ← Category.assoc, swap_nat, Category.assoc]
          have hsc : pmap J P.actVal (𝟙 A) ≫ s.π = pmap J P.act (𝟙 A) ≫ s.π := s.condition
          rw [huc P.actVal, huc P.act, hsc])))
      (fun s => by
        have hb : pmap J (coequalizer.π P.actVal P.act) (𝟙 A) ≫ (tensorSwapIso J A _).inv =
            (tensorSwapIso J A P.carrier).inv ≫
              MonoidalCategory.whiskerLeft A (coequalizer.π P.actVal P.act) :=
          CartesianMonoidalCategory.hom_ext _ _
            (by have hl := CartesianMonoidalCategory.lift_fst (f := (prod.snd : _ ⨯ A ⟶ A))
                  (g := (prod.fst : _ ⨯ A ⟶ (piShriek J C).obj P))
                have hr := CartesianMonoidalCategory.lift_fst (f := (prod.snd : P.carrier ⨯ A ⟶ A))
                  (g := (prod.fst : P.carrier ⨯ A ⟶ P.carrier))
                have hw :=
                    CartesianMonoidalCategory.whiskerLeft_fst A (coequalizer.π P.actVal P.act)
                exact (Category.assoc _ _ _).trans ((congrArg _ hl).trans
                  ((pmap_snd J _ _).trans ((Category.comp_id _).trans
                    (hr.symm.trans ((congrArg _ hw.symm).trans (Category.assoc _ _ _).symm))))))
            (by have hl := CartesianMonoidalCategory.lift_snd (f := (prod.snd : _ ⨯ A ⟶ A))
                  (g := (prod.fst : _ ⨯ A ⟶ (piShriek J C).obj P))
                have hr := CartesianMonoidalCategory.lift_snd (f := (prod.snd : P.carrier ⨯ A ⟶ A))
                  (g := (prod.fst : P.carrier ⨯ A ⟶ P.carrier))
                have hw :=
                    CartesianMonoidalCategory.whiskerLeft_snd A (coequalizer.π P.actVal P.act)
                exact (Category.assoc _ _ _).trans ((congrArg _ hl).trans
                  ((pmap_fst J _ _).trans ((congrArg (· ≫ _) hr.symm).trans
                    ((Category.assoc _ _ _).trans ((congrArg _ hw.symm).trans
                      (Category.assoc _ _ _).symm))))))
        dsimp [c']
        rw [← Category.assoc _ (tensorSwapIso J A _).inv, hb, Category.assoc,
          ← MonoidalClosed.uncurry_natural_left,
          coequalizer.π_desc, MonoidalClosed.uncurry_curry, Iso.inv_hom_id_assoc])
      (fun s m hm => by
        apply (cancel_epi (tensorSwapIso J A _).hom).mp
        rw [← Category.assoc (tensorSwapIso J A _).hom, (tensorSwapIso J A _).hom_inv_id,
          Category.id_comp]
        apply MonoidalClosed.curry_injective
        apply coequalizer.hom_ext
        rw [MonoidalClosed.curry_uncurry, coequalizer.π_desc]
        apply MonoidalClosed.uncurry_injective
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_curry, ← Category.assoc, swap_nat, Category.assoc]
        exact congrArg ((tensorSwapIso J A P.carrier).hom ≫ ·) hm)
  exact (colimit.isColimit (parallelPair (prodPiStarObj J C P A).actVal
    (prodPiStarObj J C P A).act)).coconePointUniqueUpToIso hc'

lemma frobeniusIso_π (P : InternalPresheaf C) (A : Sheaf J (Type u)) :
    coequalizer.π (prodPiStarObj J C P A).actVal (prodPiStarObj J C P A).act ≫
      (frobeniusIso J C P A).hom =
    pmap J (coequalizer.π P.actVal P.act) (𝟙 A) :=
  colimit.comp_coconePointUniqueUpToIso_hom _ WalkingParallelPair.one

noncomputable def pullbackAlongPiStar {P : InternalPresheaf C} {A B : Sheaf J (Type u)}
    (k : P.carrier ⟶ B) (hk : P.actVal ≫ k = P.act ≫ k) (f : A ⟶ B) :
    InternalPresheaf C :=
  let U₀ : Sheaf J (Type u) := pullback k f
  let m₀ : U₀ ⟶ P.carrier := pullback.fst k f
  let u₀ : U₀ ⟶ A := pullback.snd k f
  let AU : Sheaf J (Type u) := pullback (P.actVal ≫ k) f
  let q₀ : AU ⟶ P.actObj := pullback.fst (P.actVal ≫ k) f
  let v₀ : AU ⟶ A := pullback.snd (P.actVal ≫ k) f
  let aMor : AU ⟶ C.mor := q₀ ≫ P.actMor
  let aVal : AU ⟶ U₀ := pullback.lift (q₀ ≫ P.actVal) v₀
    (by rw [Category.assoc]; exact pullback.condition)
  let aAct : AU ⟶ U₀ := pullback.lift (q₀ ≫ P.act) v₀
    (by rw [Category.assoc, ← hk]; exact pullback.condition)
  { carrier := U₀
    proj := m₀ ≫ P.proj
    actObj := AU
    actMor := aMor
    actVal := aVal
    isPullback := IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (by dsimp [aMor, aVal, m₀]
          rw [pullback.lift_fst_assoc, Category.assoc, P.isPullback.w, Category.assoc])
      (fun s => pullback.lift
        (P.isPullback.lift s.fst (s.snd ≫ m₀) (by rw [Category.assoc, ← s.condition]))
        (s.snd ≫ u₀)
        (by dsimp [m₀, u₀]; rw [← Category.assoc, P.isPullback.lift_snd, Category.assoc,
              pullback.condition, Category.assoc]))
      (fun _ => by dsimp [aMor, q₀]; rw [pullback.lift_fst_assoc, P.isPullback.lift_fst])
      (fun _ => pullback.hom_ext
        ((Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_fst _ _ _)).trans
          ((pullback.lift_fst_assoc _ _ _ _).trans (P.isPullback.lift_snd _ _ _))))
        ((Category.assoc _ _ _).trans ((congrArg _ (pullback.lift_snd _ _ _)).trans
          (pullback.lift_snd _ _ _))))
      (fun s l hl₁ hl₂ => pullback.hom_ext
        (P.isPullback.hom_ext
          (by rw [pullback.lift_fst, P.isPullback.lift_fst, ← hl₁]; exact Category.assoc l q₀ _)
          (by rw [pullback.lift_fst, P.isPullback.lift_snd, ← hl₂]
              exact ((Category.assoc l aVal m₀).trans ((congrArg (l ≫ ·)
                (pullback.lift_fst _ _ _)).trans (Category.assoc l q₀ _).symm)).symm))
        (by rw [pullback.lift_snd, ← hl₂]
            exact ((Category.assoc l aVal u₀).trans (congrArg (l ≫
              ·) (pullback.lift_snd _ _ _))).symm)))
    act := aAct
    act_proj := by dsimp [aAct, aMor, m₀]
                   rw [pullback.lift_fst_assoc, Category.assoc, P.act_proj, Category.assoc]
    id_act := fun {W} x a h1 h2 => pullback.hom_ext
      (by
        have h1' : (a ≫ q₀) ≫ P.actMor = (x ≫ m₀) ≫ P.proj ≫ C.idMor := by
          rw [Category.assoc, show a ≫ q₀ ≫ P.actMor = _ from h1, Category.assoc, Category.assoc]
        have h2' : (a ≫ q₀) ≫ P.actVal = x ≫ m₀ := by
          have ha : q₀ ≫ P.actVal = aVal ≫ m₀ := (pullback.lift_fst _ _ _).symm
          rw [Category.assoc, ha, ← Category.assoc, h2]
        rw [Category.assoc, pullback.lift_fst, ← Category.assoc]
        exact P.id_act (x ≫ m₀) (a ≫ q₀) h1' h2')
      (by rw [Category.assoc, pullback.lift_snd, ← h2, Category.assoc, pullback.lift_snd])
    comp_act := fun {W} g f₁ x gf fx g_fx gf_x h1 h2 h3 h4 h5 h6 h7 h8 => pullback.hom_ext
      (by
        have fm : ∀ {t : W ⟶ AU} {r : W ⟶ C.mor}, t ≫ aMor = r → (t ≫ q₀) ≫ P.actMor = r :=
          fun h => (Category.assoc _ _ _).trans h
        have fv : ∀ {t : W ⟶ AU} {r : W ⟶ U₀}, t ≫ aVal = r → (t ≫ q₀) ≫ P.actVal = r ≫ m₀ :=
          fun {_ _} h => by
            have ha : q₀ ≫ P.actVal = aVal ≫ m₀ := (pullback.lift_fst _ _ _).symm
            rw [Category.assoc, ha, ← Category.assoc, h]
        have h6' : (g_fx ≫ q₀) ≫ P.actVal = (fx ≫ q₀) ≫ P.act := by
          rw [fv h6, Category.assoc, pullback.lift_fst, Category.assoc]
        rw [Category.assoc, pullback.lift_fst, Category.assoc, pullback.lift_fst,
          ← Category.assoc, ← Category.assoc]
        exact P.comp_act g f₁ (x ≫ m₀) gf (fx ≫ q₀) (g_fx ≫ q₀) (gf_x ≫ q₀)
          h1 h2 (fm h3) (fv h4) (fm h5) h6' (fm h7) (fv h8))
      (by
        have sv : ∀ {t : W ⟶ AU} {r : W ⟶ U₀}, t ≫ aVal = r → t ≫ v₀ = r ≫ u₀ :=
          fun h => by rw [← h, Category.assoc, pullback.lift_snd]
        rw [Category.assoc, pullback.lift_snd, Category.assoc, pullback.lift_snd,
          sv h8, sv h6, Category.assoc, pullback.lift_snd, sv h4]) }

noncomputable def pullbackAlongPiStarFst {P : InternalPresheaf C} {A B : Sheaf J (Type u)}
    (k : P.carrier ⟶ B) (hk : P.actVal ≫ k = P.act ≫ k) (f : A ⟶ B) :
    pullbackAlongPiStar J C k hk f ⟶ P where
  hom := pullback.fst k f
  hom_proj := rfl
  hom_act := fun qx hqm hqv => by
    have hqx : qx = pullback.fst (P.actVal ≫ k) f := P.isPullback.hom_ext hqm
      (hqv.trans (pullback.lift_fst _ _ _))
    dsimp [pullbackAlongPiStar]; rw [hqx, pullback.lift_fst]

noncomputable def pullbackAlongPiStarSnd {P : InternalPresheaf C} {A B : Sheaf J (Type u)}
    (k : P.carrier ⟶ B) (hk : P.actVal ≫ k = P.act ≫ k) (f : A ⟶ B) :
    pullbackAlongPiStar J C k hk f ⟶ (piStar J C).obj A :=
  (homToPiStarEquiv J C _ A).symm ⟨pullback.snd k f,
    (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm⟩

lemma pullbackAlongPiStar_isPullback {P : InternalPresheaf C} {A B : Sheaf J (Type u)}
    (k : P.carrier ⟶ B) (hk : P.actVal ≫ k = P.act ≫ k) (f : A ⟶ B) :
    IsPullback (pullbackAlongPiStarFst J C k hk f) (pullbackAlongPiStarSnd J C k hk f)
      ((homToPiStarEquiv J C P B).symm ⟨k, hk⟩) ((piStar J C).map f) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (InternalPresheafHom_ext (prod.hom_ext
      (by change (pullback.fst k f ≫ prod.lift P.proj k) ≫ prod.fst =
            (prod.lift (pullback.fst k f ≫ P.proj) (pullback.snd k f) ≫ pmap J (𝟙 C.obj) f) ≫
            prod.fst
          rw [Category.assoc, prod.lift_fst, Category.assoc, pmap_fst, Category.comp_id,
            prod.lift_fst])
      (by change (pullback.fst k f ≫ prod.lift P.proj k) ≫ prod.snd =
            (prod.lift (pullback.fst k f ≫ P.proj) (pullback.snd k f) ≫ pmap J (𝟙 C.obj) f) ≫
            prod.snd
          rw [Category.assoc, prod.lift_snd, Category.assoc, pmap_snd, prod.lift_snd_assoc,
            pullback.condition])))
    (fun s =>
      { hom := pullback.lift s.fst.hom (s.snd.hom ≫ prod.snd) (by
          have e := congrArg (fun q => q.hom ≫ prod.snd) s.condition
          change (s.fst.hom ≫ prod.lift P.proj k) ≫ prod.snd =
            (s.snd.hom ≫ pmap J (𝟙 C.obj) f) ≫ prod.snd at e
          calc s.fst.hom ≫ k = (s.fst.hom ≫ prod.lift P.proj k) ≫ prod.snd := by
                  rw [Category.assoc, prod.lift_snd]
            _ = (s.snd.hom ≫ pmap J (𝟙 C.obj) f) ≫ prod.snd := e
            _ = (s.snd.hom ≫ prod.snd) ≫ f :=
              (Category.assoc s.snd.hom _ _).trans ((congrArg _ (pmap_snd J _ _)).trans
                (Category.assoc _ _ _).symm))
        hom_proj := by dsimp [pullbackAlongPiStar]; rw [pullback.lift_fst_assoc, s.fst.hom_proj]
        hom_act := fun qx hqm hqv => pullback.hom_ext
          (by
            have h1 : (qx ≫ pullback.fst (P.actVal ≫ k) f) ≫ P.actMor = s.pt.actMor :=
              (Category.assoc _ _ _).trans hqm
            have h2 : (qx ≫ pullback.fst (P.actVal ≫ k) f) ≫ P.actVal = s.pt.actVal ≫ s.fst.hom :=
              (Category.assoc _ _ _).trans ((congrArg (qx ≫
                ·) (pullback.lift_fst _ _ _).symm).trans
                ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.fst k f) hqv).trans
                  ((Category.assoc _ _ _).trans (congrArg _ (pullback.lift_fst _ _ _))))))
            exact (Category.assoc s.pt.act _ _).trans ((congrArg _ (pullback.lift_fst _ _ _)).trans
              ((s.fst.hom_act _ h1 h2).trans ((Category.assoc _ _ _).trans
                ((congrArg (qx ≫ ·) (pullback.lift_fst _ _ _).symm).trans
                  (Category.assoc _ _ _).symm)))))
          (by
            have hsnd : s.pt.actVal ≫ s.snd.hom ≫ prod.snd = s.pt.act ≫ s.snd.hom ≫ prod.snd :=
              (homToPiStarEquiv J C s.pt A s.snd).2
            have e : qx ≫ pullback.snd (P.actVal ≫ k) f = s.pt.actVal ≫ s.snd.hom ≫ prod.snd :=
              (congrArg (qx ≫ ·) (pullback.lift_snd _ _ _).symm).trans
                ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ pullback.snd k f) hqv).trans
                  ((Category.assoc _ _ _).trans (congrArg _ (pullback.lift_snd _ _ _)))))
            have hr2 : (qx ≫ (pullbackAlongPiStar J C k hk f).act) ≫
                pullback.snd k f = qx ≫ pullback.snd (P.actVal ≫ k) f :=
              (Category.assoc _ _ _).trans (congrArg (qx ≫ ·) (pullback.lift_snd _ _ _))
            exact ((Category.assoc s.pt.act _ _).trans
              ((congrArg _ (pullback.lift_snd _ _ _)).trans hsnd.symm)).trans
              (e.symm.trans hr2.symm)) })
    (fun _ => InternalPresheafHom_ext (pullback.lift_fst _ _ _))
    (fun s => InternalPresheafHom_ext (prod.hom_ext
      (((Category.assoc _ _ _).trans (congrArg _ (prod.lift_fst _ _))).trans
        (((Category.assoc _ _ _).symm.trans (congrArg (· ≫
          P.proj) (pullback.lift_fst _ _ _))).trans
          (s.fst.hom_proj.trans s.snd.hom_proj.symm)))
      (((Category.assoc _ _ _).trans (congrArg _ (prod.lift_snd _ _))).trans
        (pullback.lift_snd _ _ _))))
    (fun s l hl₁ hl₂ => InternalPresheafHom_ext (pullback.hom_ext
      (by rw [pullback.lift_fst]; exact congrArg InternalPresheaf.Hom.hom hl₁)
      (by rw [pullback.lift_snd]
          have e := congrArg (fun q => q.hom ≫ prod.snd) hl₂
          have hl : (l ≫ pullbackAlongPiStarSnd J C k hk f).hom ≫ prod.snd =
              l.hom ≫ pullback.snd k f :=
            (Category.assoc l.hom _ _).trans (congrArg (l.hom ≫ ·) (prod.lift_snd _ _))
          exact hl.symm.trans e))))

/-- Forgetful functor `InternalPresheaf C ⥤ Sheaf J (Type u)` sends pullbacks along `π^* f` to
pullbacks. -/
lemma carrier_isPullback_of_piStar {U P : InternalPresheaf C} {A B : Sheaf J (Type u)}
    {m : U ⟶ P} {u : U ⟶ (piStar J C).obj A} {chi : P ⟶ (piStar J C).obj B} {f : A ⟶ B}
    (hp : IsPullback m u chi ((piStar J C).map f)) :
    IsPullback m.hom (u.hom ≫ prod.snd) (chi.hom ≫ prod.snd) f := by
  let k := homToPiStarEquiv J C P B chi
  have hchi : chi = (homToPiStarEquiv J C P B).symm k :=
    ((homToPiStarEquiv J C P B).symm_apply_apply chi).symm
  have hp₀ := pullbackAlongPiStar_isPullback J C k.1 k.2 f
  rw [← hchi] at hp₀
  let iso : U ≅ pullbackAlongPiStar J C k.1 k.2 f :=
    IsLimit.conePointUniqueUpToIso hp.isLimit hp₀.isLimit
  have hm : iso.hom.hom ≫ pullback.fst _ _ = m.hom :=
    congrArg InternalPresheaf.Hom.hom
      (IsLimit.conePointUniqueUpToIso_hom_comp hp.isLimit hp₀.isLimit WalkingCospan.left)
  have hu : iso.hom.hom ≫ pullback.snd k.1 f = u.hom ≫ prod.snd := by
    have hcomp := congrArg (fun q => q.hom ≫ prod.snd)
      (IsLimit.conePointUniqueUpToIso_hom_comp hp.isLimit hp₀.isLimit WalkingCospan.right)
    have hlhs : (iso.hom ≫ pullbackAlongPiStarSnd J C k.1 k.2 f).hom ≫ prod.snd =
        iso.hom.hom ≫ pullback.snd k.1 f :=
      (Category.assoc iso.hom.hom _ _).trans (congrArg (iso.hom.hom ≫ ·) (prod.lift_snd _ _))
    exact hlhs.symm.trans hcomp
  have : IsIso iso.hom.hom :=
    ⟨iso.inv.hom, congrArg InternalPresheaf.Hom.hom iso.hom_inv_id,
      congrArg InternalPresheaf.Hom.hom iso.inv_hom_id⟩
  have hstd : IsPullback (pullback.fst k.1 f) (pullback.snd k.1 f) k.1 f :=
    IsPullback.of_hasPullback k.1 f
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (by have h1 := congrArg (· ≫ k.1) hm.symm
        have h2 := congrArg (· ≫ f) hu.symm
        exact h1.trans ((Category.assoc _ _ _).trans ((congrArg (iso.hom.hom ≫
          ·) hstd.w).trans ((Category.assoc _ _ _).symm.trans h2.symm))))
    (fun s => hstd.lift s.fst s.snd s.condition ≫ iso.inv.hom)
    (fun s => by
      have hinv : iso.inv.hom ≫ iso.hom.hom = 𝟙 (pullback k.1 f) :=
        congrArg InternalPresheaf.Hom.hom iso.inv_hom_id
      have : iso.inv.hom ≫ m.hom = pullback.fst k.1 f := by
        rw [← hm]; exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pullback.fst k.1 f) hinv).trans (Category.id_comp _))
      exact (Category.assoc _ _ _).trans ((congrArg _ this).trans (hstd.lift_fst _ _ _)))
    (fun s => by
      have hinv : iso.inv.hom ≫ iso.hom.hom = 𝟙 (pullback k.1 f) :=
        congrArg InternalPresheaf.Hom.hom iso.inv_hom_id
      have : iso.inv.hom ≫ u.hom ≫ prod.snd = pullback.snd k.1 f := by
        rw [← hu]; exact (Category.assoc _ _ _).symm.trans
          ((congrArg (· ≫ pullback.snd k.1 f) hinv).trans (Category.id_comp _))
      exact (Category.assoc _ _ _).trans ((congrArg _ this).trans (hstd.lift_snd _ _ _)))
    (fun s l hl₁ hl₂ => by
      apply (cancel_mono iso.hom.hom).mp
      have hinv : iso.inv.hom ≫ iso.hom.hom = 𝟙 (pullback k.1 f) :=
        congrArg InternalPresheaf.Hom.hom iso.inv_hom_id
      have hrr : (hstd.lift s.fst s.snd s.condition ≫ iso.inv.hom) ≫ iso.hom.hom =
          hstd.lift s.fst s.snd s.condition :=
        (Category.assoc _ _ _).trans ((congrArg _ hinv).trans (Category.comp_id _))
      rw [hrr]
      exact hstd.hom_ext
        (by rw [hstd.lift_fst, ← hl₁]
            exact (Category.assoc l iso.hom.hom _).trans (congrArg _ hm))
        (by rw [hstd.lift_snd, ← hl₂]
            exact (Category.assoc l iso.hom.hom _).trans (congrArg _ hu))))

noncomputable def piStar_isTerminal {T : Sheaf J (Type u)} (hT : IsTerminal T) : IsTerminal
  ((piStar J C).obj T) :=
  IsTerminal.ofUniqueHom
    (fun P => (homToPiStarEquiv J C P T).symm ⟨hT.from P.carrier, hT.hom_ext _ _⟩)
    (fun P m => by
      apply (homToPiStarEquiv J C P T).injective
      ext1; exact hT.hom_ext _ _)

noncomputable def piStar_isInitial {I : Sheaf J (Type u)} (hI : IsInitial I) : IsInitial ((piStar J
  C).obj I) := by
  have mkInit : ∀ (B : Sheaf J (Type u)), IsInitial (B ⨯ I) := fun B =>
    let swapBI : MonoidalCategory.tensorObj B I ≅ B ⨯ I :=
      { hom := prod.lift (CartesianMonoidalCategory.fst B I) (CartesianMonoidalCategory.snd B I)
        inv := CartesianMonoidalCategory.lift prod.fst prod.snd
        hom_inv_id := CartesianMonoidalCategory.hom_ext _ _
          (by rw [Category.assoc, CartesianMonoidalCategory.lift_fst, prod.lift_fst,
                Category.id_comp])
          (by rw [Category.assoc, CartesianMonoidalCategory.lift_snd, prod.lift_snd,
                Category.id_comp])
        inv_hom_id := prod.hom_ext
          (by rw [Category.assoc, prod.lift_fst, CartesianMonoidalCategory.lift_fst,
                Category.id_comp])
          (by rw [Category.assoc, prod.lift_snd, CartesianMonoidalCategory.lift_snd,
                Category.id_comp]) }
    IsInitial.ofUniqueHom
      (fun X => swapBI.inv ≫ MonoidalClosed.uncurry (hI.to ((ihom B).obj X)))
      (fun X m => by
        rw [Iso.eq_inv_comp swapBI]
        exact MonoidalClosed.curry_injective (hI.hom_ext _ _))
  have hCI : IsInitial (C.obj ⨯ I) := mkInit C.obj
  exact IsInitial.ofUniqueHom
    (fun P =>
      { hom := hCI.to P.carrier
        hom_proj := hCI.hom_ext _ _
        hom_act := fun _ _ _ => by
          exact (mkInit C.mor).hom_ext _ _ })
    (fun P m => InternalPresheafHom_ext (hCI.hom_ext _ _))

/-- Lifted Rosolini dominance `π^*(D)` on `InternalPresheaf C`. -/
private lemma liftDominance_act_pb {D : Dominance (Sheaf J (Type u))}
    {A B : InternalPresheaf C} (f : A ⟶ B) {cf : B ⟶ (piStar J C).obj D.sig}
    {uf : A ⟶ (piStar J C).obj D.term} (hpf : IsPullback f uf cf ((piStar J C).map D.truth)) :
    ∃ q : A.actObj ⟶ B.actObj,
      IsPullback q A.actVal B.actVal f.hom ∧ IsPullback q A.act B.act f.hom := by
  have hq : A.actMor ≫ C.tgt = (A.actVal ≫ f.hom) ≫ B.proj := by
    rw [Category.assoc, f.hom_proj, A.isPullback.w]
  let q := B.isPullback.lift A.actMor (A.actVal ≫ f.hom) hq
  have hv : IsPullback q A.actVal B.actVal f.hom :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk (B.isPullback.lift_snd _ _ hq)
      (fun s => A.isPullback.lift (s.fst ≫ B.actMor) s.snd
        (by rw [Category.assoc, B.isPullback.w, ← Category.assoc, s.condition,
              Category.assoc, f.hom_proj]))
      (fun s => B.isPullback.hom_ext
        (by rw [Category.assoc, B.isPullback.lift_fst, A.isPullback.lift_fst])
        (by rw [Category.assoc, B.isPullback.lift_snd, ← Category.assoc,
              A.isPullback.lift_snd, s.condition]))
      (fun _ => A.isPullback.lift_snd _ _ _)
      (fun s l hl₁ hl₂ => A.isPullback.hom_ext
        (by rw [IsPullback.lift_fst, ← hl₁, Category.assoc, B.isPullback.lift_fst])
        (hl₂.trans (A.isPullback.lift_snd _ _ _).symm)))
  have hcf := carrier_isPullback_of_piStar J C hpf
  have hp1 := hv.paste_vert hcf
  have h1 : B.actVal ≫ cf.hom ≫ prod.snd = B.act ≫ cf.hom ≫ prod.snd :=
    (homToPiStarEquiv J C B D.sig cf).2
  have h2 : A.actVal ≫ uf.hom ≫ prod.snd = A.act ≫ uf.hom ≫ prod.snd :=
    (homToPiStarEquiv J C A D.term uf).2
  rw [h1, h2] at hp1
  exact ⟨q, hv, IsPullback.of_bot hp1
    (f.hom_act q (B.isPullback.lift_fst _ _ hq) (B.isPullback.lift_snd _ _ hq)).symm hcf⟩

private lemma isClassifiedBy_piStar_of_carrier (D : Dominance (Sheaf J (Type u)))
    {X Z : InternalPresheaf C} (m : X ⟶ Z) {chi : Z.carrier ⟶ D.sig} {u : X.carrier ⟶ D.term}
    (hp : IsPullback m.hom u chi D.truth) (hinv : Z.actVal ≫ chi = Z.act ≫ chi) :
    IsClassifiedBy ((piStar J C).map D.truth) m := by
  have : Mono D.truth := D.mono_truth
  have hm : Mono m.hom := ⟨fun a b h => hp.hom_ext h ((cancel_mono D.truth).mp
    (by rw [Category.assoc, ← hp.w, ← Category.assoc, h, Category.assoc, hp.w, ← Category.assoc]))⟩
  let chiHom : Z ⟶ (piStar J C).obj D.sig := (homToPiStarEquiv J C Z D.sig).symm ⟨chi, hinv⟩
  let uHom : X ⟶ (piStar J C).obj D.term := (piStar_isTerminal J C D.isTerminal).from X
  have hw : m ≫ chiHom = uHom ≫ (piStar J C).map D.truth :=
    (homToPiStarEquiv J C X D.sig).injective (Subtype.ext
      (((Category.assoc m.hom _ _).trans ((congrArg _ (prod.lift_snd _ _)).trans hp.w)).trans
        (((Category.assoc uHom.hom _ _).trans ((congrArg _ (pmap_snd J (𝟙 C.obj) D.truth)).trans
          (prod.lift_snd_assoc _ _ _))).trans
          (congrArg (· ≫ D.truth) (D.isTerminal.hom_ext _ _))).symm))
  have mkLift : ∀ {W : InternalPresheaf C} (a : W ⟶ Z) (k : W.carrier ⟶ X.carrier),
      k ≫ m.hom = a.hom → { l : W ⟶ X // l ≫ m = a } := fun {W} a k hk =>
    ⟨{ hom := k
       hom_proj := by rw [← m.hom_proj, ← Category.assoc, hk, a.hom_proj]
       hom_act := fun qx hqm hqv => (cancel_mono m.hom).mp (by
         have hqW : W.actMor ≫ C.tgt = (W.actVal ≫ a.hom) ≫ Z.proj := by
           rw [Category.assoc, a.hom_proj, W.isPullback.w]
         let qW := Z.isPullback.lift W.actMor (W.actVal ≫ a.hom) hqW
         have hqX : X.actMor ≫ C.tgt = (X.actVal ≫ m.hom) ≫ Z.proj := by
           rw [Category.assoc, m.hom_proj, X.isPullback.w]
         let qX := Z.isPullback.lift X.actMor (X.actVal ≫ m.hom) hqX
         have hc : qx ≫ qX = qW := Z.isPullback.hom_ext
           (by rw [Category.assoc, Z.isPullback.lift_fst, Z.isPullback.lift_fst]; exact hqm)
           (by rw [Category.assoc, Z.isPullback.lift_snd, Z.isPullback.lift_snd,
                 ← Category.assoc, hqv, Category.assoc, hk])
         rw [Category.assoc, hk, a.hom_act qW (Z.isPullback.lift_fst _ _ _)
               (Z.isPullback.lift_snd _ _ _), ← hc, Category.assoc,
             ← m.hom_act qX (Z.isPullback.lift_fst _ _ _) (Z.isPullback.lift_snd _ _ _),
             Category.assoc]) },
     InternalPresheafHom_ext hk⟩
  have hsc : ∀ s : PullbackCone chiHom ((piStar J C).map D.truth),
      s.fst.hom ≫ chi = (s.snd.hom ≫ prod.snd) ≫ D.truth := fun s =>
    ((Category.assoc s.fst.hom _ _).trans (congrArg _ (prod.lift_snd _ _))).symm.trans
      ((congrArg (fun q => q.hom ≫ prod.snd) s.condition).trans
        (((Category.assoc s.snd.hom _ _).trans (congrArg _ (pmap_snd J (𝟙 C.obj) D.truth))).trans
          (Category.assoc _ _ _).symm))
  exact ⟨chiHom, uHom, IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw
    (fun s => (mkLift s.fst (hp.lift s.fst.hom (s.snd.hom ≫ prod.snd) (hsc s))
      (hp.lift_fst _ _ _)).1)
    (fun s => (mkLift s.fst (hp.lift s.fst.hom (s.snd.hom ≫ prod.snd) (hsc s))
      (hp.lift_fst _ _ _)).2)
    (fun _ => (piStar_isTerminal J C D.isTerminal).hom_ext _ _)
    (fun s l hl₁ _ => InternalPresheafHom_ext ((cancel_mono m.hom).mp
      ((congrArg InternalPresheaf.Hom.hom hl₁).trans
        (congrArg InternalPresheaf.Hom.hom
          (mkLift s.fst (hp.lift s.fst.hom (s.snd.hom ≫ prod.snd) (hsc s))
            (hp.lift_fst _ _ _)).2).symm))))⟩

private lemma liftDominance_comp_classified (D : Dominance (Sheaf J (Type u)))
    {X Y Z : InternalPresheaf C} (g : X ⟶ Y) (f : Y ⟶ Z)
    (hg : IsClassifiedBy ((piStar J C).map D.truth) g)
    (hf : IsClassifiedBy ((piStar J C).map D.truth) f) :
    IsClassifiedBy ((piStar J C).map D.truth) (g ≫ f) := by
  rcases hg with ⟨cg, ug, hpg⟩
  rcases hf with ⟨cf, uf, hpf⟩
  obtain ⟨chi, u, hp⟩ := D.comp_classified g.hom f.hom
    ⟨_, _, carrier_isPullback_of_piStar J C hpg⟩
    ⟨_, _, carrier_isPullback_of_piStar J C hpf⟩
  have hinv : Z.actVal ≫ chi = Z.act ≫ chi := by
    obtain ⟨q₁, hq1v, hq1a⟩ := liftDominance_act_pb J C f hpf
    obtain ⟨q₂, hq2v, hq2a⟩ := liftDominance_act_pb J C g hpg
    exact D.char_unique ((hq2v.paste_horiz hq1v).paste_vert hp)
      ((hq2a.paste_horiz hq1a).paste_vert hp)
  exact isClassifiedBy_piStar_of_carrier J C D (g ≫ f) hp hinv

noncomputable def liftDominance (D : Dominance (Sheaf J (Type u))) : Dominance (InternalPresheaf C)
  where
  term := (piStar J C).obj D.term
  isTerminal := piStar_isTerminal J C D.isTerminal
  sig := (piStar J C).obj D.sig
  truth := (piStar J C).map D.truth
  mono_truth := ⟨fun {Z} a b hab => by
    have : Mono D.truth := D.mono_truth
    apply (homToPiStarEquiv J C Z D.term).injective
    refine Subtype.ext ((cancel_mono D.truth).mp ?_)
    have e := congrArg (fun q => q.hom ≫ prod.snd) hab
    have hs : ∀ (q : Z ⟶ (piStar J C).obj D.term),
        (q ≫ (piStar J C).map D.truth).hom ≫ prod.snd = (q.hom ≫ prod.snd) ≫ D.truth := fun q =>
      (Category.assoc q.hom (pmap J (𝟙 C.obj) D.truth) _).trans
        ((congrArg (q.hom ≫ ·) (pmap_snd J (𝟙 C.obj) D.truth)).trans (Category.assoc _ _ _).symm)
    exact (hs a).symm.trans (e.trans (hs b))⟩
  char_unique := fun {U P m u₁ u₂ chi₁ chi₂} h₁ h₂ => by
    apply (homToPiStarEquiv J C P D.sig).injective
    ext1
    exact D.char_unique (carrier_isPullback_of_piStar J C h₁)
      (carrier_isPullback_of_piStar J C h₂)
  comp_classified := fun g f hg hf => liftDominance_comp_classified J C D g f hg hf

lemma piStar_map_mono {A B : Sheaf J (Type u)} (f : A ⟶ B) [Mono f] :
    Mono ((piStar J C).map f) :=
  ⟨fun α β h => InternalPresheafHom_ext (prod.hom_ext
    (α.hom_proj.trans β.hom_proj.symm)
    ((cancel_mono f).mp (by
      have e := congrArg (fun q => q.hom ≫ prod.snd) h
      have hα : (α ≫ (piStar J C).map f).hom ≫ prod.snd = (α.hom ≫ prod.snd) ≫ f :=
        (Category.assoc α.hom (pmap J (𝟙 C.obj) f) _).trans
          ((congrArg (α.hom ≫ ·) (pmap_snd J _ _)).trans (Category.assoc _ _ _).symm)
      have hβ : (β ≫ (piStar J C).map f).hom ≫ prod.snd = (β.hom ≫ prod.snd) ≫ f :=
        (Category.assoc β.hom (pmap J (𝟙 C.obj) f) _).trans
          ((congrArg (β.hom ≫ ·) (pmap_snd J _ _)).trans (Category.assoc _ _ _).symm)
      exact hα.symm.trans (e.trans hβ))))⟩

end LiftSDT

private lemma mid4 {S : Type u} [SmallCategory S] (J : GrothendieckTopology S)
    {A B D E F : Sheaf J (Type u)} (a : A ⟶ B) {b : B ⟶ D} {c : D ⟶ E}
    {bc : B ⟶ E} (h : b ≫ c = bc) (d : E ⟶ F) : ((a ≫ b) ≫ c) ≫ d = a ≫ (bc ≫ d) := by
  rw [Category.assoc a b c, h, Category.assoc]

private lemma mid4r {S : Type u} [SmallCategory S] (J : GrothendieckTopology S)
    {A B D E F : Sheaf J (Type u)} (a : A ⟶ B) {b : B ⟶ D} {c : D ⟶ E}
    {bc : B ⟶ E} (h : b ≫ c = bc) (d : E ⟶ F) : (a ≫ b) ≫ c ≫ d = a ≫ (bc ≫ d) := by
  rw [← mid4 J a h d]; simp only [Category.assoc]

private lemma isPullback_mono_fst {E : Type v} [Category.{u} E] {P X Y Z : E}
    {f : P ⟶ X} {g : P ⟶ Y} {h : X ⟶ Z} {k : Y ⟶ Z} (hp : IsPullback f g h k) [Mono k] :
    Mono f :=
  ⟨fun _ _ hab => hp.hom_ext hab ((cancel_mono k).mp (by
    rw [Category.assoc, ← hp.w, ← Category.assoc, hab, Category.assoc, hp.w, Category.assoc]))⟩

/-! ### Section 4: Finite joins, Phoa's principle, partial map classifier, and SDT lifting -/

section LiftSDTComplete

variable {S : Type u} [SmallCategory S] (J : GrothendieckTopology S)
variable (C : InternalCategory (Sheaf J (Type u)))

/-- Any morphism into an initial object in `Sheaf J (Type u)` has initial source. -/
private noncomputable def isInitial_of_to_initial {I T : Sheaf J (Type u)} (hI : IsInitial I) (t :
  T ⟶ I) :
    IsInitial T :=
  have hTI : IsInitial (MonoidalCategory.tensorObj T I) :=
    IsInitial.ofUniqueHom
      (fun X => MonoidalClosed.uncurry (hI.to ((ihom T).obj X)))
      (fun _ _ => MonoidalClosed.curry_injective (hI.hom_ext _ _))
  IsInitial.ofUniqueHom
    (fun X => CartesianMonoidalCategory.lift (𝟙 T) t ≫ hTI.to X)
    (fun X m => by
      have hm : m = CartesianMonoidalCategory.lift (𝟙 T) t ≫
          CartesianMonoidalCategory.fst T I ≫ m := by
        rw [← Category.assoc, CartesianMonoidalCategory.lift_fst, Category.id_comp]
      exact hm.trans (congrArg (CartesianMonoidalCategory.lift (𝟙 T) t ≫ ·) (hTI.hom_ext _ _)))

/-- Any internal presheaf whose carrier is initial in `Sheaf J (Type u)` is initial in
`InternalPresheaf C`. -/
private noncomputable def internalPresheaf_isInitial_of_carrier {Q : InternalPresheaf C}
    (hQ : IsInitial Q.carrier) : IsInitial Q :=
  have hAQ : IsInitial Q.actObj := isInitial_of_to_initial J hQ Q.actVal
  IsInitial.ofUniqueHom
    (fun P =>
      { hom := hQ.to P.carrier
        hom_proj := hQ.hom_ext _ _
        hom_act := fun _ _ _ => hAQ.hom_ext _ _ })
    (fun _ _ => InternalPresheafHom_ext (hQ.hom_ext _ _))

/-- If `n : V ⟶ P` is a monomorphism in `Sheaf J (Type u)` on carriers,
  any carrier factorization `l₀` with
`l₀ ≫ n.hom = m.hom` is an internal presheaf morphism `U ⟶ V`. -/
private noncomputable def liftHomOfMono {U V P : InternalPresheaf C}
    (m : U ⟶ P) (n : V ⟶ P) [Mono n.hom] (l₀ : U.carrier ⟶ V.carrier)
    (hl : l₀ ≫ n.hom = m.hom) : U ⟶ V where
  hom := l₀
  hom_proj := by rw [← n.hom_proj, ← Category.assoc, hl, m.hom_proj]
  hom_act := fun qx hqm hqv => by
    apply (cancel_mono n.hom).mp
    let uP : U.actObj ⟶ P.actObj := P.isPullback.lift U.actMor (U.actVal ≫ m.hom)
      (by rw [Category.assoc, m.hom_proj, U.isPullback.w])
    let vP : V.actObj ⟶ P.actObj := P.isPullback.lift V.actMor (V.actVal ≫ n.hom)
      (by rw [Category.assoc, n.hom_proj, V.isPullback.w])
    have hcomm : qx ≫ vP = uP := P.isPullback.hom_ext
      (by dsimp [uP, vP]; rw [Category.assoc, P.isPullback.lift_fst, P.isPullback.lift_fst, hqm])
      (by dsimp [uP, vP]; rw [Category.assoc, P.isPullback.lift_snd, P.isPullback.lift_snd,
            ← Category.assoc, hqv, Category.assoc, hl])
    rw [Category.assoc, hl, m.hom_act uP (P.isPullback.lift_fst _ _ _)
      (P.isPullback.lift_snd _ _ _), ← hcomm, Category.assoc,
      ← n.hom_act vP (P.isPullback.lift_fst _ _ _) (P.isPullback.lift_snd _ _ _), Category.assoc]

/-- For every internal presheaf morphism `f : V ⟶ P`, the forgetful functor transfers `Mono f`
to `Mono f.hom` in `Sheaf J (Type u)` (via kernel pairs in `InternalPresheaf C`). -/
private lemma liftHomOfMono_comp {X Y Z : InternalPresheaf C} (f : X ⟶ Z) (g : Y ⟶ Z)
    [Mono g.hom] (k : X.carrier ⟶ Y.carrier) (hk : k ≫ g.hom = f.hom) :
    liftHomOfMono J C f g k hk ≫ g = f :=
  InternalPresheafHom_ext hk

private lemma mono_hom_of_mono {V P : InternalPresheaf C} (f : V ⟶ P) [Mono f] : Mono f.hom := by
  let K₀ : Sheaf J (Type u) := pullback f.hom f.hom
  let π₁ : K₀ ⟶ V.carrier := pullback.fst _ _
  let π₂ : K₀ ⟶ V.carrier := pullback.snd _ _
  let vP : V.actObj ⟶ P.actObj := P.isPullback.lift V.actMor (V.actVal ≫ f.hom)
    (by rw [Category.assoc, f.hom_proj, V.isPullback.w])
  let AK : Sheaf J (Type u) := pullback vP vP
  let a₁ : AK ⟶ V.actObj := pullback.fst _ _
  let a₂ : AK ⟶ V.actObj := pullback.snd _ _
  have hact_eq : a₁ ≫ V.act ≫ f.hom = a₂ ≫ V.act ≫ f.hom := by
    have hf := f.hom_act vP (P.isPullback.lift_fst _ _ _) (P.isPullback.lift_snd _ _ _)
    rw [hf, ← Category.assoc, ← Category.assoc]
    exact congrArg (· ≫ P.act) (pullback.condition (f := vP) (g := vP))
  have hm12 : a₁ ≫ V.actMor = a₂ ≫ V.actMor := by
    have e := congrArg (· ≫ P.actMor) (pullback.condition (f := vP) (g := vP))
    simpa only [vP, a₁, a₂, Category.assoc, IsPullback.lift_fst] using e
  have hpr12 : π₁ ≫ V.proj = π₂ ≫ V.proj := by
    rw [← f.hom_proj, ← Category.assoc, (pullback.condition : π₁ ≫ f.hom = π₂ ≫ f.hom),
      Category.assoc]
  let aValK : pullback vP vP ⟶ pullback f.hom f.hom :=
    pullback.lift (a₁ ≫ V.actVal) (a₂ ≫ V.actVal) (by
      have e := congrArg (· ≫ P.actVal) (pullback.condition (f := vP) (g := vP))
      simpa only [vP, a₁, a₂, Category.assoc, IsPullback.lift_snd] using e)
  have haVal1 : aValK ≫ π₁ = a₁ ≫ V.actVal := pullback.lift_fst _ _ _
  have haVal2 : aValK ≫ π₂ = a₂ ≫ V.actVal := pullback.lift_snd _ _ _
  let actK : pullback vP vP ⟶ pullback f.hom f.hom :=
    pullback.lift (a₁ ≫ V.act) (a₂ ≫ V.act) hact_eq
  have hact1 : actK ≫ π₁ = a₁ ≫ V.act := pullback.lift_fst _ _ _
  have hact2 : actK ≫ π₂ = a₂ ≫ V.act := pullback.lift_snd _ _ _
  have c1 : ∀ {W} {t : W ⟶ pullback vP vP} {r : W ⟶ pullback f.hom f.hom},
      t ≫ aValK = r → (t ≫ a₁) ≫ V.actVal = r ≫ π₁ :=
    fun {_ t _} h => (Category.assoc _ _ _).trans
      ((congrArg (t ≫ ·) haVal1.symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫
        π₁) h)))
  have c2 : ∀ {W} {t : W ⟶ pullback vP vP} {r : W ⟶ pullback f.hom f.hom},
      t ≫ aValK = r → (t ≫ a₂) ≫ V.actVal = r ≫ π₂ :=
    fun {_ t _} h => (Category.assoc _ _ _).trans
      ((congrArg (t ≫ ·) haVal2.symm).trans ((Category.assoc _ _ _).symm.trans (congrArg (· ≫
        π₂) h)))
  have m2 : ∀ {W} {t : W ⟶ pullback vP vP} {r : W ⟶ C.mor},
      t ≫ (a₁ ≫ V.actMor) = r → (t ≫ a₂) ≫ V.actMor = r :=
    fun {_ t _} h => (Category.assoc _ _ _).trans ((congrArg (t ≫ ·) hm12.symm).trans h)
  let K : InternalPresheaf C :=
    { carrier := pullback f.hom f.hom
      proj := π₁ ≫ V.proj
      actObj := pullback vP vP
      actMor := a₁ ≫ V.actMor
      actVal := aValK
      isPullback := IsPullback.of_isLimit (PullbackCone.IsLimit.mk
        ((Category.assoc _ _ _).trans ((congrArg (a₁ ≫ ·) V.isPullback.w).trans
          ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ V.proj) haVal1.symm).trans
            (Category.assoc _ _ _)))))
        (fun s => pullback.lift
          (V.isPullback.lift s.fst (s.snd ≫ π₁) (s.condition.trans (Category.assoc _ _ _).symm))
          (V.isPullback.lift s.fst (s.snd ≫ π₂)
            (s.condition.trans ((congrArg (s.snd ≫ ·) hpr12).trans (Category.assoc _ _ _).symm)))
          (P.isPullback.hom_ext
            (by simp only [vP, Category.assoc, IsPullback.lift_fst])
            (by simp only [vP, IsPullback.lift_snd_assoc, IsPullback.lift_snd, Category.assoc]
                exact congrArg (s.snd ≫ ·) (pullback.condition : π₁ ≫ f.hom = π₂ ≫ f.hom))))
        (fun _ => by rw [← Category.assoc, pullback.lift_fst, IsPullback.lift_fst])
        (fun _ => pullback.hom_ext
          (by rw [Category.assoc, haVal1, ← Category.assoc, pullback.lift_fst,
                IsPullback.lift_snd])
          (by rw [Category.assoc, haVal2, ← Category.assoc, pullback.lift_snd,
                IsPullback.lift_snd]))
        (fun s l hl₁ hl₂ => pullback.hom_ext
          (V.isPullback.hom_ext
            (((Category.assoc _ _ _).trans hl₁).trans
                                                (by rw [pullback.lift_fst, IsPullback.lift_fst]))
            ((c1 hl₂).trans (by rw [pullback.lift_fst, IsPullback.lift_snd])))
          (V.isPullback.hom_ext
            ((m2 hl₁).trans (by rw [pullback.lift_snd, IsPullback.lift_fst]))
            ((c2 hl₂).trans (by rw [pullback.lift_snd, IsPullback.lift_snd])))))
      act := actK
      act_proj := by rw [← Category.assoc, hact1, Category.assoc, V.act_proj, Category.assoc]
      id_act := fun {W} x a h1 h2 => pullback.hom_ext
        (by rw [Category.assoc, hact1, ← Category.assoc]
            exact V.id_act (x ≫ π₁) (a ≫ a₁) ((Category.assoc _ _ _).trans h1) (c1 h2))
        (by rw [Category.assoc, hact2, ← Category.assoc]
            exact V.id_act (x ≫ π₂) (a ≫ a₂)
              ((m2 h1).trans (by simp only [hpr12, Category.assoc]))
              (c2 h2))
      comp_act := fun {W} g f' x gf fx g_fx gf_x h1 h2 h3 h4 h5 h6 h7 h8 => pullback.hom_ext
        (by rw [Category.assoc, hact1, Category.assoc, hact1, ← Category.assoc, ← Category.assoc]
            exact V.comp_act g f' (x ≫ π₁) gf (fx ≫ a₁) (g_fx ≫ a₁) (gf_x ≫ a₁) h1 h2
              ((Category.assoc _ _ _).trans h3) (c1 h4)
              ((Category.assoc _ _ _).trans h5)
              ((c1 h6).trans ((Category.assoc _ _ _).trans ((congrArg _ hact1).trans
                (Category.assoc _ _ _).symm)))
              ((Category.assoc _ _ _).trans h7) (c1 h8))
        (by rw [Category.assoc, hact2, Category.assoc, hact2, ← Category.assoc, ← Category.assoc]
            exact V.comp_act g f' (x ≫ π₂) gf (fx ≫ a₂) (g_fx ≫ a₂) (gf_x ≫ a₂) h1 h2
              (m2 h3) (c2 h4) (m2 h5)
              ((c2 h6).trans ((Category.assoc _ _ _).trans ((congrArg _ hact2).trans
                (Category.assoc _ _ _).symm)))
              (m2 h7) (c2 h8)) }
  let p₁ : K ⟶ V :=
    { hom := π₁
      hom_proj := rfl
      hom_act := fun qx hqm hqv => by
        have hq : qx = a₁ := V.isPullback.hom_ext hqm (hqv.trans haVal1)
        rw [hq]; exact hact1 }
  let p₂ : K ⟶ V :=
    { hom := π₂
      hom_proj := hpr12.symm
      hom_act := fun qx hqm hqv => by
        have hq : qx = a₂ := V.isPullback.hom_ext (hqm.trans hm12) (hqv.trans haVal2)
        rw [hq]; exact hact2 }
  have hp12 : p₁ = p₂ := (cancel_mono f).mp
    (InternalPresheafHom_ext (pullback.condition : π₁ ≫ f.hom = π₂ ≫ f.hom))
  have hπ : π₁ = π₂ := congrArg InternalPresheaf.Hom.hom hp12
  exact ⟨fun {Z} u v huv => by
    have e := congrArg (pullback.lift u v huv ≫ ·) hπ
    exact (pullback.lift_fst u v huv).symm.trans (e.trans (pullback.lift_snd u v huv))⟩

/-- Local join predicate for two morphisms `m₁ : U₁ ⟶ X` and `m₂ : U₂ ⟶ X` in `Sheaf J (Type u)`.
-/
private def localJoinPred {X U₁ U₂ : Sheaf J (Type u)} (m₁ : U₁ ⟶ X) (m₂ : U₂ ⟶ X)
    (U : Sᵒᵖ) (x : X.obj.obj U) : Prop :=
  ∃ R ∈ J U.unop, ∀ ⦃V : S⦄ (ρ : V ⟶ U.unop), R ρ →
    (∃ y₁ : U₁.obj.obj (op V), m₁.hom.app (op V) y₁ = X.obj.map ρ.op x) ∨
    (∃ y₂ : U₂.obj.obj (op V), m₂.hom.app (op V) y₂ = X.obj.map ρ.op x)

private lemma localJoinPred_map {X U₁ U₂ : Sheaf J (Type u)} (m₁ : U₁ ⟶ X) (m₂ : U₂ ⟶ X)
    {U V : Sᵒᵖ} (σ : U ⟶ V) {x : X.obj.obj U} (hx : localJoinPred J m₁ m₂ U x) :
    localJoinPred J m₁ m₂ V (X.obj.map σ x) := by
  rcases hx with ⟨R, hR, h⟩
  refine ⟨R.pullback σ.unop, J.pullback_stable σ.unop hR, fun W τ hτ => ?_⟩
  have hστ : X.obj.map (τ ≫ σ.unop).op x = X.obj.map τ.op (X.obj.map σ x) := by
    rw [op_comp, X.obj.map_comp]; rfl
  rw [← hστ]
  exact h (τ ≫ σ.unop) hτ

/-- Explicit join subsheaf of two monomorphisms in `Sheaf J (Type u)`. -/
private noncomputable def joinSubsheafObj {X U₁ U₂ : Sheaf J (Type u)} (m₁ : U₁ ⟶ X) (m₂ : U₂ ⟶ X)
  : Sheaf J (Type u) where
  obj :=
    { obj := fun U => {x : X.obj.obj U // localJoinPred J m₁ m₂ U x}
      map := fun σ => TypeCat.ofHom fun x => ⟨X.obj.map σ x.1, localJoinPred_map J m₁ m₂ σ x.2⟩
      map_id := fun U => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
        (ConcreteCategory.congr_hom (X.obj.map_id U) x.1)
      map_comp := fun ρ σ => ConcreteCategory.hom_ext _ _ fun x => Subtype.ext
        (ConcreteCategory.congr_hom (X.obj.map_comp ρ σ) x.1) }
  property := by
    rw [isSheaf_iff_isSheaf_of_type]
    intro U R hR f hf
    have hX := (isSheaf_iff_isSheaf_of_type J X.obj).mp X.property
    obtain ⟨x₀, hx₀, huniq⟩ := hX R hR (fun V ρ hρ => (f ρ hρ).1)
      (fun _ _ _ σ₁ σ₂ _ _ h₁ h₂ hc => congrArg Subtype.val (hf σ₁ σ₂ h₁ h₂ hc))
    have hpred : localJoinPred J m₁ m₂ (op U) x₀ := by
      let T : Sieve U :=
        { arrows := fun W τ =>
            (∃ y₁, m₁.hom.app (op W) y₁ = X.obj.map τ.op x₀) ∨
            (∃ y₂, m₂.hom.app (op W) y₂ = X.obj.map τ.op x₀)
          downward_closed := fun {W W'} τ hτ ν => by
            have heq : X.obj.map (ν ≫ τ).op x₀ = X.obj.map ν.op (X.obj.map τ.op x₀) :=
              map_comp_eval X.obj ν τ x₀
            rw [heq]
            rcases hτ with ⟨y₁, hy₁⟩ | ⟨y₂, hy₂⟩
            · left
              exact ⟨U₁.obj.map ν.op y₁,
                (ConcreteCategory.congr_hom (m₁.hom.naturality ν.op) y₁).trans
                  (congrArg (X.obj.map ν.op) hy₁)⟩
            · right
              exact ⟨U₂.obj.map ν.op y₂,
                (ConcreteCategory.congr_hom (m₂.hom.naturality ν.op) y₂).trans
                  (congrArg (X.obj.map ν.op) hy₂)⟩ }
      refine ⟨T, J.transitive hR T fun V ρ hρ => ?_, fun _ τ hτ => hτ⟩
      rcases (f ρ hρ).2 with ⟨RV, hRV, hV⟩
      refine J.superset_covering (fun W σ hσ => ?_) hRV
      change T (σ ≫ ρ)
      have heq : X.obj.map (σ ≫ ρ).op x₀ = X.obj.map σ.op (f ρ hρ).1 :=
        (map_comp_eval X.obj σ ρ x₀).trans (congrArg (X.obj.map σ.op) (hx₀ ρ hρ))
      change (∃ y₁, m₁.hom.app (op W) y₁ = X.obj.map (σ ≫ ρ).op x₀) ∨
        (∃ y₂, m₂.hom.app (op W) y₂ = X.obj.map (σ ≫ ρ).op x₀)
      rw [heq]
      exact hV σ hσ
    exact ⟨⟨x₀, hpred⟩, fun V ρ hρ => Subtype.ext (hx₀ ρ hρ),
      fun z hz => Subtype.ext (huniq z.1 fun V ρ hρ => congrArg Subtype.val (hz ρ hρ))⟩

private noncomputable def joinSubsheafIncl {X U₁ U₂ : Sheaf J (Type u)} (m₁ : U₁ ⟶ X) (m₂ : U₂ ⟶ X)
  :
    joinSubsheafObj J m₁ m₂ ⟶ X :=
  ⟨{ app := fun _ => TypeCat.ofHom Subtype.val, naturality := fun _ _ _ => rfl }⟩

private lemma joinSubsheafIncl_mono {X U₁ U₂ : Sheaf J (Type u)} (m₁ : U₁ ⟶ X) (m₂ : U₂ ⟶ X) :
    Mono (joinSubsheafIncl J m₁ m₂) :=
  ⟨fun _ _ h => InducedCategory.hom_ext (NatTrans.ext (funext fun U =>
    ConcreteCategory.hom_ext _ _ fun z => Subtype.ext (sheafHom_congr J h U z)))⟩

private lemma sheaf_mono_injective {A B : Sheaf J (Type u)} (n : A ⟶ B) [Mono n] (U : Sᵒᵖ) :
    Function.Injective (n.hom.app U) := by
  have hp : IsPullback (𝟙 A) (𝟙 A) n n := IsPullback.of_isLimit (PullbackCone.IsLimit.mk rfl
    (fun s => s.fst) (fun _ => Category.comp_id _)
    (fun s => (Category.comp_id _).trans ((cancel_mono n).mp s.condition))
    (fun _ _ h _ => h.trans (Category.comp_id _).symm))
  have hpU := sheaf_isPullback_eval J hp U
  intro a b hab
  let fa : PUnit.{u + 1} ⟶ A.obj.obj U := TypeCat.ofHom fun _ => a
  let fb : PUnit.{u + 1} ⟶ A.obj.obj U := TypeCat.ofHom fun _ => b
  have hw : fa ≫ n.hom.app U = fb ≫ n.hom.app U := ConcreteCategory.hom_ext _ _ fun _ => hab
  have h1 : hpU.lift fa fb hw = fa := (Category.comp_id _).symm.trans (hpU.lift_fst fa fb hw)
  have h2 : hpU.lift fa fb hw = fb := (Category.comp_id _).symm.trans (hpU.lift_snd fa fb hw)
  exact ConcreteCategory.congr_hom (h1.symm.trans h2) PUnit.unit

private lemma joinSubsheafIncl_isLeast {X U₁ U₂ : Sheaf J (Type u)} (m₁ : U₁ ⟶ X) (m₂ : U₂ ⟶ X)
    [Mono m₁] [Mono m₂] :
    have : Mono (joinSubsheafIncl J m₁ m₂) := joinSubsheafIncl_mono J m₁ m₂
    IsLeast {T : Subobject X | Subobject.mk m₁ ≤ T ∧ Subobject.mk m₂ ≤ T}
      (Subobject.mk (joinSubsheafIncl J m₁ m₂)) := by
  have : Mono (joinSubsheafIncl J m₁ m₂) := joinSubsheafIncl_mono J m₁ m₂
  refine ⟨⟨Subobject.mk_le_mk_of_comm
      ⟨{ app := fun U => TypeCat.ofHom fun y => ⟨m₁.hom.app U y, ⊤, J.top_mem U.unop,
           fun V ρ _ => Or.inl ⟨U₁.obj.map ρ.op y,
             ConcreteCategory.congr_hom (m₁.hom.naturality ρ.op) y⟩⟩
         naturality := fun _ _ ρ => ConcreteCategory.hom_ext _ _ fun y =>
           Subtype.ext (ConcreteCategory.congr_hom (m₁.hom.naturality ρ) y) }⟩ rfl,
    Subobject.mk_le_mk_of_comm
      ⟨{ app := fun U => TypeCat.ofHom fun y => ⟨m₂.hom.app U y, ⊤, J.top_mem U.unop,
           fun V ρ _ => Or.inr ⟨U₂.obj.map ρ.op y,
             ConcreteCategory.congr_hom (m₂.hom.naturality ρ.op) y⟩⟩
         naturality := fun _ _ ρ => ConcreteCategory.hom_ext _ _ fun y =>
           Subtype.ext (ConcreteCategory.congr_hom (m₂.hom.naturality ρ) y) }⟩ rfl⟩,
    fun T ⟨hT₁, hT₂⟩ => ?_⟩
  let n : (T : Sheaf J (Type u)) ⟶ X := T.arrow
  have hinj : ∀ U : Sᵒᵖ, Function.Injective (n.hom.app U) := sheaf_mono_injective J n
  have h1 := Subobject.ofMkLE_arrow hT₁
  have h2 := Subobject.ofMkLE_arrow hT₂
  have hTsh :=
      (isSheaf_iff_isSheaf_of_type J (T : Sheaf J (Type u)).obj).mp (T : Sheaf J (Type u)).property
  have hex : ∀ (U : Sᵒᵖ) (z : (joinSubsheafObj J m₁ m₂).obj.obj U),
      ∃ t : (T : Sheaf J (Type u)).obj.obj U, n.hom.app U t = z.1 := fun U ⟨x, R, hR, hx⟩ => by
    have hloc : ∀ ⦃V : S⦄ (ρ : V ⟶ U.unop), R ρ →
        ∃ t : (T : Sheaf J (Type u)).obj.obj (op V), n.hom.app (op V) t = X.obj.map ρ.op x := by
      intro V ρ hρ
      rcases hx ρ hρ with ⟨y₁, hy₁⟩ | ⟨y₂, hy₂⟩
      · exact ⟨(Subobject.ofMkLE _ _ hT₁).hom.app (op V) y₁,
          (sheafHom_congr J h1 (op V) y₁).trans hy₁⟩
      · exact ⟨(Subobject.ofMkLE _ _ hT₂).hom.app (op V) y₂,
          (sheafHom_congr J h2 (op V) y₂).trans hy₂⟩
    let fam : R.arrows.FamilyOfElements (T : Sheaf J (Type u)).obj :=
        fun V ρ hρ => (hloc ρ hρ).choose
    have nnat : ∀ {A B : Sᵒᵖ} (φ : A ⟶ B) (t : (T : Sheaf J (Type u)).obj.obj A),
        n.hom.app B ((T : Sheaf J (Type u)).obj.map φ t) = X.obj.map φ (n.hom.app A t) :=
      fun φ t => ConcreteCategory.congr_hom (n.hom.naturality φ) t
    have hfam : fam.Compatible := fun V₁ V₂ W σ₁ σ₂ ρ₁ ρ₂ hρ₁ hρ₂ hc => by
      apply hinj (op W)
      rw [nnat σ₁.op, nnat σ₂.op, (hloc ρ₁ hρ₁).choose_spec, (hloc ρ₂ hρ₂).choose_spec,
        ← map_comp_eval X.obj, ← map_comp_eval X.obj, hc]
    obtain ⟨t₀, ht₀, _⟩ := hTsh R hR fam hfam
    refine ⟨t₀, isSheaf_ext ((isSheaf_iff_isSheaf_of_type J X.obj).mp X.property)
      R hR _ _ fun V ρ hρ => ?_⟩
    have hn0 : X.obj.map ρ.op (n.hom.app U t₀) =
        n.hom.app (op V) ((T : Sheaf J (Type u)).obj.map ρ.op t₀) :=
      (ConcreteCategory.congr_hom (n.hom.naturality ρ.op) t₀).symm
    rw [hn0, ht₀ ρ hρ]
    exact (hloc ρ hρ).choose_spec
  let l : joinSubsheafObj J m₁ m₂ ⟶ (T : Sheaf J (Type u)) :=
    ⟨{ app := fun U => TypeCat.ofHom fun z => (hex U z).choose
       naturality := fun {U V} ρ => ConcreteCategory.hom_ext _ _ fun z => hinj V (by
        dsimp
        have hn0 : n.hom.app V ((T : Sheaf J (Type u)).obj.map ρ (hex U z).choose) =
            X.obj.map ρ (n.hom.app U (hex U z).choose) :=
          ConcreteCategory.congr_hom (n.hom.naturality ρ) (hex U z).choose
        rw [hn0, (hex V _).choose_spec, (hex U z).choose_spec]; rfl) }⟩
  have hle : Subobject.mk (joinSubsheafIncl J m₁ m₂) ≤ Subobject.mk n :=
    Subobject.mk_le_mk_of_comm l (InducedCategory.hom_ext (NatTrans.ext (funext fun U =>
      ConcreteCategory.hom_ext _ _ fun z => (hex U z).choose_spec)))
  simpa only [n, Subobject.mk_arrow] using hle

/-- Pulling back `joinSubsheafIncl m₁ m₂` along `g : Y ⟶ X` commutes with binary joins. -/
private lemma isPullback_joinSubsheaf {X Y U₁ U₂ V₁ V₂ : Sheaf J (Type u)}
    (g : Y ⟶ X) (m₁ : U₁ ⟶ X) (m₂ : U₂ ⟶ X)
    {n₁ : V₁ ⟶ Y} {q₁ : V₁ ⟶ U₁} {n₂ : V₂ ⟶ Y} {q₂ : V₂ ⟶ U₂}
    (hp₁ : IsPullback n₁ q₁ g m₁) (hp₂ : IsPullback n₂ q₂ g m₂) :
    ∃ r : joinSubsheafObj J n₁ n₂ ⟶ joinSubsheafObj J m₁ m₂,
      IsPullback (joinSubsheafIncl J n₁ n₂) r g (joinSubsheafIncl J m₁ m₂) := by
  have iff_pred : ∀ (U : Sᵒᵖ) (y : Y.obj.obj U),
      localJoinPred J n₁ n₂ U y ↔ localJoinPred J m₁ m₂ U (g.hom.app U y) := fun U y => by
    refine ⟨fun ⟨R, hR, h⟩ => ⟨R, hR, fun V ρ hρ => ?_⟩,
      fun ⟨R, hR, h⟩ => ⟨R, hR, fun V ρ hρ => ?_⟩⟩
    · have hnat := ConcreteCategory.congr_hom (g.hom.naturality ρ.op) y
      rcases h ρ hρ with ⟨v₁, hv₁⟩ | ⟨v₂, hv₂⟩
      · left
        exact ⟨q₁.hom.app (op V) v₁, (sheafHom_congr J hp₁.w.symm (op V) v₁).trans
          ((congrArg (g.hom.app (op V)) hv₁).trans hnat)⟩
      · right
        exact ⟨q₂.hom.app (op V) v₂, (sheafHom_congr J hp₂.w.symm (op V) v₂).trans
          ((congrArg (g.hom.app (op V)) hv₂).trans hnat)⟩
    · have hnat : g.hom.app (op V) (Y.obj.map ρ.op y) = X.obj.map ρ.op (g.hom.app U y) :=
        ConcreteCategory.congr_hom (g.hom.naturality ρ.op) y
      rcases h ρ hρ with ⟨u₁, hu₁⟩ | ⟨u₂, hu₂⟩
      · obtain ⟨v₁, ⟨hv₁, _⟩, _⟩ := sheaf_type_pullback_exists J hp₁ (op V)
          (Y.obj.map ρ.op y) u₁ (hnat.trans hu₁.symm)
        exact Or.inl ⟨v₁, hv₁⟩
      · obtain ⟨v₂, ⟨hv₂, _⟩, _⟩ := sheaf_type_pullback_exists J hp₂ (op V)
          (Y.obj.map ρ.op y) u₂ (hnat.trans hu₂.symm)
        exact Or.inr ⟨v₂, hv₂⟩
  let qMor : joinSubsheafObj J n₁ n₂ ⟶ joinSubsheafObj J m₁ m₂ :=
    ⟨{ app := fun U => TypeCat.ofHom fun z => ⟨g.hom.app U z.1, (iff_pred U z.1).mp z.2⟩
       naturality := fun _ _ ρ => ConcreteCategory.hom_ext _ _ fun z =>
         Subtype.ext (ConcreteCategory.congr_hom (g.hom.naturality ρ) z.1) }⟩
  refine ⟨qMor, ?_⟩
  have : Mono (joinSubsheafIncl J n₁ n₂) := joinSubsheafIncl_mono J n₁ n₂
  exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (show joinSubsheafIncl J n₁ n₂ ≫ g = qMor ≫ joinSubsheafIncl J m₁ m₂ from rfl)
    (fun (s : PullbackCone g (joinSubsheafIncl J m₁ m₂)) =>
      (⟨{ app := fun U => TypeCat.ofHom fun t =>
            ⟨s.fst.hom.app U t, (iff_pred U _).mpr (by
              have heq : g.hom.app U (s.fst.hom.app U t) = (s.snd.hom.app U t).1 :=
                sheafHom_congr J s.condition U t
              rw [heq]; exact (s.snd.hom.app U t).2)⟩
          naturality := fun _ _ ρ => ConcreteCategory.hom_ext _ _ fun t =>
            Subtype.ext (ConcreteCategory.congr_hom (s.fst.hom.naturality ρ) t) }⟩ :
        s.pt ⟶ joinSubsheafObj J n₁ n₂))
    (fun _ => rfl)
    (fun s => InducedCategory.hom_ext (NatTrans.ext (funext fun U =>
      ConcreteCategory.hom_ext _ _ fun t => Subtype.ext (sheafHom_congr J s.condition U t))))
    (fun s l hl₁ _ => (cancel_mono (joinSubsheafIncl J n₁ n₂)).mp hl₁))

/-- For any internal presheaf morphism `f : V ⟶ P` classified by `π^*(D)`, the canonical map
`V.actObj ⟶ P.actObj` is a pullback of `f.hom` along BOTH `P.actVal` and `P.act`. -/
private lemma act_pullback_both {D : Dominance (Sheaf J (Type u))} {V P : InternalPresheaf C}
    {f : V ⟶ P} {chi : P ⟶ (piStar J C).obj D.sig} {u : V ⟶ (piStar J C).obj D.term}
    (hpf : IsPullback f u chi ((piStar J C).map D.truth)) :
    ∃ vP : V.actObj ⟶ P.actObj, vP ≫ P.actMor = V.actMor ∧
      IsPullback vP V.actVal P.actVal f.hom ∧ IsPullback vP V.act P.act f.hom := by
  have hcf := carrier_isPullback_of_piStar J C hpf
  let hq : V.actMor ≫ C.tgt = (V.actVal ≫ f.hom) ≫ P.proj := by
    rw [Category.assoc, f.hom_proj, V.isPullback.w]
  let vP : V.actObj ⟶ P.actObj := P.isPullback.lift V.actMor (V.actVal ≫ f.hom) hq
  have hv_val : IsPullback vP V.actVal P.actVal f.hom :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk (P.isPullback.lift_snd _ _ hq)
      (fun s => V.isPullback.lift (s.fst ≫ P.actMor) s.snd
        (by rw [Category.assoc, P.isPullback.w, ← Category.assoc, s.condition,
          Category.assoc, f.hom_proj]))
      (fun s => P.isPullback.hom_ext
        (by simp only [Category.assoc, IsPullback.lift_fst])
        (by rw [Category.assoc, P.isPullback.lift_snd, ← Category.assoc, V.isPullback.lift_snd,
              s.condition]))
      (fun _ => V.isPullback.lift_snd _ _ _)
      (fun s l hl₁ hl₂ => V.isPullback.hom_ext
        (by rw [IsPullback.lift_fst, ← hl₁, Category.assoc, P.isPullback.lift_fst])
        (hl₂.trans (V.isPullback.lift_snd _ _ _).symm)))
  have hv_act : IsPullback vP V.act P.act f.hom := by
    have hcomm : vP ≫ P.act = V.act ≫ f.hom :=
      (f.hom_act vP (P.isPullback.lift_fst _ _ hq) (P.isPullback.lift_snd _ _ hq)).symm
    have hpb1 := hv_val.paste_vert hcf
    have hchi : P.actVal ≫ chi.hom ≫ prod.snd = P.act ≫ chi.hom ≫ prod.snd :=
      (homToPiStarEquiv J C P D.sig chi).2
    have hu : V.actVal ≫ u.hom ≫ prod.snd = V.act ≫ u.hom ≫ prod.snd :=
      (homToPiStarEquiv J C V D.term u).2
    rw [hchi, hu] at hpb1
    exact IsPullback.of_bot hpb1 hcomm hcf
  exact ⟨vP, P.isPullback.lift_fst _ _ hq, hv_val, hv_act⟩

/-- The lifted dominance `liftDominance J C D` preserves finite joins. -/
lemma liftDominance_hasFiniteJoins {D : Dominance (Sheaf J (Type u))} (hJ : D.HasFiniteJoins) :
    (liftDominance J C D).HasFiniteJoins := by
  have : Mono D.truth := D.mono_truth
  refine ⟨fun init hI P => ?_, fun {P U₁ U₂ JJ} m₁ m₂ j _ _ _ hc₁ hc₂ hleast => ?_⟩
  · let I₀ : Sheaf J (Type u) := ⊥_ Sheaf J (Type u)
    let hI₀ : IsInitial I₀ := initialIsInitial
    obtain ⟨chi, u, hp⟩ := hJ.1 I₀ hI₀ P.carrier
    have mkPbInit : ∀ {Y : Sheaf J (Type u)} (g : Y ⟶ P.carrier),
        IsPullback (hI₀.to Y) u (g ≫ chi) D.truth := fun g =>
      IsPullback.of_isLimit (PullbackCone.IsLimit.mk (hI₀.hom_ext _ _)
        (fun s =>
          let hS : IsInitial s.pt := isInitial_of_to_initial J hI₀
            (hp.lift (s.fst ≫ g) s.snd (by simpa [Category.assoc] using s.condition))
          hS.to I₀)
        (fun s =>
          let hS : IsInitial s.pt := isInitial_of_to_initial J hI₀
            (hp.lift (s.fst ≫ g) s.snd (by simpa [Category.assoc] using s.condition))
          hS.hom_ext _ _)
        (fun s =>
          let hS : IsInitial s.pt := isInitial_of_to_initial J hI₀
            (hp.lift (s.fst ≫ g) s.snd (by simpa [Category.assoc] using s.condition))
          hS.hom_ext _ _)
        (fun s _ _ _ =>
          let hS : IsInitial s.pt := isInitial_of_to_initial J hI₀
            (hp.lift (s.fst ≫ g) s.snd (by simpa [Category.assoc] using s.condition))
          hS.hom_ext _ _))
    have hinv : P.actVal ≫ chi = P.act ≫ chi :=
      D.char_unique (mkPbInit P.actVal) (mkPbInit P.act)
    have hpb := pullbackAlongPiStar_isPullback J C chi hinv D.truth
    have hInitPb : IsInitial (pullbackAlongPiStar J C chi hinv D.truth) :=
      internalPresheaf_isInitial_of_carrier J C
        (isInitial_of_to_initial J hI₀ (hp.lift (pullback.fst _ _) (pullback.snd _ _)
          pullback.condition))
    let eI : init ≅ pullbackAlongPiStar J C chi hinv D.truth := hI.uniqueUpToIso hInitPb
    refine ⟨(homToPiStarEquiv J C P D.sig).symm ⟨chi, hinv⟩,
      eI.hom ≫ pullbackAlongPiStarSnd J C chi hinv D.truth, ?_⟩
    have hfst : eI.hom ≫ pullbackAlongPiStarFst J C chi hinv D.truth = hI.to P := hI.hom_ext _ _
    have htop : IsPullback (hI.to P) eI.hom (𝟙 P) (pullbackAlongPiStarFst J C chi hinv D.truth) :=
      IsPullback.of_vert_isIso ⟨(Category.comp_id _).trans hfst.symm⟩
    have hp' := htop.paste_vert hpb
    rwa [Category.id_comp] at hp'
  · rcases hc₁ with ⟨chi₁, u₁, hp₁⟩
    rcases hc₂ with ⟨chi₂, u₂, hp₂⟩
    have hcm₁ := carrier_isPullback_of_piStar J C hp₁
    have hcm₂ := carrier_isPullback_of_piStar J C hp₂
    have : Mono m₁.hom := (isPullback_mono_fst hcm₁)
    have : Mono m₂.hom := (isPullback_mono_fst hcm₂)
    let w := joinSubsheafIncl J m₁.hom m₂.hom
    have : Mono w := joinSubsheafIncl_mono J m₁.hom m₂.hom
    have hw_least := joinSubsheafIncl_isLeast J m₁.hom m₂.hom
    obtain ⟨chi, uw, hpw⟩ := hJ.2 m₁.hom m₂.hom w ⟨_, _, hcm₁⟩ ⟨_, _, hcm₂⟩ hw_least
    obtain ⟨v₁, _, hv₁_val, hv₁_act⟩ := act_pullback_both J C hp₁
    obtain ⟨v₂, _, hv₂_val, hv₂_act⟩ := act_pullback_both J C hp₂
    obtain ⟨r_val, hr_val⟩ := isPullback_joinSubsheaf J P.actVal m₁.hom m₂.hom hv₁_val hv₂_val
    obtain ⟨r_act, hr_act⟩ := isPullback_joinSubsheaf J P.act m₁.hom m₂.hom hv₁_act hv₂_act
    have hinv : P.actVal ≫ chi = P.act ≫ chi :=
      D.char_unique (hr_val.paste_vert hpw) (hr_act.paste_vert hpw)
    let wP := pullbackAlongPiStarFst J C chi hinv D.truth
    have hwP_pb := pullbackAlongPiStar_isPullback J C chi hinv D.truth
    have : Mono D.truth := D.mono_truth
    have : Mono ((piStar J C).map D.truth) := piStar_map_mono J C D.truth
    have : Mono wP.hom := isPullback_mono_fst (IsPullback.of_hasPullback chi D.truth)
    have : Mono wP := isPullback_mono_fst hwP_pb
    have : Mono j.hom := mono_hom_of_mono J C j
    let isoW : pullback chi D.truth ≅ joinSubsheafObj J m₁.hom m₂.hom :=
      IsLimit.conePointUniqueUpToIso (IsPullback.of_hasPullback chi D.truth).isLimit hpw.isLimit
    have hisoW : isoW.hom ≫ w = wP.hom :=
      IsLimit.conePointUniqueUpToIso_hom_comp
        (IsPullback.of_hasPullback chi D.truth).isLimit hpw.isLimit WalkingCospan.left
    have hm₁_le : Subobject.mk m₁ ≤ Subobject.mk wP :=
      Subobject.mk_le_mk_of_comm
        (liftHomOfMono J C m₁ wP (Subobject.ofMkLEMk _ _ hw_least.1.1 ≫ isoW.inv)
          ((Category.assoc _ isoW.inv wP.hom).trans ((congrArg _ ((congrArg (isoW.inv ≫
            ·) hisoW.symm).trans (isoW.inv_hom_id_assoc w))).trans (Subobject.ofMkLEMk_comp _))))
        (liftHomOfMono_comp J C m₁ wP _ _)
    have hm₂_le : Subobject.mk m₂ ≤ Subobject.mk wP :=
      Subobject.mk_le_mk_of_comm
        (liftHomOfMono J C m₂ wP (Subobject.ofMkLEMk _ _ hw_least.1.2 ≫ isoW.inv)
          ((Category.assoc _ isoW.inv wP.hom).trans ((congrArg _ ((congrArg (isoW.inv ≫
            ·) hisoW.symm).trans (isoW.inv_hom_id_assoc w))).trans (Subobject.ofMkLEMk_comp _))))
        (liftHomOfMono_comp J C m₂ wP _ _)
    have hj_le : Subobject.mk j ≤ Subobject.mk wP := hleast.2 ⟨hm₁_le, hm₂_le⟩
    have hw_le_j : Subobject.mk w ≤ Subobject.mk j.hom :=
      hw_least.2
        ⟨Subobject.mk_le_mk_of_comm (Subobject.ofMkLEMk _ _ hleast.1.1).hom
          (congrArg InternalPresheaf.Hom.hom (Subobject.ofMkLEMk_comp hleast.1.1)),
         Subobject.mk_le_mk_of_comm (Subobject.ofMkLEMk _ _ hleast.1.2).hom
          (congrArg InternalPresheaf.Hom.hom (Subobject.ofMkLEMk_comp hleast.1.2))⟩
    have hwP_le : Subobject.mk wP ≤ Subobject.mk j :=
      Subobject.mk_le_mk_of_comm
        (liftHomOfMono J C wP j (isoW.hom ≫ Subobject.ofMkLEMk _ _ hw_le_j)
          ((Category.assoc isoW.hom _ j.hom).trans
            ((congrArg _ (Subobject.ofMkLEMk_comp hw_le_j)).trans hisoW)))
        (liftHomOfMono_comp J C wP j _ _)
    let eJ : JJ ≅ pullbackAlongPiStar J C chi hinv D.truth :=
      Subobject.isoOfMkEqMk j wP (le_antisymm hj_le hwP_le)
    have heJ : eJ.hom ≫ wP = j := Subobject.ofMkLEMk_comp hj_le
    refine ⟨(homToPiStarEquiv J C P D.sig).symm ⟨chi, hinv⟩,
      eJ.hom ≫ pullbackAlongPiStarSnd J C chi hinv D.truth, ?_⟩
    exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      ((congrArg (· ≫ _) heJ.symm).trans
        ((Category.assoc eJ.hom wP _).trans
          ((congrArg _ hwP_pb.w).trans (Category.assoc _ _ _).symm)))
      (fun s => hwP_pb.lift s.fst s.snd s.condition ≫ eJ.inv)
      (fun s => (congrArg _ heJ.symm).trans
        ((Category.assoc _ eJ.inv _).trans
          ((congrArg _ (eJ.inv_hom_id_assoc wP)).trans (hwP_pb.lift_fst _ _ _))))
      (fun s => (Category.assoc _ eJ.inv _).trans
        ((congrArg _ (eJ.inv_hom_id_assoc _)).trans (hwP_pb.lift_snd _ _ _)))
      (fun s l hl₁ hl₂ => (Iso.eq_comp_inv eJ).mpr (hwP_pb.hom_ext
        (((Category.assoc l eJ.hom wP).trans ((congrArg _ heJ).trans hl₁)).trans
          (hwP_pb.lift_fst _ _ _).symm)
        (((Category.assoc l eJ.hom _).symm.trans hl₂).trans
          (hwP_pb.lift_snd _ _ _).symm))))

/-- `pmap J (𝟙 B) f : B ⨯ X ⟶ B ⨯ Y` is a pullback of `f` along `prod.snd`. -/
private lemma isPullback_prod_map_id {X Y : Sheaf J (Type u)} (B : Sheaf J (Type u)) (f : X ⟶ Y) :
    IsPullback (pmap J (𝟙 B) f) prod.snd (prod.snd : B ⨯ Y ⟶ Y) f :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk (pmap_snd J (𝟙 B) f)
    (fun s => prod.lift (s.fst ≫ prod.fst) s.snd)
    (fun s => prod.hom_ext
      (by rw [Category.assoc, pmap_fst, Category.comp_id, prod.lift_fst])
      (by rw [Category.assoc, pmap_snd, prod.lift_snd_assoc, ← s.condition]))
    (fun _ => prod.lift_snd _ _)
    (fun s l hl₁ hl₂ => prod.hom_ext
      (by rw [prod.lift_fst, ← hl₁, Category.assoc, pmap_fst, Category.comp_id])
      (hl₂.trans (prod.lift_snd _ _).symm)))

/-- Algebraic characterization of `D.ImpLe` via the internal meet `meetMor : D.sig ⨯ D.sig ⟶ D.sig`
on a dominance `D` in `Sheaf J (Type u)`. -/
private lemma exists_meetMor (D : Dominance (Sheaf J (Type u))) :
    ∃ meetMor : D.sig ⨯ D.sig ⟶ D.sig,
      ∀ {X : Sheaf J (Type u)} (p q : X ⟶ D.sig), D.ImpLe p q ↔ p = prod.lift p q ≫ meetMor := by
  have hc1 : IsClassifiedBy D.truth (pmap J (𝟙 D.term) D.truth : D.term ⨯ D.term ⟶ D.term ⨯
      D.sig) :=
    ⟨prod.snd, prod.snd, isPullback_prod_map_id J D.term D.truth⟩
  have hc2 : IsClassifiedBy D.truth (pmap J D.truth (𝟙 D.sig) : D.term ⨯ D.sig ⟶ D.sig ⨯ D.sig) :=
    ⟨prod.fst, prod.fst, (isPullback_prod_right J D.truth D.sig).flip⟩
  obtain ⟨meetMor, um, hmeet⟩ := D.comp_classified _ _ hc1 hc2
  have hcomp : (pmap J (𝟙 D.term) D.truth : D.term ⨯ D.term ⟶ D.term ⨯ D.sig) ≫
      pmap J D.truth (𝟙 D.sig) = pmap J D.truth D.truth :=
    prod.hom_ext
      (by rw [Category.assoc, pmap_fst, pmap_fst_assoc, Category.comp_id, pmap_fst])
      (by rw [Category.assoc, pmap_snd, Category.comp_id, pmap_snd, pmap_snd])
  rw [hcomp] at hmeet
  refine ⟨meetMor, fun {X} p q => ⟨fun hpq => ?_, fun heq U V m u n vt hm hn => ?_⟩⟩
  · have hp : IsPullback (pullback.fst _ _ : pullback p D.truth ⟶ X) (pullback.snd _ _) p
      D.truth :=
      IsPullback.of_hasPullback p D.truth
    have hq : IsPullback (pullback.fst _ _ : pullback q D.truth ⟶ X) (pullback.snd _ _) q
        D.truth :=
      IsPullback.of_hasPullback q D.truth
    obtain ⟨i, hi⟩ := hpq _ _ _ _ hp hq
    let gPair : pullback p D.truth ⟶ D.term ⨯ D.term :=
      prod.lift (pullback.snd _ _) (i ≫ pullback.snd _ _)
    have hg1 : gPair ≫ prod.fst = pullback.snd p D.truth := prod.lift_fst _ _
    have hg2 : gPair ≫ prod.snd = i ≫ pullback.snd q D.truth := prod.lift_snd _ _
    have hpair : IsPullback (pullback.fst _ _ : pullback p D.truth ⟶ X)
        gPair (prod.lift p q) (pmap J D.truth D.truth) :=
      IsPullback.of_isLimit (PullbackCone.IsLimit.mk
        (prod.hom_ext
          (by simp only [Category.assoc, prod.lift_fst, pmap_fst, hp.w]
              rw [← Category.assoc, hg1])
          (by simp only [Category.assoc, prod.lift_snd, pmap_snd]
              rw [← Category.assoc gPair, hg2, Category.assoc, ← hq.w, ← Category.assoc i, hi]))
        (fun s => hp.lift s.fst (s.snd ≫ prod.fst)
          (by have e := congrArg (· ≫ prod.fst) s.condition
              simpa only [Category.assoc, prod.lift_fst, pmap_fst] using e))
        (fun _ => hp.lift_fst _ _ _)
        (fun s =>
          have : Mono D.truth := D.mono_truth
          prod.hom_ext (by rw [Category.assoc, hg1, hp.lift_snd])
            ((cancel_mono D.truth).mp (by
              have hs := congrArg (· ≫ prod.snd) s.condition
              simp only [Category.assoc, prod.lift_snd, pmap_snd] at hs
              have hws : s.fst ≫ p = (s.snd ≫ prod.fst) ≫ D.truth := by
                have e := congrArg (· ≫ prod.fst) s.condition
                simpa only [Category.assoc, prod.lift_fst, pmap_fst] using e
              calc (hp.lift s.fst (s.snd ≫ prod.fst) hws ≫ gPair) ≫ prod.snd ≫ D.truth
                  = hp.lift s.fst (s.snd ≫ prod.fst) hws ≫ (i ≫ pullback.fst _ _) ≫ q :=
                      (mid4r J _ hg2 D.truth).trans (congrArg _ ((Category.assoc _ _ _).trans
                        ((congrArg _ hq.w.symm).trans (Category.assoc _ _ _).symm)))
                _ = (hp.lift s.fst (s.snd ≫ prod.fst) hws ≫ pullback.fst _ _) ≫ q := by
                      rw [hi, ← Category.assoc]
                _ = (s.snd ≫ prod.snd) ≫ D.truth := by rw [hp.lift_fst, hs, Category.assoc])))
        (fun s l hl₁ hl₂ => hp.hom_ext (hl₁.trans (hp.lift_fst _ _ _).symm)
          (((Category.assoc l gPair _).trans (congrArg (l ≫ ·) hg1)).symm.trans
            ((congrArg (· ≫ prod.fst) hl₂).trans (hp.lift_snd _ _ _).symm))))
    exact D.char_unique hp (hpair.paste_vert hmeet)
  · have hm' : (m ≫ prod.lift p q) ≫ meetMor = u ≫ D.truth := by
      rw [Category.assoc, ← heq]; exact hm.w
    let r : U ⟶ D.term ⨯ D.term := hmeet.lift (m ≫ prod.lift p q) u hm'
    have hr : m ≫ q = (r ≫ prod.snd) ≫ D.truth := by
      have e := congrArg (· ≫ prod.snd) (hmeet.lift_fst (m ≫ prod.lift p q) u hm')
      have el : (m ≫ prod.lift p q) ≫ prod.snd = m ≫ q := by rw [Category.assoc, prod.lift_snd]
      have er : (r ≫ pmap J D.truth D.truth) ≫ prod.snd = (r ≫ prod.snd) ≫ D.truth := by
        rw [Category.assoc, pmap_snd, Category.assoc]
      exact el.symm.trans (e.symm.trans er)
    exact ⟨hn.lift m (r ≫ prod.snd) hr, hn.lift_fst _ _ _⟩

/-- Under `piShriekHomEquiv`, implication in `liftDominance J C D` matches implication in `D`. -/
private lemma liftDominance_impLe_iff (D : Dominance (Sheaf J (Type u))) {W : InternalPresheaf C}
    (p q : W ⟶ (piStar J C).obj D.sig) :
    (liftDominance J C D).ImpLe p q ↔
      D.ImpLe ((piShriekHomEquiv J C W D.sig).symm p) ((piShriekHomEquiv J C W D.sig).symm q) := by
  obtain ⟨meetMor, hmeet⟩ := exists_meetMor J D
  let pT := (piShriekHomEquiv J C W D.sig).symm p
  let qT := (piShriekHomEquiv J C W D.sig).symm q
  let πW := coequalizer.π W.actVal W.act
  have hp0 : p.hom ≫ prod.snd = πW ≫ pT := (coequalizer.π_desc _ _).symm
  have hq0 : q.hom ≫ prod.snd = πW ≫ qT := (coequalizer.π_desc _ _).symm
  have h1 : (liftDominance J C D).ImpLe p q ↔ D.ImpLe (p.hom ≫ prod.snd) (q.hom ≫ prod.snd) := by
    refine ⟨fun h U V m u n vt hm hn => ?_, fun h U V m u n vt hm hn => ?_⟩
    · have kp := (homToPiStarEquiv J C W D.sig p).2
      have kq := (homToPiStarEquiv J C W D.sig q).2
      have hpbP := pullbackAlongPiStar_isPullback J C (p.hom ≫ prod.snd) kp D.truth
      have hpbQ := pullbackAlongPiStar_isPullback J C (q.hom ≫ prod.snd) kq D.truth
      have ep : (homToPiStarEquiv J C W D.sig).symm ⟨p.hom ≫ prod.snd, kp⟩ = p :=
        (homToPiStarEquiv J C W D.sig).symm_apply_apply p
      have eq' : (homToPiStarEquiv J C W D.sig).symm ⟨q.hom ≫ prod.snd, kq⟩ = q :=
        (homToPiStarEquiv J C W D.sig).symm_apply_apply q
      rw [ep] at hpbP; rw [eq'] at hpbQ
      obtain ⟨i, hi⟩ := h _ _ _ _ hpbP hpbQ
      let lU : U ⟶ pullback (p.hom ≫ prod.snd) D.truth := pullback.lift m u hm.w
      exact ⟨hn.lift m (lU ≫ i.hom ≫ pullback.snd _ _) (by
        have hi0 : i.hom ≫ pullback.fst _ _ = pullback.fst _ _ :=
            congrArg InternalPresheaf.Hom.hom hi
        have hpc : pullback.snd (q.hom ≫ prod.snd) D.truth ≫ D.truth =
            pullback.fst _ _ ≫ q.hom ≫ prod.snd := pullback.condition.symm
        calc m ≫ q.hom ≫ prod.snd = (lU ≫ pullback.fst _ _) ≫ q.hom ≫ prod.snd :=
                congrArg (· ≫ _) (pullback.lift_fst _ _ _).symm
          _ = lU ≫ i.hom ≫ (pullback.fst _ _ ≫ (q.hom ≫ prod.snd)) :=
                (congrArg (· ≫ _) (congrArg (lU ≫ ·) hi0.symm)).trans
                  ((Category.assoc lU _ _).trans (congrArg (lU ≫ ·) (Category.assoc i.hom _ _)))
          _ = (lU ≫ i.hom ≫ pullback.snd _ _) ≫ D.truth :=
                (congrArg (lU ≫ ·) (congrArg (i.hom ≫ ·) hpc.symm)).trans
                  ((congrArg (lU ≫ ·) (Category.assoc _ _ _).symm).trans
                    (Category.assoc _ _ _).symm)), hn.lift_fst _ _ _⟩
    · have hcm := carrier_isPullback_of_piStar J C hm
      have hcn := carrier_isPullback_of_piStar J C hn
      have : Mono D.truth := D.mono_truth
      have : Mono n.hom := (isPullback_mono_fst hcn)
      obtain ⟨i₀, hi₀⟩ := h _ _ _ _ hcm hcn
      exact ⟨liftHomOfMono J C m n i₀ hi₀, InternalPresheafHom_ext hi₀⟩
  rw [h1, hp0, hq0, hmeet, hmeet]
  have hlift : prod.lift (πW ≫ pT) (πW ≫ qT) ≫ meetMor = πW ≫ prod.lift pT qT ≫ meetMor := by
    rw [← plift_comp J πW pT qT, Category.assoc]
  rw [hlift]
  exact ⟨fun h => (cancel_epi πW).mp h, fun h => congrArg (πW ≫ ·) h⟩

/-- The lifted dominance `liftDominance J C D` satisfies Phoa's principle. -/
lemma liftDominance_phoa {D : Dominance (Sheaf J (Type u))} (hP : D.SatisfiesPhoaPrinciple) :
    (liftDominance J C D).SatisfiesPhoaPrinciple := by
  rcases hP with ⟨init, hI, bot, u₀, hbot, hphoa⟩
  let D' := liftDominance J C D
  let hI' := piStar_isInitial J C hI
  refine ⟨(piStar J C).obj init, hI', (piStar J C).map bot, (piStar J C).map u₀, ?_, ?_⟩
  · have heq : hI'.to D'.term = (piStar J C).map (hI.to D.term) := hI'.hom_ext _ _
    rw [heq]
    exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (by show (piStar J C).map (hI.to D.term) ≫ (piStar J C).map bot = (piStar J C).map u₀ ≫
            (piStar J C).map D.truth
          rw [← (piStar J C).map_comp, ← (piStar J C).map_comp, hbot.w])
      (fun s => (homToPiStarEquiv J C s.pt init).symm
        ⟨hbot.lift (s.fst.hom ≫ prod.snd) (s.snd.hom ≫ prod.snd) (by
          have e := congrArg (fun q => q.hom ≫ prod.snd) s.condition
          have h1 : (s.fst ≫ (piStar J C).map bot).hom ≫ prod.snd = (s.fst.hom ≫ prod.snd) ≫ bot :=
            (Category.assoc s.fst.hom (pmap J (𝟙 C.obj) _) _).trans
              ((congrArg (s.fst.hom ≫ ·) (pmap_snd J _ _)).trans (Category.assoc _ _ _).symm)
          have h2 : (s.snd ≫ D'.truth).hom ≫ prod.snd = (s.snd.hom ≫ prod.snd) ≫ D.truth :=
            (Category.assoc s.snd.hom (pmap J (𝟙 C.obj) _) _).trans
              ((congrArg (s.snd.hom ≫ ·) (pmap_snd J _ _)).trans (Category.assoc _ _ _).symm)
          exact h1.symm.trans (e.trans h2)), by
          have : Mono D.truth := D.mono_truth
          have : Mono (hI.to D.term) := isPullback_mono_fst hbot
          apply (cancel_mono (hI.to D.term)).mp
          simp only [Category.assoc, hbot.lift_fst]
          exact (homToPiStarEquiv J C s.pt D.term s.fst).2⟩)
      (fun s =>
        have h1 : ∀ (α : s.pt ⟶ (piStar J C).obj init),
            (α ≫ (piStar J C).map (hI.to D.term)).hom ≫ prod.snd =
              (α.hom ≫ prod.snd) ≫ hI.to D.term := fun α =>
          (Category.assoc α.hom (pmap J (𝟙 C.obj) _) _).trans
            ((congrArg (α.hom ≫ ·) (pmap_snd J _ _)).trans (Category.assoc _ _ _).symm)
        (homToPiStarEquiv J C s.pt D.term).injective (Subtype.ext
          ((h1 _).trans ((congrArg (· ≫ hI.to D.term) (prod.lift_snd s.pt.proj _)).trans
            (hbot.lift_fst _ _ _)))))
      (fun s =>
        have h1u : ∀ (α : s.pt ⟶ (piStar J C).obj init),
            (α ≫ (piStar J C).map u₀).hom ≫ prod.snd = (α.hom ≫ prod.snd) ≫ u₀ := fun α =>
          (Category.assoc α.hom (pmap J (𝟙 C.obj) _) _).trans
            ((congrArg (α.hom ≫ ·) (pmap_snd J _ _)).trans (Category.assoc _ _ _).symm)
        (homToPiStarEquiv J C s.pt D.term).injective (Subtype.ext
          ((h1u _).trans ((congrArg (· ≫ u₀) (prod.lift_snd s.pt.proj _)).trans
            (hbot.lift_snd _ _ _)))))
      (fun s l hl₁ _ => by
        have : Mono D.truth := D.mono_truth
        have : Mono (hI.to D.term) := isPullback_mono_fst hbot
        have h1 : ∀ (α : s.pt ⟶ (piStar J C).obj init),
            (α ≫ (piStar J C).map (hI.to D.term)).hom ≫ prod.snd =
              (α.hom ≫ prod.snd) ≫ hI.to D.term := fun α =>
          (Category.assoc α.hom (pmap J (𝟙 C.obj) _) _).trans
            ((congrArg (α.hom ≫ ·) (pmap_snd J _ _)).trans (Category.assoc _ _ _).symm)
        apply (homToPiStarEquiv J C s.pt init).injective
        refine Subtype.ext ((cancel_mono (hI.to D.term)).mp ?_)
        have e := congrArg (fun q => q.hom ≫ prod.snd) hl₁
        exact (h1 l).symm.trans (e.trans
          ((hbot.lift_fst _ _ _).symm.trans
            (congrArg (· ≫ hI.to D.term) (prod.lift_snd s.pt.proj _).symm)))))
  · intro W WS fst snd i₀ i₁ hlim hi₀1 hi₀2 hi₁1 hi₁2
    let PWS := prodPiStarObj J C W D.sig
    let hPWS := prodPiStarIsLimit J C W D.sig
    let eWS : WS ≅ PWS := IsLimit.conePointUniqueUpToIso hlim hPWS
    have heFst : eWS.hom ≫ prodPiStarFst J C W D.sig = fst :=
      IsLimit.conePointUniqueUpToIso_hom_comp hlim hPWS ⟨WalkingPair.left⟩
    have heSnd : eWS.hom ≫ prodPiStarSnd J C W D.sig = snd :=
      IsLimit.conePointUniqueUpToIso_hom_comp hlim hPWS ⟨WalkingPair.right⟩
    let W₀ : Sheaf J (Type u) := (piShriek J C).obj W
    let frob := frobeniusIso J C W D.sig
    let j₀ : W₀ ⟶ W₀ ⨯ D.sig := prod.lift (𝟙 W₀) (D.isTerminal.from W₀ ≫ bot)
    let j₁ : W₀ ⟶ W₀ ⨯ D.sig := prod.lift (𝟙 W₀) (D.isTerminal.from W₀ ≫ D.truth)
    have ⟨hmon, hbij⟩ := hphoa (prod.fst : W₀ ⨯ D.sig ⟶ W₀) prod.snd j₀ j₁ (prodIsProd W₀ D.sig)
      (prod.lift_fst _ _) (prod.lift_snd _ _) (prod.lift_fst _ _) (prod.lift_snd _ _)
    let tr : (WS ⟶ D'.sig) ≃ (W₀ ⨯ D.sig ⟶ D.sig) :=
      { toFun := fun g => frob.inv ≫ (piShriekHomEquiv J C PWS D.sig).symm (eWS.inv ≫ g)
        invFun := fun k => eWS.hom ≫ piShriekHomEquiv J C PWS D.sig (frob.hom ≫ k)
        left_inv := fun g => by simp
        right_inv := fun k => by simp }
    have eval_eq : ∀ (i : W ⟶ WS) (b : D.term ⟶ D.sig),
        i ≫ fst = 𝟙 W → i ≫ snd = D'.isTerminal.from W ≫ (piStar J C).map b →
        ∀ g : WS ⟶ D'.sig,
          (piShriekHomEquiv J C W D.sig).symm (i ≫ g) =
            prod.lift (𝟙 W₀) (D.isTerminal.from W₀ ≫ b) ≫ tr g := by
      intro i b hi1 hi2 g
      have hie : i ≫ eWS.hom =
          ({ hom := prod.lift (𝟙 W.carrier) (D.isTerminal.from W.carrier ≫ b)
             hom_proj := by dsimp [PWS, prodPiStarObj]; rw [prod.lift_fst_assoc, Category.id_comp]
             hom_act := fun qx hqm hqv => prod.hom_ext
               (by
                 have hq1 : qx ≫ prod.fst = 𝟙 W.actObj :=
                   W.isPullback.hom_ext
                     ((Category.assoc qx _ _).symm.trans (hqm.trans (Category.id_comp _).symm))
                     (by have e := congrArg (· ≫ prod.fst) hqv
                         have el : (qx ≫ PWS.actVal) ≫ prod.fst = (qx ≫ prod.fst) ≫ W.actVal :=
                           (Category.assoc qx _ _).trans ((congrArg _ (pmap_fst J _ _)).trans
                             (Category.assoc _ _ _).symm)
                         have er : (W.actVal ≫
                             prod.lift (𝟙 W.carrier) (D.isTerminal.from W.carrier ≫ b)) ≫
                               prod.fst =
                             𝟙 W.actObj ≫ W.actVal :=
                           (Category.assoc _ _ _).trans ((congrArg _ (prod.lift_fst _ _)).trans
                             ((Category.comp_id _).trans (Category.id_comp _).symm))
                         exact el.symm.trans (e.trans er))
                 have hl : (W.act ≫ prod.lift (𝟙 W.carrier) (D.isTerminal.from W.carrier ≫ b)) ≫
                     prod.fst = W.act :=
                   (Category.assoc _ _ _).trans ((congrArg _ (prod.lift_fst _ _)).trans
                     (Category.comp_id _))
                 have hr : (qx ≫ PWS.act) ≫ prod.fst = W.act :=
                   (Category.assoc qx _ _).trans ((congrArg _ (pmap_fst J _ _)).trans
                     ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫
                       W.act) hq1).trans (Category.id_comp _))))
                 exact hl.trans hr.symm)
               (by
                 have e := congrArg (· ≫ prod.snd) hqv
                 have el : (qx ≫ PWS.actVal) ≫ prod.snd = qx ≫ prod.snd :=
                   (Category.assoc qx _ _).trans ((congrArg _ (pmap_snd J _ _)).trans
                     (congrArg _ (Category.comp_id _)))
                 have er : (W.actVal ≫ prod.lift (𝟙 W.carrier) (D.isTerminal.from W.carrier ≫ b)) ≫
                     prod.snd =
                     (W.actVal ≫ D.isTerminal.from W.carrier) ≫ b :=
                   (Category.assoc _ _ _).trans ((congrArg _ (prod.lift_snd _ _)).trans
                     (Category.assoc _ _ _).symm)
                 have hl : (W.act ≫ prod.lift (𝟙 W.carrier) (D.isTerminal.from W.carrier ≫ b)) ≫
                     prod.snd =
                     (W.act ≫ D.isTerminal.from W.carrier) ≫ b :=
                   (Category.assoc _ _ _).trans ((congrArg _ (prod.lift_snd _ _)).trans
                     (Category.assoc _ _ _).symm)
                 have hr : (qx ≫ PWS.act) ≫ prod.snd = qx ≫ prod.snd :=
                   (Category.assoc qx _ _).trans ((congrArg _ (pmap_snd J _ _)).trans
                     (congrArg _ (Category.comp_id _)))
                 exact hl.trans ((congrArg (· ≫ b) (D.isTerminal.hom_ext _ _)).trans
                   ((el.symm.trans (e.trans er)).symm.trans hr.symm))) } : W ⟶ PWS) := by
        apply InternalPresheafHom_ext
        apply prod.hom_ext
        · have := congrArg InternalPresheaf.Hom.hom ((Category.assoc i _ _).symm.trans
            ((congrArg (i ≫ ·) heFst).trans hi1))
          exact this.trans (prod.lift_fst _ _).symm
        · have := congrArg (fun q => q.hom ≫ prod.snd) ((Category.assoc i _ _).symm.trans
            ((congrArg (i ≫ ·) heSnd).trans hi2))
          have hl : ((i ≫ eWS.hom) ≫ prodPiStarSnd J C W D.sig).hom ≫ prod.snd =
              (i ≫ eWS.hom).hom ≫ prod.snd :=
            (Category.assoc (i ≫ eWS.hom).hom _ _).trans
              ((congrArg _ (pmap_snd J _ _)).trans (congrArg _ (Category.comp_id _)))
          have hr : (D'.isTerminal.from W ≫ (piStar J C).map b).hom ≫ prod.snd =
              (D.isTerminal.from W.carrier) ≫ b :=
            (Category.assoc _ _ _).trans ((congrArg _ (pmap_snd J _ _)).trans
              (prod.lift_snd_assoc _ _ _))
          exact (hl.symm.trans (this.trans hr)).trans (prod.lift_snd _ _).symm
      apply (cancel_epi (coequalizer.π W.actVal W.act)).mp
      have hπ : coequalizer.π W.actVal W.act ≫
          prod.lift (𝟙 W₀) (D.isTerminal.from W₀ ≫ b) ≫ frob.inv =
          prod.lift (𝟙 W.carrier) (D.isTerminal.from W.carrier ≫ b) ≫
            coequalizer.π PWS.actVal PWS.act := by
        apply (cancel_mono frob.hom).mp
        have hL1 : (coequalizer.π W.actVal W.act ≫
            prod.lift (𝟙 W₀) (D.isTerminal.from W₀ ≫ b) ≫ frob.inv) ≫ frob.hom =
            coequalizer.π W.actVal W.act ≫ prod.lift (𝟙 W₀) (D.isTerminal.from W₀ ≫ b) := by
          rw [Category.assoc, Category.assoc, frob.inv_hom_id, Category.comp_id]
        have hR1 : (prod.lift (𝟙 W.carrier) (D.isTerminal.from W.carrier ≫ b) ≫
            coequalizer.π PWS.actVal PWS.act) ≫ frob.hom =
            prod.lift (𝟙 W.carrier) (D.isTerminal.from W.carrier ≫ b) ≫
              pmap J (coequalizer.π W.actVal W.act) (𝟙 D.sig) :=
          (Category.assoc _ _ _).trans (congrArg _ (frobeniusIso_π J C W D.sig))
        have hmid : coequalizer.π W.actVal W.act ≫ prod.lift (𝟙 W₀) (D.isTerminal.from W₀ ≫ b) =
            prod.lift (𝟙 W.carrier) (D.isTerminal.from W.carrier ≫ b) ≫
              pmap J (coequalizer.π W.actVal W.act) (𝟙 D.sig) :=
          prod.hom_ext
            (((Category.assoc _ _ _).trans
              ((congrArg _ (prod.lift_fst _ _)).trans (Category.comp_id _))).trans
              ((Category.assoc _ _ _).trans
                ((congrArg _ (pmap_fst J (coequalizer.π W.actVal W.act) (𝟙 D.sig))).trans
                  ((prod.lift_fst_assoc _ _ _).trans (Category.id_comp _)))).symm)
            (((Category.assoc _ _ _).trans
              ((congrArg _ (prod.lift_snd _ _)).trans
                ((Category.assoc _ _ b).symm.trans
                  (congrArg (· ≫ b) (D.isTerminal.hom_ext _ _))))).trans
              ((Category.assoc _ _ _).trans
                ((congrArg _ ((pmap_snd J (coequalizer.π W.actVal W.act) (𝟙 D.sig)).trans
                  (Category.comp_id _))).trans (prod.lift_snd _ _))).symm)
        exact hL1.trans (hmid.trans hR1.symm)
      have hR0 : coequalizer.π W.actVal W.act ≫
          prod.lift (𝟙 W₀) (D.isTerminal.from W₀ ≫ b) ≫ tr g =
          (prod.lift (𝟙 W.carrier) (D.isTerminal.from W.carrier ≫ b) ≫
            coequalizer.π PWS.actVal PWS.act) ≫
            (piShriekHomEquiv J C PWS D.sig).symm (eWS.inv ≫ g) :=
        ((congrArg (coequalizer.π W.actVal W.act ≫ ·) (Category.assoc _ frob.inv _).symm).trans
          (Category.assoc _ _ _).symm).trans (congrArg (· ≫ _) hπ)
      have hL : coequalizer.π W.actVal W.act ≫ (piShriekHomEquiv J C W D.sig).symm (i ≫ g) =
          (i ≫ eWS.hom).hom ≫ (eWS.inv ≫ g).hom ≫ prod.snd :=
        (coequalizer.π_desc _ _).trans
          ((congrArg (fun r => r.hom ≫ prod.snd)
            ((Category.assoc i eWS.hom _).trans (congrArg (i ≫
              ·) (eWS.hom_inv_id_assoc g))).symm).trans
            (Category.assoc _ _ _))
      have hR : coequalizer.π PWS.actVal PWS.act ≫
          (piShriekHomEquiv J C PWS D.sig).symm (eWS.inv ≫ g) =
          (eWS.inv ≫ g).hom ≫ prod.snd := coequalizer.π_desc _ _
      exact hL.trans ((congrArg (fun r => r.hom ≫ _) hie).trans
        (((Category.assoc _ _ _).trans (congrArg _ hR)).symm.trans hR0.symm))
    refine ⟨fun g => ?_, fun p q hpq => ?_⟩
    · refine (liftDominance_impLe_iff J C (D := D) (i₀ ≫ g) (i₁ ≫ g)).mpr ?_
      rw [eval_eq i₀ bot hi₀1 hi₀2 g, eval_eq i₁ D.truth hi₁1 hi₁2 g]
      exact hmon (tr g)
    · have hpq' : D.ImpLe _ _ := (liftDominance_impLe_iff J C (D := D) p q).mp hpq
      obtain ⟨k, ⟨hk₀, hk₁⟩, huniq⟩ := hbij _ _ hpq'
      refine ⟨tr.symm k, ⟨?_, ?_⟩, fun g ⟨hg₀, hg₁⟩ => ?_⟩
      · apply (piShriekHomEquiv J C W D.sig).symm.injective
        exact (eval_eq i₀ bot hi₀1 hi₀2 (tr.symm k)).trans
          ((congrArg _ (tr.apply_symm_apply k)).trans hk₀)
      · apply (piShriekHomEquiv J C W D.sig).symm.injective
        exact (eval_eq i₁ D.truth hi₁1 hi₁2 (tr.symm k)).trans
          ((congrArg _ (tr.apply_symm_apply k)).trans hk₁)
      · apply tr.injective
        rw [tr.apply_symm_apply]
        exact huniq (tr g)
          ⟨(eval_eq i₀ bot hi₀1 hi₀2 g).symm.trans (congrArg _ hg₀),
           (eval_eq i₁ D.truth hi₁1 hi₁2 g).symm.trans (congrArg _ hg₁)⟩

/-! #### Partial map classifier on `InternalPresheaf C` -/

private noncomputable def pmcRho {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D) :
    C.obj ⨯ D.sig ⟶ P.lift.obj C.obj :=
  (P.classify_partial (pmap J (𝟙 C.obj) D.truth) prod.fst
    ⟨prod.snd, prod.snd, isPullback_prod_map_id J C.obj D.truth⟩).choose

private lemma pmcRho_isPullback {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D) :
    IsPullback (pmap J (𝟙 C.obj) D.truth) prod.fst (pmcRho J C P) (P.eta.app C.obj) :=
  (P.classify_partial (pmap J (𝟙 C.obj) D.truth) prod.fst
    ⟨prod.snd, prod.snd, isPullback_prod_map_id J C.obj D.truth⟩).choose_spec.1

private lemma mono_eta {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D) (X : Sheaf J
  (Type u)) :
    Mono (P.eta.app X) := by
  have : Mono D.truth := D.mono_truth
  rcases P.eta_classified X with ⟨_, _, hp⟩
  exact (isPullback_mono_fst hp)

private lemma pmcRho_truth {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D) :
    prod.lift (𝟙 C.obj) (D.isTerminal.from C.obj ≫ D.truth) ≫ pmcRho J C P = P.eta.app C.obj := by
  have : Mono D.truth := D.mono_truth
  have : Mono (P.eta.app C.obj) := mono_eta J P C.obj
  let gT : C.obj ⟶ C.obj ⨯ D.term := prod.lift (𝟙 C.obj) (D.isTerminal.from C.obj)
  have hgT1 : gT ≫ prod.fst = 𝟙 C.obj := prod.lift_fst _ _
  have hgT2 : gT ≫ prod.snd = D.isTerminal.from C.obj := prod.lift_snd _ _
  have h1 : IsPullback (𝟙 C.obj) gT
      (prod.lift (𝟙 C.obj) (D.isTerminal.from C.obj ≫ D.truth)) (pmap J (𝟙 C.obj) D.truth) :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (prod.hom_ext
        (by simp only [Category.assoc, Category.id_comp, Category.comp_id, prod.lift_fst, pmap_fst]
            exact hgT1.symm)
        (by simp only [Category.assoc, Category.id_comp, prod.lift_snd, pmap_snd]
            exact (congrArg (· ≫ D.truth) hgT2).symm.trans (Category.assoc _ _ _)))
      (fun s => s.fst)
      (fun _ => Category.comp_id _)
      (fun s => prod.hom_ext
        (by have e := congrArg (· ≫ prod.fst) s.condition
            simp only [Category.assoc, prod.lift_fst, pmap_fst, Category.comp_id] at e
            exact ((Category.assoc s.fst gT _).trans ((congrArg _ hgT1).trans
              (Category.comp_id _))).trans e)
        (D.isTerminal.hom_ext _ _))
      (fun _ _ hl₁ _ => by simpa using hl₁))
  have h2 := h1.paste_vert (pmcRho_isPullback J C P)
  rw [hgT1] at h2
  have hid : IsClassifiedBy D.truth (𝟙 C.obj) :=
    ⟨D.isTerminal.from C.obj ≫ D.truth, D.isTerminal.from C.obj,
      IsPullback.of_isLimit (PullbackCone.IsLimit.mk (Category.id_comp _)
        (fun s => s.fst) (fun _ => Category.comp_id _) (fun _ => D.isTerminal.hom_ext _ _)
        (fun _ _ hl _ => by simpa using hl))⟩
  have hid_eta : IsPullback (𝟙 C.obj) (𝟙 C.obj) (P.eta.app C.obj) (P.eta.app C.obj) :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk rfl (fun s => s.fst)
      (fun _ => Category.comp_id _)
      (fun s => (Category.comp_id _).trans ((cancel_mono (P.eta.app C.obj)).mp s.condition))
      (fun _ _ hl _ => hl.trans (Category.comp_id _).symm))
  exact (P.classify_partial (𝟙 C.obj) (𝟙 C.obj) hid).unique h2 hid_eta

private noncomputable def liftCarrier {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier
  D)
    (X : InternalPresheaf C) : Sheaf J (Type u) :=
  pullback (pmcRho J C P) (P.lift.map X.proj)

private noncomputable def liftProj {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D)
    (X : InternalPresheaf C) : liftCarrier J C P X ⟶ C.obj :=
  pullback.fst _ _ ≫ prod.fst

private noncomputable def liftDom {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D)
    (X : InternalPresheaf C) : liftCarrier J C P X ⟶ D.sig :=
  pullback.fst _ _ ≫ prod.snd

private noncomputable def liftVal {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D)
    (X : InternalPresheaf C) : liftCarrier J C P X ⟶ P.lift.obj X.carrier :=
  pullback.snd _ _

private noncomputable def liftEta0 {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D)
    (X : InternalPresheaf C) : X.carrier ⟶ liftCarrier J C P X :=
  pullback.lift (prod.lift X.proj (D.isTerminal.from X.carrier ≫ D.truth)) (P.eta.app X.carrier)
    (by
      have heq : prod.lift X.proj (D.isTerminal.from X.carrier ≫ D.truth) =
          X.proj ≫ prod.lift (𝟙 C.obj) (D.isTerminal.from C.obj ≫ D.truth) :=
        prod.hom_ext (by rw [prod.lift_fst, Category.assoc, prod.lift_fst, Category.comp_id])
          (by rw [prod.lift_snd, Category.assoc, prod.lift_snd, ← Category.assoc]
              exact congrArg (· ≫ D.truth) (D.isTerminal.hom_ext _ _))
      rw [heq, Category.assoc, pmcRho_truth]; exact P.eta.naturality X.proj)

private lemma liftEta0_proj {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D)
    (X : InternalPresheaf C) : liftEta0 J C P X ≫ liftProj J C P X = X.proj :=
  (Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ prod.fst) (pullback.lift_fst _ _ _)).trans (prod.lift_fst _ _))

private lemma liftEta0_val_isPullback {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier
  D)
    (X : InternalPresheaf C) :
    IsPullback (liftEta0 J C P X) (𝟙 X.carrier) (liftVal J C P X) (P.eta.app X.carrier) :=
  IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    (by rw [Category.id_comp]; exact pullback.lift_snd _ _ _)
    (fun s => s.snd)
    (fun s => by
      have hcomm : (s.fst ≫ pullback.fst _ _) ≫ pmcRho J C P =
          (s.snd ≫ X.proj) ≫ P.eta.app C.obj := by
        have hpc : pullback.fst (pmcRho J C P) (P.lift.map X.proj) ≫ pmcRho J C P =
            liftVal J C P X ≫ P.lift.map X.proj := pullback.condition
        calc (s.fst ≫ pullback.fst _ _) ≫ pmcRho J C P
            = (s.fst ≫ liftVal J C P X) ≫ P.lift.map X.proj :=
                (Category.assoc _ _ _).trans ((congrArg _ hpc).trans (Category.assoc _ _ _).symm)
          _ = s.snd ≫ (P.eta.app X.carrier ≫ P.lift.map X.proj) := by
                rw [s.condition, Category.assoc]
          _ = (s.snd ≫ X.proj) ≫ P.eta.app C.obj := by
                rw [← P.eta.naturality X.proj]; exact (Category.assoc _ _ _).symm
      let r := (pmcRho_isPullback J C P).lift (s.fst ≫ pullback.fst _ _) (s.snd ≫ X.proj) hcomm
      have hr1 : r ≫ pmap J (𝟙 C.obj) D.truth = s.fst ≫ pullback.fst _ _ :=
        (pmcRho_isPullback J C P).lift_fst _ _ hcomm
      have hr2 : r ≫ prod.fst = s.snd ≫ X.proj :=
        (pmcRho_isPullback J C P).lift_snd _ _ hcomm
      have he1 : liftEta0 J C P X ≫ pullback.fst (pmcRho J C P) (P.lift.map X.proj) =
          prod.lift X.proj (D.isTerminal.from X.carrier ≫ D.truth) := pullback.lift_fst _ _ _
      have he2 : liftEta0 J C P X ≫ pullback.snd (pmcRho J C P) (P.lift.map X.proj) =
          P.eta.app X.carrier := pullback.lift_snd _ _ _
      refine pullback.hom_ext (prod.hom_ext ?_ ?_)
        (((Category.assoc s.snd _ _).trans (congrArg _ he2)).trans
          ((Category.id_comp _).symm.trans s.condition.symm))
      · have e := congrArg (· ≫ prod.fst) hr1
        simp only [Category.assoc, pmap_fst, Category.comp_id] at e
        have hl := (mid4 J s.snd he1 prod.fst).trans (congrArg _ (prod.lift_fst _ _))
        exact hl.trans (hr2.symm.trans ((Category.assoc _ _ _).trans e.symm).symm)
      · have e := congrArg (· ≫ prod.snd) hr1
        simp only [Category.assoc, pmap_snd] at e
        have hl := (mid4 J s.snd he1 prod.snd).trans
          ((congrArg _ (prod.lift_snd _ _)).trans (Category.assoc _ _ _).symm)
        exact hl.trans ((congrArg (· ≫ D.truth) (D.isTerminal.hom_ext _ _)).trans
          ((Category.assoc r prod.snd D.truth).trans e)))
    (fun _ => Category.comp_id _)
    (fun _ _ _ hl₂ => by simpa using hl₂))

private lemma liftEta0_dom_isPullback {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier
  D)
    (X : InternalPresheaf C) :
    IsPullback (liftEta0 J C P X) (D.isTerminal.from X.carrier) (liftDom J C P X) D.truth := by
  have : Mono (P.eta.app C.obj) := mono_eta J P C.obj
  have : Mono (P.eta.app X.carrier) := mono_eta J P X.carrier
  have hval := liftEta0_val_isPullback J C P X
  have : Mono (liftEta0 J C P X) := (isPullback_mono_fst hval)
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫
      prod.snd) (pullback.lift_fst _ _ _)).trans (prod.lift_snd _ _)))
    (fun s =>
      let h1 : IsPullback (pullback.fst _ _ : pullback (s.fst ≫
          liftVal J C P X) (P.eta.app X.carrier) ⟶ s.pt)
          (pullback.snd _ _) (s.fst ≫ liftVal J C P X) (P.eta.app X.carrier) :=
        IsPullback.of_hasPullback _ _
      let h2 := h1.paste_vert (P.eta_cartesian X.proj)
      have heq : (s.fst ≫ liftVal J C P X) ≫ P.lift.map X.proj =
          (s.fst ≫ liftProj J C P X) ≫ P.eta.app C.obj := by
        dsimp [liftVal, liftProj]
        have hpc : pullback.fst (pmcRho J C P) (P.lift.map X.proj) ≫
            pmcRho J C P = pullback.snd _ _ ≫ P.lift.map X.proj := pullback.condition
        rw [Category.assoc, ← hpc]
        have hpf : s.fst ≫ pullback.fst _ _ =
            prod.lift (s.fst ≫ pullback.fst _ _ ≫ prod.fst) s.snd ≫ pmap J (𝟙 C.obj) D.truth :=
          prod.hom_ext
            (by simp only [Category.assoc, pmap_fst, Category.comp_id, prod.lift_fst])
            (by simp only [Category.assoc, pmap_snd, prod.lift_snd_assoc]
                exact (Category.assoc _ _ _).symm.trans s.condition)
        calc (s.fst ≫ pullback.fst _ _) ≫ pmcRho J C P
            = prod.lift (s.fst ≫ pullback.fst _ _ ≫ prod.fst) s.snd ≫
                (pmap J (𝟙 C.obj) D.truth ≫ pmcRho J C P) := by rw [hpf, Category.assoc]
          _ = (s.fst ≫ pullback.fst _ _ ≫ prod.fst) ≫ P.eta.app C.obj := by
                rw [(pmcRho_isPullback J C P).w, prod.lift_fst_assoc]
      let l_inv : s.pt ⟶ pullback (s.fst ≫ liftVal J C P X) (P.eta.app X.carrier) :=
        h2.lift (𝟙 s.pt) (s.fst ≫ liftProj J C P X) (by rw [Category.id_comp, heq])
      l_inv ≫ pullback.snd _ _)
    (fun s => by
      dsimp
      have he1 : liftEta0 J C P X ≫ pullback.fst (pmcRho J C P) (P.lift.map X.proj) =
          prod.lift X.proj (D.isTerminal.from X.carrier ≫ D.truth) := pullback.lift_fst _ _ _
      have he2 : liftEta0 J C P X ≫ pullback.snd (pmcRho J C P) (P.lift.map X.proj) =
          P.eta.app X.carrier := pullback.lift_snd _ _ _
      set h1 := IsPullback.of_hasPullback (s.fst ≫ liftVal J C P X) (P.eta.app X.carrier)
      set h2 := h1.paste_vert (P.eta_cartesian X.proj)
      have hfst : ∀ hw, h2.lift (𝟙 s.pt) (s.fst ≫ liftProj J C P X) hw ≫
          pullback.fst (s.fst ≫ liftVal J C P X) (P.eta.app X.carrier) = 𝟙 s.pt :=
        fun hw => h2.lift_fst _ _ hw
      have hsnd : ∀ hw, (h2.lift (𝟙 s.pt) (s.fst ≫ liftProj J C P X) hw ≫
          pullback.snd (s.fst ≫ liftVal J C P X) (P.eta.app X.carrier)) ≫ X.proj =
          s.fst ≫ liftProj J C P X :=
        fun hw => (Category.assoc _ _ _).trans (h2.lift_snd _ _ hw)
      refine pullback.hom_ext (prod.hom_ext ?_ ?_) ?_
      · exact (mid4 J _ he1 prod.fst).trans ((congrArg _ (prod.lift_fst _ _)).trans
          ((hsnd _).trans (Category.assoc _ _ _).symm))
      · exact (mid4 J _ he1 prod.snd).trans ((congrArg _ (prod.lift_snd _ _)).trans
          ((Category.assoc _ _ _).symm.trans
            ((congrArg (· ≫ D.truth) (D.isTerminal.hom_ext _ _)).trans
              (s.condition.symm.trans (Category.assoc _ _ _).symm))))
      · have hq1 : ∀ hw, (h2.lift (𝟙 s.pt) (s.fst ≫ liftProj J C P X) hw ≫
            pullback.snd (s.fst ≫ liftVal J C P X) (P.eta.app X.carrier)) ≫
            P.eta.app X.carrier =
            (h2.lift (𝟙 s.pt) (s.fst ≫ liftProj J C P X) hw ≫
              pullback.fst (s.fst ≫ liftVal J C P X) (P.eta.app X.carrier)) ≫
              (s.fst ≫ liftVal J C P X) := fun _ =>
          (Category.assoc _ _ _).trans ((congrArg _ h1.w.symm).trans (Category.assoc _ _ _).symm)
        exact ((Category.assoc _ _ _).trans (congrArg _ he2)).trans
          ((hq1 _).trans ((congrArg (· ≫ _) (hfst _)).trans (Category.id_comp _))))
    (fun _ => D.isTerminal.hom_ext _ _)
    (fun s l hl₁ _ => (cancel_mono (liftEta0 J C P X)).mp (hl₁.trans (by
      set h1 := IsPullback.of_hasPullback (s.fst ≫ liftVal J C P X) (P.eta.app X.carrier)
      set h2 := h1.paste_vert (P.eta_cartesian X.proj)
      have hw0 : 𝟙 s.pt ≫ (s.fst ≫ liftVal J C P X) ≫ P.lift.map X.proj =
          (s.fst ≫ liftProj J C P X) ≫ P.eta.app C.obj := by
        rw [Category.id_comp, ← hl₁]
        have he2 : liftEta0 J C P X ≫ liftVal J C P X = P.eta.app X.carrier :=
          pullback.lift_snd _ _ _
        have he1 : liftEta0 J C P X ≫ liftProj J C P X = X.proj :=
          liftEta0_proj J C P X
        calc ((l ≫ liftEta0 J C P X) ≫ liftVal J C P X) ≫ P.lift.map X.proj
            = l ≫ (P.eta.app X.carrier ≫ P.lift.map X.proj) := by
                rw [Category.assoc l, he2, Category.assoc]
          _ = ((l ≫ liftEta0 J C P X) ≫ liftProj J C P X) ≫ P.eta.app C.obj := by
                rw [← P.eta.naturality X.proj, Category.assoc l, he1, Category.assoc]; rfl
      set q := h2.lift (𝟙 s.pt) (s.fst ≫ liftProj J C P X) hw0 ≫
          pullback.snd (s.fst ≫ liftVal J C P X) (P.eta.app X.carrier)
      have hv : s.fst ≫ liftVal J C P X = q ≫ P.eta.app X.carrier :=
        ((Category.assoc _ _ _).trans ((congrArg _ h1.w.symm).trans
          (((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (h2.lift_fst _ _ hw0))).trans
            (Category.id_comp _)))).symm
      have hlift := hval.lift_fst s.fst q hv
      have hl2 : hval.lift s.fst q hv = q :=
        (Category.comp_id _).symm.trans (hval.lift_snd s.fst q hv)
      rw [hl2] at hlift
      exact hlift.symm))))

/-- Slice partial-map classification property of `liftCarrier J C P X` over `C.obj`. -/
private lemma slice_classify {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D)
    (X : InternalPresheaf C) {Y U : Sheaf J (Type u)} (q : Y ⟶ C.obj) (m : U ⟶ Y) (h : U ⟶
      X.carrier)
    (hm : IsClassifiedBy D.truth m) (hq : h ≫ X.proj = m ≫ q) :
    ∃! k : Y ⟶ liftCarrier J C P X,
      k ≫ liftProj J C P X = q ∧ IsPullback m h k (liftEta0 J C P X) := by
  rcases hm with ⟨chi, u, hchi⟩
  obtain ⟨kval, hkval, hkuniq⟩ := P.classify_partial m h ⟨chi, u, hchi⟩
  let gP : U ⟶ C.obj ⨯ D.term := prod.lift (m ≫ q) u
  have hgP1 : gP ≫ prod.fst = m ≫ q := prod.lift_fst _ _
  have hgP2 : gP ≫ prod.snd = u := prod.lift_snd _ _
  have hpair : IsPullback m gP (prod.lift q chi) (pmap J (𝟙 C.obj) D.truth) :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (prod.hom_ext
        (by simp only [Category.assoc, prod.lift_fst, pmap_fst, Category.comp_id, hgP1])
        (by simp only [Category.assoc, prod.lift_snd, pmap_snd, hchi.w]
            rw [← Category.assoc, hgP2]))
      (fun s => hchi.lift s.fst (s.snd ≫ prod.snd)
        (by have e := congrArg (· ≫ prod.snd) s.condition
            simpa only [Category.assoc, prod.lift_snd, pmap_snd] using e))
      (fun _ => hchi.lift_fst _ _ _)
      (fun s => prod.hom_ext
        (by have hs := congrArg (· ≫ prod.fst) s.condition
            simp only [Category.assoc, prod.lift_fst, pmap_fst, Category.comp_id] at hs
            rw [Category.assoc, hgP1, hchi.lift_fst_assoc, hs])
        (by rw [Category.assoc, hgP2, hchi.lift_snd]))
      (fun s l hl₁ hl₂ => hchi.hom_ext (hl₁.trans (hchi.lift_fst _ _ _).symm)
        (((Category.assoc l gP _).trans (congrArg (l ≫ ·) hgP2)).symm.trans
          ((congrArg (· ≫ prod.snd) hl₂).trans (hchi.lift_snd _ _ _).symm))))
  have hlhs := hpair.paste_vert (pmcRho_isPullback J C P)
  rw [prod.lift_fst] at hlhs
  have hrhs := hkval.paste_vert (P.eta_cartesian X.proj)
  rw [hq] at hrhs
  have hcond : prod.lift q chi ≫ pmcRho J C P = kval ≫ P.lift.map X.proj :=
    (P.classify_partial m (m ≫ q) ⟨chi, u, hchi⟩).unique hlhs hrhs
  let k : Y ⟶ liftCarrier J C P X := pullback.lift (prod.lift q chi) kval hcond
  have hpb : IsPullback m h k (liftEta0 J C P X) :=
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (have hk1 : k ≫ pullback.fst _ _ = prod.lift q chi := pullback.lift_fst _ _ _
       have hk2 : k ≫ pullback.snd _ _ = kval := pullback.lift_snd _ _ _
       have he1 : liftEta0 J C P X ≫ pullback.fst _ _ =
           prod.lift X.proj (D.isTerminal.from X.carrier ≫ D.truth) := pullback.lift_fst _ _ _
       have he2 : liftEta0 J C P X ≫ pullback.snd _ _ = P.eta.app X.carrier :=
           pullback.lift_snd _ _ _
       pullback.hom_ext
        (prod.hom_ext
          (by have hl := (mid4 J m hk1 prod.fst).trans (congrArg _ (prod.lift_fst _ _))
              have hr := (mid4 J h he1 prod.fst).trans (congrArg _ (prod.lift_fst _ _))
              exact hl.trans (hq.symm.trans hr.symm))
          (by have hl :=
                (mid4 J m hk1 prod.snd).trans ((congrArg _ (prod.lift_snd _ _)).trans hchi.w)
              have hr :=
                  (mid4 J h he1 prod.snd).trans ((congrArg _ (prod.lift_snd _ _)).trans
                    (Category.assoc _ _ _).symm)
              exact hl.trans ((congrArg (· ≫ D.truth) (D.isTerminal.hom_ext _ _)).trans hr.symm)))
        (((Category.assoc m k _).trans ((congrArg _ hk2).trans hkval.w)).trans
          ((Category.assoc h _ _).trans (congrArg _ he2)).symm))
      (fun s => hkval.lift s.fst s.snd (by
        have e := congrArg (· ≫ pullback.snd _ _) s.condition
        have hk2 : k ≫ pullback.snd _ _ = kval := pullback.lift_snd _ _ _
        have he2 : liftEta0 J C P X ≫ pullback.snd _ _ = P.eta.app X.carrier :=
            pullback.lift_snd _ _ _
        exact ((Category.assoc s.fst k _).trans (congrArg _ hk2)).symm.trans
          (e.trans ((Category.assoc s.snd _ _).trans (congrArg _ he2)))))
      (fun _ => hkval.lift_fst _ _ _)
      (fun _ => hkval.lift_snd _ _ _)
      (fun _ _ hl₁ hl₂ => hkval.hom_ext (hl₁.trans (hkval.lift_fst _ _ _).symm)
        (hl₂.trans (hkval.lift_snd _ _ _).symm)))
  have hk1 : k ≫ pullback.fst _ _ = prod.lift q chi := pullback.lift_fst _ _ _
  have hk2 : k ≫ pullback.snd _ _ = kval := pullback.lift_snd _ _ _
  refine ⟨k, ⟨(Category.assoc _ _ _).symm.trans ((congrArg (· ≫ prod.fst) hk1).trans
    (prod.lift_fst q chi)), hpb⟩, fun k' ⟨hk'q, hk'pb⟩ => ?_⟩
  have hkv' : k' ≫ liftVal J C P X = kval := by
    have := hk'pb.paste_vert (liftEta0_val_isPullback J C P X)
    rw [Category.comp_id] at this
    exact hkuniq _ this
  have hkd' : k' ≫ liftDom J C P X = chi :=
    D.char_unique (hk'pb.paste_vert (liftEta0_dom_isPullback J C P X)) hchi
  exact pullback.hom_ext
    (prod.hom_ext
      (((Category.assoc k' _ _).trans hk'q).trans ((prod.lift_fst q chi).symm.trans (congrArg (· ≫
        prod.fst) hk1.symm)))
      (((Category.assoc k' _ _).trans hkd').trans ((prod.lift_snd q chi).symm.trans (congrArg (· ≫
        prod.snd) hk1.symm))))
    (hkv'.trans hk2.symm)

/-- Internal presheaf structure on `liftCarrier J C P X`. -/
private lemma isPullback_liftEta0_of_val {D : Dominance (Sheaf J (Type u))}
    (P : PartialMapClassifier D) (X : InternalPresheaf C) {Z : Sheaf J (Type u)}
    (y : Z ⟶ liftCarrier J C P X) :
    IsPullback (pullback.fst (y ≫ liftVal J C P X) (P.eta.app X.carrier))
      (pullback.snd (y ≫ liftVal J C P X) (P.eta.app X.carrier)) y (liftEta0 J C P X) := by
  have hp0 := IsPullback.of_hasPullback (y ≫ liftVal J C P X) (P.eta.app X.carrier)
  have hpb : IsPullback (pullback.fst (y ≫ liftVal J C P X) (P.eta.app X.carrier))
      (pullback.snd (y ≫ liftVal J C P X) (P.eta.app X.carrier) ≫ 𝟙 X.carrier)
      (y ≫ liftVal J C P X) (P.eta.app X.carrier) :=
    (Category.comp_id (pullback.snd (y ≫ liftVal J C P X) (P.eta.app X.carrier))).symm ▸ hp0
  refine IsPullback.of_bot hpb ?_ (liftEta0_val_isPullback J C P X)
  have h1 := hp0.paste_vert (P.eta_cartesian X.proj)
  have hpc : pullback.fst (pmcRho J C P) (P.lift.map X.proj) ≫ pmcRho J C P =
      liftVal J C P X ≫ P.lift.map X.proj := pullback.condition
  have hcomm : (pullback.fst (y ≫ liftVal J C P X) (P.eta.app X.carrier) ≫
      y ≫ pullback.fst _ _) ≫ pmcRho J C P =
      (pullback.snd (y ≫ liftVal J C P X) (P.eta.app X.carrier) ≫ X.proj) ≫ P.eta.app C.obj := by
    have hL : (pullback.fst (y ≫ liftVal J C P X) (P.eta.app X.carrier) ≫
        y ≫ pullback.fst _ _) ≫ pmcRho J C P =
        pullback.fst (y ≫ liftVal J C P X) (P.eta.app X.carrier) ≫
          (y ≫ liftVal J C P X) ≫ P.lift.map X.proj :=
      (Category.assoc _ _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
        (congrArg _ hpc)))
    exact hL.trans h1.w
  let r := (pmcRho_isPullback J C P).lift _ _ hcomm
  have hr1 : r ≫ pmap J (𝟙 C.obj) D.truth = _ := (pmcRho_isPullback J C P).lift_fst _ _ hcomm
  have hr2 := (pmcRho_isPullback J C P).lift_snd _ _ hcomm
  have heta1 : liftEta0 J C P X ≫ pullback.fst (pmcRho J C P) (P.lift.map X.proj) =
      prod.lift X.proj (D.isTerminal.from X.carrier ≫ D.truth) := pullback.lift_fst _ _ _
  have heta2 : liftEta0 J C P X ≫ pullback.snd (pmcRho J C P) (P.lift.map X.proj) =
      P.eta.app X.carrier := pullback.lift_snd _ _ _
  refine pullback.hom_ext (prod.hom_ext ?_ ?_)
    (((Category.assoc _ y _).trans hp0.w).trans
      ((Category.assoc _ _ _).trans (congrArg _ heta2)).symm)
  · have e1 := congrArg (· ≫ prod.fst) hr1
    simp only [Category.assoc, pmap_fst, Category.comp_id] at e1
    have hr := (mid4 J (pullback.snd (y ≫ liftVal J C P X) (P.eta.app X.carrier)) heta1
      prod.fst).trans (congrArg _ (prod.lift_fst _ _))
    exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans e1.symm)).trans
      (hr2.trans hr.symm)
  · have e2 := congrArg (· ≫ prod.snd) hr1
    simp only [Category.assoc, pmap_snd] at e2
    have hr := (mid4 J (pullback.snd (y ≫ liftVal J C P X) (P.eta.app X.carrier)) heta1
      prod.snd).trans ((congrArg _ (prod.lift_snd _ _)).trans (Category.assoc _ _ _).symm)
    exact ((Category.assoc _ _ _).trans ((Category.assoc _ _ _).trans e2.symm)).trans
      ((Category.assoc r _ _).symm.trans
        ((congrArg (· ≫ D.truth) (D.isTerminal.hom_ext _ _)).trans hr.symm))

private noncomputable def liftPresheafObj {D : Dominance (Sheaf J (Type u))} (P :
  PartialMapClassifier D)
    (X : InternalPresheaf C) : InternalPresheaf C :=
  let A₀ : Sheaf J (Type u) := pullback C.tgt (liftProj J C P X)
  let aMor : A₀ ⟶ C.mor := pullback.fst _ _
  let aVal : A₀ ⟶ liftCarrier J C P X := pullback.snd _ _
  let D₀ : Sheaf J (Type u) := pullback (aVal ≫ liftVal J C P X) (P.eta.app X.carrier)
  let mD : D₀ ⟶ A₀ := pullback.fst _ _
  let xD : D₀ ⟶ X.carrier := pullback.snd _ _
  have hmD_pb : IsPullback mD xD aVal (liftEta0 J C P X) :=
    isPullback_liftEta0_of_val J C P X aVal
  have hmD_cls : IsClassifiedBy D.truth mD :=
    ⟨_, _, hmD_pb.paste_vert (liftEta0_dom_isPullback J C P X)⟩
  have hqx_w : (mD ≫ aMor) ≫ C.tgt = xD ≫ X.proj := by
    rw [Category.assoc, (pullback.condition : aMor ≫ C.tgt = aVal ≫ liftProj J C P X),
      ← Category.assoc, hmD_pb.w, Category.assoc]
    exact congrArg (xD ≫ ·) ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫
      prod.fst) (pullback.lift_fst _ _ _)).trans (prod.lift_fst _ _)))
  let qD : D₀ ⟶ X.actObj := X.isPullback.lift (mD ≫ aMor) xD hqx_w
  have hact_proj : (qD ≫ X.act) ≫ X.proj = mD ≫ (aMor ≫ C.src) := by
    rw [Category.assoc, X.act_proj, ← Category.assoc, X.isPullback.lift_fst, Category.assoc]
  let actL : A₀ ⟶ liftCarrier J C P X :=
    (slice_classify J C P X (aMor ≫ C.src) mD (qD ≫ X.act) hmD_cls hact_proj).choose
  have hactL :=
    (slice_classify J C P X (aMor ≫ C.src) mD (qD ≫ X.act) hmD_cls hact_proj).choose_spec.1
  { carrier := liftCarrier J C P X
    proj := liftProj J C P X
    actObj := A₀
    actMor := aMor
    actVal := aVal
    isPullback := IsPullback.of_hasPullback C.tgt (liftProj J C P X)
    act := actL
    act_proj := hactL.1
    id_act := fun {W} x a h1 h2 => by
      let U := pullback (x ≫ liftVal J C P X) (P.eta.app X.carrier)
      have hUx : IsPullback (pullback.fst _ _ : U ⟶ W) (pullback.snd _ _) x (liftEta0 J C P X) :=
        isPullback_liftEta0_of_val J C P X x
      have hU_cls : IsClassifiedBy D.truth (pullback.fst _ _ : U ⟶ W) :=
        ⟨_, _, hUx.paste_vert (liftEta0_dom_isPullback J C P X)⟩
      let d : U ⟶ D₀ := hmD_pb.lift (pullback.fst _ _ ≫ a) (pullback.snd _ _)
        (by rw [Category.assoc, h2, hUx.w])
      have hpa : IsPullback (pullback.fst _ _ : U ⟶ W) d a mD :=
        IsPullback.of_bot (by
          have hUx' : IsPullback (pullback.fst _ _ : U ⟶ W) (d ≫ xD) (a ≫
              aVal) (liftEta0 J C P X) := by
            rw [hmD_pb.lift_snd, h2]; exact hUx
          exact hUx') (hmD_pb.lift_fst _ _ _).symm hmD_pb
      have hp_act := hpa.paste_vert hactL.2
      have hid_d : d ≫ qD ≫ X.act = pullback.snd _ _ :=
        X.id_act (pullback.snd _ _) (d ≫ qD)
          (by
            calc (d ≫ qD) ≫ X.actMor = (pullback.fst _ _ ≫ x) ≫ liftProj J C P X ≫ C.idMor := by
                    rw [Category.assoc, X.isPullback.lift_fst, ← Category.assoc, hmD_pb.lift_fst,
                      Category.assoc, h1, ← Category.assoc]
              _ = (pullback.snd _ _ ≫ (liftEta0 J C P X ≫ liftProj J C P X)) ≫ C.idMor := by
                    rw [hUx.w]; simp only [Category.assoc]
              _ = _ := by rw [liftEta0_proj, Category.assoc])
          (by rw [Category.assoc, X.isPullback.lift_snd, hmD_pb.lift_snd])
      rw [hid_d] at hp_act
      have hax_proj : (a ≫ actL) ≫ liftProj J C P X = x ≫ liftProj J C P X := by
        calc (a ≫ actL) ≫ liftProj J C P X = (a ≫ aMor) ≫ C.src := by
                rw [Category.assoc, hactL.1, ← Category.assoc]
          _ = x ≫ liftProj J C P X := by
            rw [h1, Category.assoc, Category.assoc, C.id_src, Category.comp_id]
      have hsub : (pullback.snd _ _ : U ⟶ X.carrier) ≫ X.proj =
          (pullback.fst _ _ : U ⟶ W) ≫ x ≫ liftProj J C P X := by
        rw [← Category.assoc, hUx.w]; rw [Category.assoc, liftEta0_proj]
      exact (slice_classify J C P X (x ≫ liftProj J C P X) (pullback.fst _ _) (pullback.snd _ _)
        hU_cls hsub).unique ⟨hax_proj, hp_act⟩ ⟨rfl, hUx⟩
    comp_act := fun {W} g f x gf fx g_fx gf_x h1 h2 h3 h4 h5 h6 h7 h8 => by
      have pull_eta : ∀ (y : W ⟶ liftCarrier J C P X),
          IsPullback (pullback.fst _ _ : pullback (y ≫ liftVal J C P X) (P.eta.app X.carrier) ⟶ W)
            (pullback.snd _ _) y (liftEta0 J C P X) := fun y =>
        isPullback_liftEta0_of_val J C P X y
      have hUx := pull_eta x
      let mU := (pullback.fst _ _ : pullback (x ≫ liftVal J C P X) (P.eta.app X.carrier) ⟶ W)
      let xU :=
          (pullback.snd _ _ : pullback (x ≫ liftVal J C P X) (P.eta.app X.carrier) ⟶ X.carrier)
      have hU_cls : IsClassifiedBy D.truth mU :=
        ⟨_, _, hUx.paste_vert (liftEta0_dom_isPullback J C P X)⟩
      -- Step for any `b : W ⟶ A₀` given pullback `(mU, zU)` of `liftEta0` along `b ≫ aVal`
      have act_step : ∀ (b : W ⟶ A₀) (zU : _ ⟶ X.carrier)
          (hbz : IsPullback mU zU (b ≫ aVal) (liftEta0 J C P X)),
          ∃ qb : _ ⟶ X.actObj,
            qb ≫ X.actMor = mU ≫ b ≫ aMor ∧ qb ≫ X.actVal = zU ∧
            IsPullback mU (qb ≫ X.act) (b ≫ actL) (liftEta0 J C P X) := by
        intro b zU hbz
        let db := hmD_pb.lift (mU ≫ b) zU (by simpa [Category.assoc] using hbz.w)
        have hpb_b : IsPullback mU db b mD :=
          IsPullback.of_bot (by simpa [db, hmD_pb.lift_snd] using hbz)
            (hmD_pb.lift_fst _ _ _).symm hmD_pb
        exact ⟨db ≫ qD,
          by rw [Category.assoc, X.isPullback.lift_fst, ← Category.assoc, hmD_pb.lift_fst,
            Category.assoc],
          by rw [Category.assoc, X.isPullback.lift_snd, hmD_pb.lift_snd],
          by simpa only [Category.assoc] using hpb_b.paste_vert hactL.2⟩
      obtain ⟨qfx, hqfx1, hqfx2, hp_fx⟩ := act_step fx xU (by rwa [h4])
      obtain ⟨qgfx, hqgfx1, hqgfx2, hp_gfx⟩ := act_step g_fx (qfx ≫ X.act) (by rwa [h6])
      obtain ⟨qgf_x, hqgf_x1, hqgf_x2, hp_gf_x⟩ := act_step gf_x xU (by rwa [h8])
      have heq_act : qgf_x ≫ X.act = qgfx ≫ X.act :=
        X.comp_act (mU ≫ g) (mU ≫ f) xU (mU ≫ gf) qfx qgfx qgf_x
          (by rw [Category.assoc, h1]) (by rw [Category.assoc, h2])
          (by rwa [h3] at hqfx1) hqfx2
          (by rwa [h5] at hqgfx1) hqgfx2
          (by rw [hqgf_x1, h7, Category.assoc]) hqgf_x2
      rw [heq_act] at hp_gf_x
      have hp1 : (gf_x ≫ actL) ≫ liftProj J C P X = g ≫ C.src := by
        rw [Category.assoc, hactL.1, ← Category.assoc, h7, Category.assoc, C.comp_src,
          ← Category.assoc, h1]
      have hp2 : (g_fx ≫ actL) ≫ liftProj J C P X = g ≫ C.src := by
        rw [Category.assoc, hactL.1, ← Category.assoc, h5]
      have hsub : (qgfx ≫ X.act) ≫ X.proj = mU ≫ g ≫ C.src := by
        rw [Category.assoc, X.act_proj, ← Category.assoc, hqgfx1, h5, Category.assoc]
      exact (slice_classify J C P X (g ≫ C.src) mU (qgfx ≫ X.act) hU_cls hsub).unique
        ⟨hp1, hp_gf_x⟩ ⟨hp2, hp_gfx⟩ }

/-- Canonical slice partial-map classification in `InternalPresheaf C` implies `hom_act`. -/
private noncomputable def sliceClassifyPresheaf {D : Dominance (Sheaf J (Type u))} (P :
  PartialMapClassifier D)
    {X Y U : InternalPresheaf C} (m : U ⟶ Y) (h : U ⟶ X)
    (hm : IsClassifiedBy (liftDominance J C D).truth m) :
    {k : Y ⟶ liftPresheafObj J C P X //
      IsPullback m.hom h.hom k.hom (liftEta0 J C P X)} := by
  have hcm : IsClassifiedBy D.truth m.hom := by
    rcases hm with ⟨chi, u, hp⟩
    exact ⟨_, _, carrier_isPullback_of_piStar J C hp⟩
  have hq : h.hom ≫ X.proj = m.hom ≫ Y.proj := h.hom_proj.trans m.hom_proj.symm
  let sc := slice_classify J C P X Y.proj m.hom h.hom hcm hq
  refine ⟨{ hom := sc.choose
            hom_proj := sc.choose_spec.1.1
            hom_act := fun qx hqm hqv => ?_ }, sc.choose_spec.1.2⟩
  let LX := liftPresheafObj J C P X
  rcases hm with ⟨chi, u, hp⟩
  obtain ⟨uY, huY_m, huY_val, huY_act⟩ := act_pullback_both J C hp
  have huY_cls : IsClassifiedBy D.truth uY :=
    ⟨_, _, huY_val.paste_vert (carrier_isPullback_of_piStar J C hp)⟩
  -- Pullback for `Y.act ≫ sc.choose`
  have hpb_lhs : IsPullback uY (U.act ≫ h.hom) (Y.act ≫ sc.choose) (liftEta0 J C P X) :=
    huY_act.paste_vert sc.choose_spec.1.2
  -- Pullback for `qx ≫ LX.act`
  let uX : U.actObj ⟶ X.actObj := X.isPullback.lift U.actMor (U.actVal ≫ h.hom)
    (by rw [Category.assoc, h.hom_proj, U.isPullback.w])
  have hpb_LX : IsPullback
      (pullback.fst (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier))
      (pullback.snd (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier))
      LX.actVal (liftEta0 J C P X) :=
    isPullback_liftEta0_of_val J C P X LX.actVal
  have hqL_w : (pullback.fst (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier) ≫
      LX.actMor) ≫ C.tgt =
      pullback.snd (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier) ≫ X.proj :=
    ((Category.assoc _ _ _).trans ((congrArg _ LX.isPullback.w).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) hpb_LX.w)))).trans
      ((Category.assoc _ _ _).trans (congrArg _ (liftEta0_proj J C P X)))
  have hmL_cls : IsClassifiedBy D.truth
      (pullback.fst (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier)) := by
    rcases P.eta_classified X.carrier with ⟨_, _, hpE⟩
    exact ⟨_, _, (IsPullback.of_hasPullback _ _).paste_vert hpE⟩
  have hactL := slice_classify J C P X (LX.actMor ≫ C.src)
    (pullback.fst (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier))
    (X.isPullback.lift _ _ hqL_w ≫ X.act) hmL_cls
    (by rw [Category.assoc, X.act_proj, ← Category.assoc, X.isPullback.lift_fst,
          Category.assoc])
  have hpb_val : IsPullback uY (U.actVal ≫ h.hom) (qx ≫ LX.actVal) (liftEta0 J C P X) := by
    rw [hqv]; exact huY_val.paste_vert sc.choose_spec.1.2
  have hpb_val2 := hpb_val.paste_vert (liftEta0_val_isPullback J C P X)
  rw [Category.comp_id] at hpb_val2
  have hq_assoc : qx ≫ (LX.actVal ≫ liftVal J C P X) =
      (qx ≫ LX.actVal) ≫ liftVal J C P X := (Category.assoc qx _ _).symm
  have hd_w : (uY ≫ qx) ≫ (LX.actVal ≫ liftVal J C P X) =
      (U.actVal ≫ h.hom) ≫ P.eta.app X.carrier :=
    ((Category.assoc uY qx _).trans (congrArg (uY ≫ ·) hq_assoc)).trans
      (hpb_val2.w.trans (Category.assoc U.actVal h.hom _).symm)
  let d : U.actObj ⟶ pullback (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier) :=
    pullback.lift (uY ≫ qx) (U.actVal ≫ h.hom) hd_w
  have hd1 : d ≫ pullback.fst _ _ = uY ≫ qx := pullback.lift_fst _ _ hd_w
  have hd2 : d ≫ pullback.snd _ _ = U.actVal ≫ h.hom := pullback.lift_snd _ _ hd_w
  have hpb_d : IsPullback uY d qx
      (pullback.fst (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier)) :=
    IsPullback.of_bot
      (by rw [hd2, hq_assoc]; exact hpb_val2)
      hd1.symm
      (IsPullback.of_hasPullback (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier))
  let qL := X.isPullback.lift
    (pullback.fst (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier) ≫ LX.actMor)
    (pullback.snd (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier)) hqL_w
  have hpb_rhs0 : IsPullback uY (d ≫ qL ≫ X.act) (qx ≫ LX.act) (liftEta0 J C P X) :=
    hpb_d.paste_vert hactL.choose_spec.1.2
  have huX_m : uX ≫ X.actMor = U.actMor :=
    X.isPullback.lift_fst U.actMor (U.actVal ≫ h.hom) _
  have hd_uX : d ≫ qL = uX :=
    X.isPullback.hom_ext
      (((Category.assoc d qL _).trans ((congrArg _ (X.isPullback.lift_fst _ _ hqL_w)).trans
        (((Category.assoc d _ _).symm.trans (congrArg (· ≫ _) hd1)).trans
          ((Category.assoc uY qx _).trans ((congrArg _ hqm).trans huY_m))))).trans huX_m.symm)
      (((Category.assoc d qL _).trans ((congrArg _ (X.isPullback.lift_snd _ _ hqL_w)).trans
        hd2)).trans (X.isPullback.lift_snd U.actMor (U.actVal ≫ h.hom) _).symm)
  have htop_eq : d ≫ qL ≫ X.act = U.act ≫ h.hom :=
    (Category.assoc d qL X.act).symm.trans ((congrArg (· ≫ X.act) hd_uX).trans
      (h.hom_act uX huX_m (X.isPullback.lift_snd U.actMor (U.actVal ≫ h.hom) _)).symm)
  have hpb_rhs : IsPullback uY (U.act ≫ h.hom) (qx ≫ LX.act) (liftEta0 J C P X) := by
    rwa [← htop_eq]
  have hsub : (U.act ≫ h.hom) ≫ X.proj = uY ≫ (Y.actMor ≫ C.src) :=
    ((Category.assoc _ _ _).trans ((congrArg _ h.hom_proj).trans U.act_proj)).trans
      ((congrArg (· ≫ C.src) huY_m.symm).trans (Category.assoc _ _ _))
  exact (slice_classify J C P X (Y.actMor ≫ C.src) uY (U.act ≫ h.hom) huY_cls hsub).unique
    ⟨(Category.assoc Y.act sc.choose _).trans
      ((congrArg _ sc.choose_spec.1.1).trans Y.act_proj), hpb_lhs⟩
    ⟨(Category.assoc qx LX.act _).trans
      ((congrArg _ LX.act_proj).trans ((Category.assoc qx _ _).symm.trans
        (congrArg (· ≫ C.src) hqm))), hpb_rhs⟩

private noncomputable def liftEtaHom {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier
  D)
    (X : InternalPresheaf C) : X ⟶ liftPresheafObj J C P X where
  hom := liftEta0 J C P X
  hom_proj :=
    ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫
      prod.fst) (pullback.lift_fst _ _ _)).trans (prod.lift_fst _ _)))
  hom_act := fun qx hqm hqv => by
    let LX := liftPresheafObj J C P X
    have hact := LX.act
    have : Mono D.truth := D.mono_truth
    have : Mono (liftEta0 J C P X) := isPullback_mono_fst (liftEta0_dom_isPullback J C P X)
    have hid_cls : IsClassifiedBy (liftDominance J C D).truth (𝟙 X) :=
      ⟨(liftDominance J C D).isTerminal.from X ≫ (liftDominance J C D).truth,
        (liftDominance J C D).isTerminal.from X,
        IsPullback.of_isLimit (PullbackCone.IsLimit.mk (Category.id_comp _)
          (fun s => s.fst) (fun _ => Category.comp_id _)
          (fun _ => (liftDominance J C D).isTerminal.hom_ext _ _)
          (fun _ _ hl _ => by simpa using hl))⟩
    let sc := sliceClassifyPresheaf J C P (𝟙 X) (𝟙 X) hid_cls
    have heq : sc.1.hom = liftEta0 J C P X :=
      (slice_classify J C P X X.proj (𝟙 X.carrier) (𝟙 X.carrier)
        ⟨D.isTerminal.from X.carrier ≫ D.truth, D.isTerminal.from X.carrier,
          IsPullback.of_isLimit (PullbackCone.IsLimit.mk (Category.id_comp _)
            (fun s => s.fst) (fun _ => Category.comp_id _)
            (fun _ => D.isTerminal.hom_ext _ _) (fun _ _ hl _ => by simpa using hl))⟩
        rfl).unique ⟨sc.1.hom_proj, sc.2⟩
        ⟨((Category.assoc _ _ _).symm.trans ((congrArg (· ≫
          prod.fst) (pullback.lift_fst _ _ _)).trans
            (prod.lift_fst _ _))),
              IsPullback.of_isLimit (PullbackCone.IsLimit.mk rfl (fun s => s.fst)
          (fun _ => Category.comp_id _)
          (fun s => (Category.comp_id _).trans ((cancel_mono (liftEta0 J C P X)).mp s.condition))
          (fun _ _ hl _ => hl.trans (Category.comp_id _).symm))⟩
    have := sc.1.hom_act qx hqm (by rwa [heq])
    rwa [heq] at this

private lemma liftEtaHom_classified {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D)
    (X : InternalPresheaf C) :
    IsClassifiedBy (liftDominance J C D).truth (liftEtaHom J C P X) := by
  let LX := liftPresheafObj J C P X
  have hinv : LX.actVal ≫ liftDom J C P X = LX.act ≫ liftDom J C P X := by
    let D₀ := pullback (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier)
    let mD : D₀ ⟶ LX.actObj := pullback.fst _ _
    have hval : IsPullback mD (pullback.snd _ _) LX.actVal (liftEta0 J C P X) :=
      isPullback_liftEta0_of_val J C P X LX.actVal
    have hqx_w : (mD ≫ LX.actMor) ≫ C.tgt = pullback.snd _ _ ≫ X.proj := by
      rw [Category.assoc, LX.isPullback.w,
        ← Category.assoc, hval.w]; exact congrArg (_ ≫ ·) (liftEta0_proj J C P X)
    have hact_pb : IsPullback mD (X.isPullback.lift (mD ≫ LX.actMor) (pullback.snd _ _) hqx_w ≫
        X.act)
        LX.act (liftEta0 J C P X) :=
      (slice_classify J C P X (LX.actMor ≫ C.src) mD
        (X.isPullback.lift (mD ≫ LX.actMor) (pullback.snd _ _) hqx_w ≫ X.act)
        ⟨_, _, hval.paste_vert (liftEta0_dom_isPullback J C P X)⟩
        (by rw [Category.assoc, X.act_proj, ← Category.assoc, X.isPullback.lift_fst,
          Category.assoc])).choose_spec.1.2
    exact D.char_unique
      (hval.paste_vert (liftEta0_dom_isPullback J C P X))
      (hact_pb.paste_vert (liftEta0_dom_isPullback J C P X))
  have hdom := liftEta0_dom_isPullback J C P X
  have : Mono (P.eta.app X.carrier) := mono_eta J P X.carrier
  have : Mono (liftEta0 J C P X) := (isPullback_mono_fst (liftEta0_val_isPullback J C P X))
  refine ⟨(homToPiStarEquiv J C LX D.sig).symm ⟨liftDom J C P X, hinv⟩,
    (liftDominance J C D).isTerminal.from X,
    IsPullback.of_isLimit (PullbackCone.IsLimit.mk
      (InternalPresheafHom_ext (prod.hom_ext
        (((Category.assoc _ _ _).trans ((congrArg _ (prod.lift_fst _ _)).trans
          (liftEtaHom J C P X).hom_proj)).trans
          ((Category.assoc _ _ _).trans ((congrArg _ (pmap_fst J (𝟙 C.obj) D.truth)).trans
            ((congrArg _ (Category.comp_id _)).trans (prod.lift_fst _ _)))).symm)
        (((Category.assoc _ _ _).trans ((congrArg _ (prod.lift_snd _ _)).trans hdom.w)).trans
          (((Category.assoc _ _ _).trans ((congrArg _ (pmap_snd J (𝟙 C.obj) D.truth)).trans
            (prod.lift_snd_assoc _ _ _))).trans
            (congrArg (· ≫ D.truth) (D.isTerminal.hom_ext _ _))).symm)))
      (fun s =>
        have hsc : s.fst.hom ≫ liftDom J C P X = (s.snd.hom ≫ prod.snd) ≫ D.truth :=
          ((Category.assoc s.fst.hom _ _).trans
            (congrArg (s.fst.hom ≫ ·) (prod.lift_snd LX.proj (liftDom J C P X)))).symm.trans
            ((congrArg (fun q => q.hom ≫ prod.snd) s.condition).trans
              (((Category.assoc s.snd.hom _ _).trans
                (congrArg (s.snd.hom ≫ ·) (pmap_snd J (𝟙 C.obj) D.truth))).trans
                (Category.assoc s.snd.hom prod.snd D.truth).symm))
        have : Mono D.truth := D.mono_truth
        have : Mono (liftEtaHom J C P X).hom := isPullback_mono_fst hdom
        liftHomOfMono J C s.fst (liftEtaHom J C P X)
          (hdom.lift s.fst.hom (s.snd.hom ≫ prod.snd) hsc) (hdom.lift_fst _ _ hsc))
      (fun s => by
        have : Mono D.truth := D.mono_truth
        have : Mono (liftEtaHom J C P X).hom := isPullback_mono_fst hdom
        exact liftHomOfMono_comp J C s.fst (liftEtaHom J C P X) _ _)
      (fun _ => (liftDominance J C D).isTerminal.hom_ext _ _)
      (fun _ _ hl₁ _ => InternalPresheafHom_ext ((cancel_mono (liftEta0 J C P X)).mp
        ((congrArg InternalPresheaf.Hom.hom hl₁).trans (hdom.lift_fst _ _ _).symm))))⟩

/-- Lifted partial map classifier on `InternalPresheaf C`. -/
noncomputable def liftPMC {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D) :
    PartialMapClassifier (liftDominance J C D) := by
  have classify : ∀ {X Y U : InternalPresheaf C} (m : U ⟶ Y) (h : U ⟶ X),
      IsClassifiedBy (liftDominance J C D).truth m →
      ∃! k : Y ⟶ liftPresheafObj J C P X, IsPullback m h k (liftEtaHom J C P X) := by
    intro X Y U m h hm
    let sc := sliceClassifyPresheaf J C P m h hm
    have hpb : IsPullback m h sc.1 (liftEtaHom J C P X) :=
      IsPullback.of_isLimit (PullbackCone.IsLimit.mk
        (InternalPresheafHom_ext sc.2.w)
        (fun s =>
          have : Mono D.truth := D.mono_truth
          have : Mono m.hom := by
            rcases hm with ⟨_, _, hp⟩
            exact (isPullback_mono_fst (carrier_isPullback_of_piStar J C hp))
          liftHomOfMono J C s.fst m
            (sc.2.lift s.fst.hom s.snd.hom (congrArg InternalPresheaf.Hom.hom s.condition))
            (sc.2.lift_fst _ _ _))
        (fun _ => InternalPresheafHom_ext (sc.2.lift_fst _ _ _))
        (fun _ => InternalPresheafHom_ext (sc.2.lift_snd _ _ _))
        (fun _ _ hl₁ hl₂ => InternalPresheafHom_ext (sc.2.hom_ext
          ((congrArg InternalPresheaf.Hom.hom hl₁).trans (sc.2.lift_fst _ _ _).symm)
          ((congrArg InternalPresheaf.Hom.hom hl₂).trans (sc.2.lift_snd _ _ _).symm))))
    refine ⟨sc.1, hpb, fun k' hk' => InternalPresheafHom_ext ?_⟩
    rcases hm with ⟨_, _, hp⟩
    have hcm := carrier_isPullback_of_piStar J C hp
    have hq : h.hom ≫ X.proj = m.hom ≫ Y.proj := h.hom_proj.trans m.hom_proj.symm
    refine (slice_classify J C P X Y.proj m.hom h.hom ⟨_, _, hcm⟩ hq).unique
      ⟨k'.hom_proj, ?_⟩ ⟨sc.1.hom_proj, sc.2⟩
    -- Show `IsPullback m.hom h.hom k'.hom (liftEta0 J C P X)` via `liftEta0_val_isPullback` +
    -- `liftEta0_dom_isPullback`
    let sc' := sc.1
    have hval_k' : IsPullback m.hom h.hom k'.hom (liftEta0 J C P X) := by
      -- Compare `pullback k'.hom (liftEta0 J C P X)` (which lifts to `InternalPresheaf C`) with
      -- `U`
      have hk'dom : (liftPresheafObj J C P X).actVal ≫ liftDom J C P X =
          (liftPresheafObj J C P X).act ≫ liftDom J C P X := by
        rcases liftEtaHom_classified J C P X with ⟨cL, uL, hpL⟩
        have hcL : cL.hom ≫ prod.snd = liftDom J C P X :=
          D.char_unique (carrier_isPullback_of_piStar J C hpL) (liftEta0_dom_isPullback J C P X)
        rw [← hcL]; exact (homToPiStarEquiv J C _ D.sig cL).2
      let chiK : Y.carrier ⟶ D.sig := k'.hom ≫ liftDom J C P X
      have hchiK : Y.actVal ≫ chiK = Y.act ≫ chiK := by
        let yL : Y.actObj ⟶ (liftPresheafObj J C P X).actObj :=
          (liftPresheafObj J C P X).isPullback.lift Y.actMor (Y.actVal ≫ k'.hom)
            (by rw [Category.assoc, k'.hom_proj, Y.isPullback.w])
        have hact := k'.hom_act yL ((liftPresheafObj J C P X).isPullback.lift_fst _ _ _)
          ((liftPresheafObj J C P X).isPullback.lift_snd _ _ _)
        dsimp [chiK]
        let qK := (liftPresheafObj J C P X).isPullback.lift Y.actMor (Y.actVal ≫ k'.hom)
          (by rw [Category.assoc, k'.hom_proj, Y.isPullback.w])
        calc Y.actVal ≫ k'.hom ≫ liftDom J C P X
            = (qK ≫ (liftPresheafObj J C P X).actVal) ≫ liftDom J C P X :=
                (Category.assoc _ _ _).symm.trans
                  (congrArg (· ≫ _) ((liftPresheafObj J C P X).isPullback.lift_snd _ _ _).symm)
          _ = (qK ≫ (liftPresheafObj J C P X).act) ≫ liftDom J C P X :=
                (Category.assoc _ _ _).trans ((congrArg _ hk'dom).trans
                  (Category.assoc _ _ _).symm)
          _ = Y.act ≫ k'.hom ≫ liftDom J C P X :=
                (congrArg (· ≫ _) hact.symm).trans (Category.assoc _ _ _)
      let W' := pullbackAlongPiStar J C chiK hchiK D.truth
      let mW : W' ⟶ Y := pullbackAlongPiStarFst J C chiK hchiK D.truth
      have hW_pb := pullbackAlongPiStar_isPullback J C chiK hchiK D.truth
      have hdom := liftEta0_dom_isPullback J C P X
      have : Mono (P.eta.app X.carrier) := mono_eta J P X.carrier
      have : Mono (liftEta0 J C P X) := (isPullback_mono_fst (liftEta0_val_isPullback J C P X))
      have : Mono D.truth := D.mono_truth
      have : Mono ((piStar J C).map D.truth) := piStar_map_mono J C D.truth
      have : Mono (liftEtaHom J C P X).hom := isPullback_mono_fst hdom
      let hW : W' ⟶ X := liftHomOfMono J C (mW ≫ k') (liftEtaHom J C P X)
        (hdom.lift (mW.hom ≫ k'.hom) (pullback.snd _ _)
          ((Category.assoc _ _ _).trans pullback.condition))
        (hdom.lift_fst _ _ _)
      have hW_eta : IsPullback mW hW k' (liftEtaHom J C P X) :=
        IsPullback.of_isLimit (PullbackCone.IsLimit.mk
          (InternalPresheafHom_ext (hdom.lift_fst _ _ _).symm)
          (fun s => hW_pb.lift s.fst
            ((liftDominance J C D).isTerminal.from s.pt)
            (InternalPresheafHom_ext (prod.hom_ext
              (by change (s.fst.hom ≫ prod.lift Y.proj chiK) ≫ prod.fst =
                    (prod.lift s.pt.proj _ ≫ pmap J (𝟙 C.obj) D.truth) ≫ prod.fst
                  rw [Category.assoc, prod.lift_fst, s.fst.hom_proj,
                    Category.assoc, pmap_fst, Category.comp_id, prod.lift_fst])
              (by
                have hs : s.fst.hom ≫ (k'.hom ≫ liftDom J C P X) =
                    s.snd.hom ≫ (liftEta0 J C P X ≫ liftDom J C P X) := by
                  have e := congrArg (fun r => r.hom ≫ liftDom J C P X) s.condition
                  exact (Category.assoc s.fst.hom k'.hom _).symm.trans
                    (e.trans (Category.assoc s.snd.hom _ _))
                have hL : (s.fst ≫ (homToPiStarEquiv J C Y D.sig).symm ⟨chiK, hchiK⟩).hom ≫
                    prod.snd = s.fst.hom ≫ (k'.hom ≫ liftDom J C P X) :=
                  (Category.assoc s.fst.hom _ _).trans (congrArg _ (prod.lift_snd _ _))
                have hR : (((liftDominance J C D).isTerminal.from s.pt) ≫
                    (piStar J C).map D.truth).hom ≫ prod.snd =
                    (D.isTerminal.from s.pt.carrier) ≫ D.truth :=
                  (Category.assoc _ _ _).trans ((congrArg _ (pmap_snd J (𝟙 C.obj) D.truth)).trans
                    (prod.lift_snd_assoc _ _ _))
                exact hL.trans ((hs.trans ((congrArg _ hdom.w).trans
                  ((Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ D.truth) (D.isTerminal.hom_ext _ _))))).trans hR.symm)))))
          (fun _ => hW_pb.lift_fst _ _ _)
          (fun s => InternalPresheafHom_ext ((cancel_mono (liftEta0 J C P X)).mp
            (congrArg InternalPresheaf.Hom.hom
              (((Category.assoc _ hW (liftEtaHom J C P X)).trans
                ((congrArg _ (liftHomOfMono_comp J C (mW ≫ k') (liftEtaHom J C P X) _ _)).trans
                  ((Category.assoc _ mW k').symm.trans
                    (congrArg (· ≫ k') (hW_pb.lift_fst _ _ _))))).trans s.condition))))
          (fun _ _ hl₁ _ =>
            have : Mono mW := (isPullback_mono_fst hW_pb)
            (cancel_mono mW).mp (hl₁.trans (hW_pb.lift_fst _ _ _).symm)))
      have hW_car : IsPullback mW.hom hW.hom k'.hom (liftEta0 J C P X) :=
        IsPullback.of_bot
          (by have hp0 : IsPullback mW.hom (pullback.snd chiK D.truth)
                  (k'.hom ≫ liftDom J C P X) D.truth := IsPullback.of_hasPullback chiK D.truth
              have heq : hW.hom ≫ D.isTerminal.from X.carrier = pullback.snd chiK D.truth :=
                D.isTerminal.hom_ext _ _
              rwa [heq])
          (hdom.lift_fst _ _ _).symm hdom
      let eUW : U ≅ W' := IsLimit.conePointUniqueUpToIso hk'.isLimit hW_eta.isLimit
      have he1 : eUW.hom.hom ≫ mW.hom = m.hom :=
        congrArg InternalPresheaf.Hom.hom
          (IsLimit.conePointUniqueUpToIso_hom_comp hk'.isLimit hW_eta.isLimit WalkingCospan.left)
      have he2 : eUW.hom.hom ≫ hW.hom = h.hom :=
        congrArg InternalPresheaf.Hom.hom
          (IsLimit.conePointUniqueUpToIso_hom_comp hk'.isLimit hW_eta.isLimit WalkingCospan.right)
      have heI : eUW.hom.hom ≫ eUW.inv.hom = 𝟙 _ :=
          congrArg InternalPresheaf.Hom.hom eUW.hom_inv_id
      have heI' : eUW.inv.hom ≫ eUW.hom.hom = 𝟙 _ :=
          congrArg InternalPresheaf.Hom.hom eUW.inv_hom_id
      exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk (congrArg InternalPresheaf.Hom.hom
        hk'.w)
        (fun s => hW_car.lift s.fst s.snd s.condition ≫ eUW.inv.hom)
        (fun s => by rw [← he1, Category.assoc, ← Category.assoc eUW.inv.hom, heI',
          Category.id_comp]; exact hW_car.lift_fst _ _ _)
        (fun s => by rw [← he2, Category.assoc, ← Category.assoc eUW.inv.hom, heI',
          Category.id_comp]; exact hW_car.lift_snd _ _ _)
        (fun s l hl₁ hl₂ => by
          have := congrArg (· ≫ eUW.inv.hom) (hW_car.hom_ext
            (show (l ≫ eUW.hom.hom) ≫ mW.hom = hW_car.lift s.fst s.snd s.condition ≫ mW.hom by
              rw [Category.assoc, he1, hl₁]; exact (hW_car.lift_fst _ _ _).symm)
            (show (l ≫ eUW.hom.hom) ≫ hW.hom = hW_car.lift s.fst s.snd s.condition ≫ hW.hom by
              rw [Category.assoc, he2, hl₂]; exact (hW_car.lift_snd _ _ _).symm))
          simpa [Category.assoc, heI] using this))
    exact hval_k'
  let mapF : ∀ {X Y : InternalPresheaf C}, (X ⟶ Y) →
      (liftPresheafObj J C P X ⟶ liftPresheafObj J C P Y) :=
    fun {X Y} φ => (classify (liftEtaHom J C P X) φ (liftEtaHom_classified J C P X)).choose
  have hmapF : ∀ {X Y : InternalPresheaf C} (φ : X ⟶ Y),
      IsPullback (liftEtaHom J C P X) φ (mapF φ) (liftEtaHom J C P Y) :=
    fun φ => (classify (liftEtaHom J C P _) φ (liftEtaHom_classified J C P _)).choose_spec.1
  exact
    { lift :=
        { obj := liftPresheafObj J C P
          map := mapF
          map_id := fun X =>
            have : Mono (liftEtaHom J C P X) := by
              have : Mono D.truth := D.mono_truth
              have : Mono (liftDominance J C D).truth := (liftDominance J C D).mono_truth
              rcases liftEtaHom_classified J C P X with ⟨_, _, hp⟩
              exact (isPullback_mono_fst hp)
            (classify (liftEtaHom J C P X) (𝟙 X) (liftEtaHom_classified J C P X)).unique
              (hmapF (𝟙 X)) IsPullback.of_id_snd
          map_comp := fun {X Y Z} φ ψ =>
            (classify (liftEtaHom J C P X) (φ ≫ ψ) (liftEtaHom_classified J C P X)).unique
              (hmapF (φ ≫ ψ)) ((hmapF φ).paste_vert (hmapF ψ)) }
      eta :=
        { app := liftEtaHom J C P
          naturality := fun _ _ φ => (hmapF φ).w.symm }
      eta_classified := liftEtaHom_classified J C P
      eta_cartesian := fun φ => hmapF φ
      classify_partial := classify }

private lemma liftPMC_car_pb {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D)
    {X Y U : InternalPresheaf C} (m : U ⟶ Y) (h : U ⟶ X)
    (k : Y ⟶ (liftPMC J C P).lift.obj X)
    (hm : IsClassifiedBy (liftDominance J C D).truth m)
    (hk : IsPullback m h k ((liftPMC J C P).eta.app X)) :
    IsPullback m.hom h.hom k.hom (liftEta0 J C P X) := by
  let sc := sliceClassifyPresheaf J C P m h hm
  have hsc_pb : IsPullback m h sc.1 ((liftPMC J C P).eta.app X) := by
    have hdom := liftEta0_dom_isPullback J C P X
    have : Mono D.truth := D.mono_truth
    have : Mono (liftEta0 J C P X) := isPullback_mono_fst hdom
    exact IsPullback.of_isLimit (PullbackCone.IsLimit.mk (InternalPresheafHom_ext sc.2.w)
      (fun s =>
        have hl :=
            sc.2.lift_fst s.fst.hom s.snd.hom (congrArg InternalPresheaf.Hom.hom s.condition)
        have hr :=
            sc.2.lift_snd s.fst.hom s.snd.hom (congrArg InternalPresheaf.Hom.hom s.condition)
        { hom := sc.2.lift s.fst.hom s.snd.hom (congrArg InternalPresheaf.Hom.hom s.condition)
          hom_proj := by rw [← m.hom_proj, ← Category.assoc, hl, s.fst.hom_proj]
          hom_act := fun qx hqm hqv => sc.2.hom_ext
            (by let qY := Y.isPullback.lift s.pt.actMor (s.pt.actVal ≫ s.fst.hom)
                  (by rw [Category.assoc, s.fst.hom_proj, s.pt.isPullback.w])
                let qU := Y.isPullback.lift U.actMor (U.actVal ≫ m.hom)
                  (by rw [Category.assoc, m.hom_proj, U.isPullback.w])
                have hc : qx ≫ qU = qY := Y.isPullback.hom_ext
                  (by rw [Category.assoc, Y.isPullback.lift_fst, Y.isPullback.lift_fst]; exact hqm)
                  (by rw [Category.assoc, Y.isPullback.lift_snd, Y.isPullback.lift_snd,
                        ← Category.assoc, hqv, Category.assoc, hl])
                rw [Category.assoc, hl,
                  s.fst.hom_act qY (Y.isPullback.lift_fst _ _ _) (Y.isPullback.lift_snd _ _ _),
                  ← hc, Category.assoc,
                    ← m.hom_act qU (Y.isPullback.lift_fst _ _ _) (Y.isPullback.lift_snd _ _ _),
                  Category.assoc])
            (by let qX := X.isPullback.lift s.pt.actMor (s.pt.actVal ≫ s.snd.hom)
                  (by rw [Category.assoc, s.snd.hom_proj, s.pt.isPullback.w])
                let qU := X.isPullback.lift U.actMor (U.actVal ≫ h.hom)
                  (by rw [Category.assoc, h.hom_proj, U.isPullback.w])
                have hc : qx ≫ qU = qX := X.isPullback.hom_ext
                  (by rw [Category.assoc, X.isPullback.lift_fst, X.isPullback.lift_fst]; exact hqm)
                  (by rw [Category.assoc, X.isPullback.lift_snd, X.isPullback.lift_snd,
                        ← Category.assoc, hqv, Category.assoc, hr])
                rw [Category.assoc, hr,
                  s.snd.hom_act qX (X.isPullback.lift_fst _ _ _) (X.isPullback.lift_snd _ _ _),
                  ← hc, Category.assoc,
                    ← h.hom_act qU (X.isPullback.lift_fst _ _ _) (X.isPullback.lift_snd _ _ _),
                  Category.assoc]) })
      (fun _ => InternalPresheafHom_ext (sc.2.lift_fst _ _ _))
      (fun _ => InternalPresheafHom_ext (sc.2.lift_snd _ _ _))
      (fun _ _ hl₁ hl₂ => InternalPresheafHom_ext (sc.2.hom_ext
        ((congrArg InternalPresheaf.Hom.hom hl₁).trans (sc.2.lift_fst _ _ _).symm)
        ((congrArg InternalPresheaf.Hom.hom hl₂).trans (sc.2.lift_snd _ _ _).symm))))
  have heq : k = sc.1 := ((liftPMC J C P).classify_partial m h hm).unique hk hsc_pb
  rw [heq]; exact sc.2

private lemma liftPMC_map_val {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D)
    {X Y : InternalPresheaf C} (φ : X ⟶ Y) :
    ((liftPMC J C P).lift.map φ).hom ≫ liftVal J C P Y =
      liftVal J C P X ≫ P.lift.map φ.hom := by
  have h1 : IsPullback (liftEta0 J C P X) φ.hom
      (((liftPMC J C P).lift.map φ).hom ≫ liftVal J C P Y) (P.eta.app Y.carrier) := by
    have hcar : IsPullback (liftEta0 J C P X) φ.hom
        ((liftPMC J C P).lift.map φ).hom (liftEta0 J C P Y) :=
      liftPMC_car_pb J C P (liftEtaHom J C P X) φ _
        (liftEtaHom_classified J C P X) ((liftPMC J C P).eta_cartesian φ)
    simpa [Category.comp_id] using hcar.paste_vert (liftEta0_val_isPullback J C P Y)
  have h2 : IsPullback (liftEta0 J C P X) φ.hom
      (liftVal J C P X ≫ P.lift.map φ.hom) (P.eta.app Y.carrier) := by
    simpa [Category.id_comp] using
      (liftEta0_val_isPullback J C P X).paste_vert (P.eta_cartesian φ.hom)
  exact (P.classify_partial (liftEta0 J C P X) φ.hom
    ⟨_, _, liftEta0_dom_isPullback J C P X⟩).unique h1 h2

/-- Natural isomorphism `π^* ⋙ L' ≅ L ⋙ π^*` (lifting commutes with `π^*`). -/
private lemma liftPiStar_eta_classified {D : Dominance (Sheaf J (Type u))}
    (P : PartialMapClassifier D) (A : Sheaf J (Type u)) :
    IsClassifiedBy (liftDominance J C D).truth ((piStar J C).map (P.eta.app A)) := by
  rcases P.eta_classified A with ⟨cA, uA, hpA⟩
  exact isClassifiedBy_piStar_of_carrier J C D ((piStar J C).map (P.eta.app A))
    ((isPullback_prod_map_id J C.obj (P.eta.app A)).paste_vert hpA)
    (by
      have hv : ((piStar J C).obj (P.lift.obj A)).actVal ≫ (prod.snd ≫ cA) =
          prod.snd ≫ cA :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ cA)
          ((pmap_snd J C.tgt (𝟙 _)).trans (Category.comp_id _)))
      have ha : ((piStar J C).obj (P.lift.obj A)).act ≫ (prod.snd ≫ cA) =
          prod.snd ≫ cA :=
        (Category.assoc _ _ _).symm.trans (congrArg (· ≫ cA)
          ((pmap_snd J C.src (𝟙 _)).trans (Category.comp_id _)))
      exact hv.trans ha.symm)

noncomputable def liftPiStarIso {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D) :
    piStar J C ⋙ (liftPMC J C P).lift ≅ P.lift ⋙ piStar J C := by
  let L' := (liftPMC J C P).lift
  have hinv_A : ∀ A : Sheaf J (Type u),
      (L'.obj ((piStar J C).obj A)).actVal ≫
          liftVal J C P ((piStar J C).obj A) ≫ P.lift.map prod.snd =
        (L'.obj ((piStar J C).obj A)).act ≫
          liftVal J C P ((piStar J C).obj A) ≫ P.lift.map prod.snd := fun A => by
    let X := (piStar J C).obj A
    let LX := L'.obj X
    let mD : pullback (LX.actVal ≫ liftVal J C P X) (P.eta.app X.carrier) ⟶ LX.actObj :=
      pullback.fst _ _
    have hpb_v : IsPullback mD (pullback.snd _ _) (LX.actVal ≫
        liftVal J C P X) (P.eta.app X.carrier) :=
      IsPullback.of_hasPullback _ _
    have hcls : IsClassifiedBy D.truth mD := by
      rcases P.eta_classified X.carrier with ⟨_, _, hpE⟩
      exact ⟨_, _, hpb_v.paste_vert hpE⟩
    have hlhs := hpb_v.paste_vert (P.eta_cartesian (prod.snd : C.obj ⨯ A ⟶ A))
    have hval : IsPullback mD (pullback.snd _ _) LX.actVal (liftEta0 J C P X) :=
      isPullback_liftEta0_of_val J C P X LX.actVal
    have hqx_w : (mD ≫ LX.actMor) ≫ C.tgt = pullback.snd _ _ ≫ X.proj := by
      rw [Category.assoc, LX.isPullback.w,
        ← Category.assoc, hval.w]; exact congrArg (_ ≫ ·) (liftEta0_proj J C P X)
    let qD := X.isPullback.lift (mD ≫ LX.actMor) (pullback.snd _ _) hqx_w
    have hact_pb : IsPullback mD (qD ≫ X.act) LX.act (liftEta0 J C P X) :=
      (slice_classify J C P X (LX.actMor ≫ C.src) mD (qD ≫ X.act) hcls
        (by rw [Category.assoc, X.act_proj, ← Category.assoc, X.isPullback.lift_fst,
          Category.assoc])).choose_spec.1.2
    have hact_v := hact_pb.paste_vert (liftEta0_val_isPullback J C P X)
    rw [Category.comp_id] at hact_v
    have hrhs := hact_v.paste_vert (P.eta_cartesian (prod.snd : C.obj ⨯ A ⟶ A))
    have hq_snd : (qD ≫ X.act) ≫ prod.snd = pullback.snd _ _ ≫ prod.snd := by
      have h1 : (qD ≫ X.act) ≫ prod.snd = (qD ≫ X.actVal) ≫ prod.snd := by
        have ha : X.act ≫ prod.snd = prod.snd :=
          (pmap_snd J C.src (𝟙 A)).trans (Category.comp_id _)
        have hv : X.actVal ≫ prod.snd = prod.snd :=
          (pmap_snd J C.tgt (𝟙 A)).trans (Category.comp_id _)
        exact (Category.assoc qD _ _).trans ((congrArg _ ha).trans
          ((congrArg _ hv.symm).trans (Category.assoc qD _ _).symm))
      exact h1.trans (congrArg (· ≫ prod.snd)
        (X.isPullback.lift_snd (mD ≫ LX.actMor) (pullback.snd _ _) hqx_w))
    rw [hq_snd] at hrhs
    have hu := (P.classify_partial mD (pullback.snd _ _ ≫ prod.snd) hcls).unique hlhs hrhs
    exact (Category.assoc LX.actVal _ _).symm.trans (hu.trans (Category.assoc LX.act _ _))
  let eta_piStar_cls := liftPiStar_eta_classified J C P
  let fwd : ∀ A : Sheaf J (Type u),
      L'.obj ((piStar J C).obj A) ⟶ (piStar J C).obj (P.lift.obj A) := fun A =>
    (homToPiStarEquiv J C (L'.obj ((piStar J C).obj A)) (P.lift.obj A)).symm
      ⟨liftVal J C P ((piStar J C).obj A) ≫ P.lift.map prod.snd, hinv_A A⟩
  let bwd : ∀ A : Sheaf J (Type u),
      (piStar J C).obj (P.lift.obj A) ⟶ L'.obj ((piStar J C).obj A) := fun A =>
    ((liftPMC J C P).classify_partial ((piStar J C).map (P.eta.app A)) (𝟙 _)
      (eta_piStar_cls A)).choose
  have hbwd : ∀ A : Sheaf J (Type u), IsPullback ((piStar J C).map (P.eta.app A)) (𝟙 _)
      (bwd A) ((liftPMC J C P).eta.app ((piStar J C).obj A)) := fun A =>
    ((liftPMC J C P).classify_partial ((piStar J C).map (P.eta.app A)) (𝟙 _)
      (eta_piStar_cls A)).choose_spec.1
  refine NatIso.ofComponents
    (fun A =>
      { hom := fwd A
        inv := bwd A
        hom_inv_id := by
          have hfwd_pb : IsPullback ((liftPMC J C P).eta.app ((piStar J C).obj A)) (𝟙 _)
              (fwd A) ((piStar J C).map (P.eta.app A)) := by
            have h1 : IsPullback (liftEta0 J C P ((piStar J C).obj A))
                (prod.snd : C.obj ⨯ A ⟶ A)
                (liftVal J C P ((piStar J C).obj A) ≫ P.lift.map prod.snd) (P.eta.app A) := by
              have h0 := (liftEta0_val_isPullback J C P ((piStar J C).obj A)).paste_vert
                (P.eta_cartesian (prod.snd : C.obj ⨯ A ⟶ A))
              have hid : 𝟙 ((piStar J C).obj A).carrier ≫ (prod.snd : C.obj ⨯ A ⟶ A) =
                  prod.snd := Category.id_comp _
              rwa [hid] at h0
            have hmonoE : Mono (P.eta.app ((piStar J C).obj A).carrier) := mono_eta J P _
            have hmono0 : Mono (liftEta0 J C P ((piStar J C).obj A)) :=
              isPullback_mono_fst (liftEta0_val_isPullback J C P ((piStar J C).obj A))
            have hmonoH : Mono ((liftPMC J C P).eta.app ((piStar J C).obj A)).hom := hmono0
            let p2 : C.obj ⨯ A ⟶ A := prod.snd
            have hsc : ∀ s : PullbackCone (fwd A) ((piStar J C).map (P.eta.app A)),
                s.fst.hom ≫ (liftVal J C P ((piStar J C).obj A) ≫ P.lift.map p2) =
                  (s.snd.hom ≫ p2) ≫ P.eta.app A := fun s =>
              ((Category.assoc s.fst.hom _ _).trans (congrArg _ (prod.lift_snd _ _))).symm.trans
                ((congrArg (fun q => q.hom ≫ prod.snd) s.condition).trans
                  (((Category.assoc s.snd.hom _ _).trans
                    (congrArg _ (pmap_snd J (𝟙 C.obj) (P.eta.app A)))).trans
                    (Category.assoc _ _ _).symm))
            have hw_fwd : (liftPMC J C P).eta.app ((piStar J C).obj A) ≫ fwd A =
                𝟙 ((piStar J C).obj A) ≫ (piStar J C).map (P.eta.app A) :=
              (homToPiStarEquiv J C ((piStar J C).obj A) (P.lift.obj A)).injective (Subtype.ext
                (((Category.assoc _ _ _).trans ((congrArg _ (prod.lift_snd _ _)).trans h1.w)).trans
                  ((congrArg (fun q => q.hom ≫ prod.snd)
                    (Category.id_comp ((piStar J C).map (P.eta.app A)))).trans
                    (pmap_snd J (𝟙 C.obj) (P.eta.app A))).symm))
            refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw_fwd
              (fun s => liftHomOfMono J C s.fst ((liftPMC J C P).eta.app ((piStar J C).obj A))
                (h1.lift s.fst.hom (s.snd.hom ≫ p2) (hsc s)) (h1.lift_fst _ _ (hsc s)))
              (fun s => liftHomOfMono_comp J C s.fst ((liftPMC J C P).eta.app ((piStar J C).obj A))
                (h1.lift s.fst.hom (s.snd.hom ≫ p2) (hsc s)) (h1.lift_fst _ _ (hsc s)))
              (fun s => (homToPiStarEquiv J C s.pt A).injective (Subtype.ext
                ((Category.comp_id _).trans (h1.lift_snd s.fst.hom (s.snd.hom ≫ p2) (hsc s)))))
              (fun s l hl₁ _ => InternalPresheafHom_ext
                ((cancel_mono (liftEta0 J C P ((piStar J C).obj A))).mp
                  ((congrArg InternalPresheaf.Hom.hom hl₁).trans
                    (h1.lift_fst s.fst.hom (s.snd.hom ≫ p2) (hsc s)).symm))))
          have hcomp := hfwd_pb.paste_vert (hbwd A)
          rw [Category.id_comp] at hcomp
          have : Mono ((liftPMC J C P).eta.app ((piStar J C).obj A)) := by
            have : Mono D.truth := D.mono_truth
            have : Mono (liftDominance J C D).truth := (liftDominance J C D).mono_truth
            rcases (liftPMC J C P).eta_classified ((piStar J C).obj A) with ⟨_, _, hp⟩
            exact (isPullback_mono_fst hp)
          exact ((liftPMC J C P).classify_partial _ (𝟙 _)
            ((liftPMC J C P).eta_classified _)).unique hcomp IsPullback.of_id_snd
        inv_hom_id := by
          apply (homToPiStarEquiv J C ((piStar J C).obj (P.lift.obj A)) (P.lift.obj A)).injective
          ext1
          have hbwd_car : IsPullback (pmap J (𝟙 C.obj) (P.eta.app A)) (𝟙 (C.obj ⨯ A))
              (bwd A).hom (liftEta0 J C P ((piStar J C).obj A)) := by
            exact liftPMC_car_pb J C P ((piStar J C).map (P.eta.app A)) (𝟙 _) (bwd A)
              (eta_piStar_cls A) (hbwd A)
          have h1 : IsPullback (pmap J (𝟙 C.obj) (P.eta.app A)) (prod.snd : C.obj ⨯ A ⟶ A)
              ((bwd A).hom ≫ liftVal J C P ((piStar J C).obj A) ≫ P.lift.map prod.snd)
              (P.eta.app A) := by
            let p2 : C.obj ⨯ A ⟶ A := prod.snd
            let rA := liftVal J C P ((piStar J C).obj A) ≫ P.lift.map p2
            have hpv : IsPullback (liftEta0 J C P ((piStar J C).obj A)) p2 rA (P.eta.app A) :=
              Eq.ndrec
                (motive := fun q =>
                  IsPullback (liftEta0 J C P ((piStar J C).obj A)) q rA (P.eta.app A))
                ((liftEta0_val_isPullback J C P ((piStar J C).obj A)).paste_vert
                  (P.eta_cartesian p2))
                (Category.id_comp p2)
            exact Eq.ndrec
              (motive := fun q =>
                IsPullback (pmap J (𝟙 C.obj) (P.eta.app A)) q ((bwd A).hom ≫ rA) (P.eta.app A))
              (hbwd_car.paste_vert hpv) (Category.id_comp p2)
          have h2 : IsPullback (pmap J (𝟙 C.obj) (P.eta.app A)) prod.snd
              (prod.snd : C.obj ⨯ P.lift.obj A ⟶ P.lift.obj A) (P.eta.app A) :=
            isPullback_prod_map_id J C.obj (P.eta.app A)
          have hcls : IsClassifiedBy D.truth
              (pmap J (𝟙 C.obj) (P.eta.app A) : C.obj ⨯ A ⟶ C.obj ⨯ P.lift.obj A) := by
            rcases P.eta_classified A with ⟨_, _, hpA⟩
            exact ⟨_, _, h2.paste_vert hpA⟩
          have heq := (P.classify_partial _ prod.snd hcls).unique h1 h2
          exact ((Category.assoc (bwd A).hom _ _).trans (congrArg _ (prod.lift_snd _ _))).trans
            (heq.trans (Category.id_comp _).symm) })
    (fun {A B} f => by
      apply (homToPiStarEquiv J C _ (P.lift.obj B)).injective
      ext1
      have hL : (((liftPMC J C P).lift.map ((piStar J C).map f)) ≫ fwd B).hom ≫ prod.snd =
          (((liftPMC J C P).lift.map ((piStar J C).map f)).hom ≫
            liftVal J C P ((piStar J C).obj B)) ≫ P.lift.map prod.snd :=
        ((Category.assoc _ _ _).trans (congrArg _ (prod.lift_snd _ _))).trans
          (Category.assoc _ _ _).symm
      have hR : (fwd A ≫ (piStar J C).map (P.lift.map f)).hom ≫ prod.snd =
          liftVal J C P ((piStar J C).obj A) ≫ P.lift.map (prod.snd ≫ f) :=
        ((Category.assoc _ _ _).trans ((congrArg _ (pmap_snd J (𝟙 C.obj) (P.lift.map f))).trans
          (prod.lift_snd_assoc _ _ _))).trans
          ((Category.assoc _ _ _).trans (congrArg _ (P.lift.map_comp _ _).symm))
      change (((liftPMC J C P).lift.map ((piStar J C).map f)) ≫ fwd B).hom ≫ prod.snd =
        (fwd A ≫ (piStar J C).map (P.lift.map f)).hom ≫ prod.snd
      exact hL.trans (((congrArg (· ≫ P.lift.map prod.snd)
        (liftPMC_map_val J C P ((piStar J C).map f))).trans
        ((Category.assoc _ _ _).trans (congrArg _ ((P.lift.map_comp _ _).symm.trans
          (congrArg P.lift.map (pmap_snd J (𝟙 C.obj) f)))))).trans hR.symm))

/-! #### Inductive initial algebra, final coalgebra, comparison map, and completeness -/

private noncomputable def iterLiftPiStarIso {D : Dominance (Sheaf J (Type u))} (P :
  PartialMapClassifier D)
    (init : Sheaf J (Type u)) :
    ∀ n : ℕ, iterLiftObj (liftPMC J C P).lift ((piStar J C).obj init) n ≅
      (piStar J C).obj (iterLiftObj P.lift init n)
  | 0 => Iso.refl _
  | n + 1 =>
      (liftPMC J C P).lift.mapIso (iterLiftPiStarIso P init n) ≪≫
        (liftPiStarIso J C P).app (iterLiftObj P.lift init n)

private lemma iterLiftPiStarIso_step {D : Dominance (Sheaf J (Type u))}
    (P : PartialMapClassifier D) {init : Sheaf J (Type u)} (hI : IsInitial init)
    (hI' : IsInitial ((piStar J C).obj init)) :
    ∀ n : ℕ,
      iterLiftStep (liftPMC J C P).lift hI' n ≫ (iterLiftPiStarIso J C P init (n + 1)).hom =
        (iterLiftPiStarIso J C P init n).hom ≫ (piStar J C).map (iterLiftStep P.lift hI n) := by
  intro n
  induction n with
  | zero => exact hI'.hom_ext _ _
  | succ m ihm =>
      let L' := (liftPMC J C P).lift
      let α := (liftPiStarIso J C P).hom
      let e := (iterLiftPiStarIso J C P init m).hom
      let e1 := (iterLiftPiStarIso J C P init (m + 1)).hom
      let st := iterLiftStep P.lift hI m
      let st' := iterLiftStep L' hI' m
      have h1 : L'.map st' ≫ L'.map e1 = L'.map e ≫ L'.map ((piStar J C).map st) :=
        (L'.map_comp st' e1).symm.trans ((congrArg L'.map ihm).trans (L'.map_comp e _))
      have h2 : L'.map ((piStar J C).map st) ≫ α.app (iterLiftObj P.lift init (m + 1)) =
          α.app (iterLiftObj P.lift init m) ≫ (piStar J C).map (P.lift.map st) :=
        α.naturality st
      change L'.map st' ≫ (L'.map e1 ≫ α.app (iterLiftObj P.lift init (m + 1))) =
        (L'.map e ≫ α.app (iterLiftObj P.lift init m)) ≫ (piStar J C).map (P.lift.map st)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h1).trans
        ((Category.assoc _ _ _).trans ((congrArg _ h2).trans (Category.assoc _ _ _).symm)))

/-- `piStar` preserves internal completeness along any morphism `f : X ⟶ Y` in `Sheaf J (Type u)`.
-/
lemma liftInternallyComplete {X Y A : Sheaf J (Type u)} {f : X ⟶ Y} (hA : IsInternallyComplete f A)
  :
    IsInternallyComplete ((piStar J C).map f) ((piStar J C).obj A) := by
  intro Z ZX ZY pX qX pY qY zf hX hY hzp hzq g
  let eX : ZX ≅ prodPiStarObj J C Z X :=
    IsLimit.conePointUniqueUpToIso hX (prodPiStarIsLimit J C Z X)
  let eY : ZY ≅ prodPiStarObj J C Z Y :=
    IsLimit.conePointUniqueUpToIso hY (prodPiStarIsLimit J C Z Y)
  have heX1 : eX.hom ≫ prodPiStarFst J C Z X = pX :=
    IsLimit.conePointUniqueUpToIso_hom_comp hX (prodPiStarIsLimit J C Z X) ⟨WalkingPair.left⟩
  have heX2 : eX.hom ≫ prodPiStarSnd J C Z X = qX :=
    IsLimit.conePointUniqueUpToIso_hom_comp hX (prodPiStarIsLimit J C Z X) ⟨WalkingPair.right⟩
  have heY1 : eY.hom ≫ prodPiStarFst J C Z Y = pY :=
    IsLimit.conePointUniqueUpToIso_hom_comp hY (prodPiStarIsLimit J C Z Y) ⟨WalkingPair.left⟩
  have heY2 : eY.hom ≫ prodPiStarSnd J C Z Y = qY :=
    IsLimit.conePointUniqueUpToIso_hom_comp hY (prodPiStarIsLimit J C Z Y) ⟨WalkingPair.right⟩
  let Z₀ : Sheaf J (Type u) := (piShriek J C).obj Z
  let fX := frobeniusIso J C Z X
  let fY := frobeniusIso J C Z Y
  have hzf_e : eX.inv ≫ zf ≫ eY.hom =
      ({ hom := pmap J (𝟙 Z.carrier) f
         hom_proj := by dsimp [prodPiStarObj]; rw [pmap_fst_assoc, Category.comp_id]
         hom_act := fun qx hqm hqv => prod.hom_ext
           (by
             have hq1 : qx ≫ prod.fst = prod.fst :=
               Z.isPullback.hom_ext
                 ((Category.assoc qx _ _).symm.trans hqm)
                 (by have e := congrArg (· ≫ prod.fst) hqv
                     have el : (qx ≫ (prodPiStarObj J C Z Y).actVal) ≫ prod.fst = (qx ≫ prod.fst) ≫
                         Z.actVal :=
                       (Category.assoc qx _ _).trans ((congrArg _ (pmap_fst J _ _)).trans
                         (Category.assoc _ _ _).symm)
                     have er : ((prodPiStarObj J C Z X).actVal ≫ pmap J (𝟙 Z.carrier) f) ≫
                         prod.fst =
                         prod.fst ≫ Z.actVal :=
                       (Category.assoc _ _ _).trans ((congrArg _ (pmap_fst J _ _)).trans
                         ((congrArg _ (Category.comp_id _)).trans (pmap_fst J _ _)))
                     exact el.symm.trans (e.trans er))
             have hl : ((prodPiStarObj J C Z X).act ≫ pmap J (𝟙 Z.carrier) f) ≫
                 prod.fst = prod.fst ≫ Z.act :=
               (Category.assoc _ _ _).trans ((congrArg _ (pmap_fst J _ _)).trans
                 ((congrArg _ (Category.comp_id _)).trans (pmap_fst J _ _)))
             have hr : (qx ≫ (prodPiStarObj J C Z Y).act) ≫ prod.fst = prod.fst ≫ Z.act :=
               (Category.assoc qx _ _).trans ((congrArg _ (pmap_fst J _ _)).trans
                 ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Z.act) hq1)))
             exact hl.trans hr.symm)
           (by
             have e := congrArg (· ≫ prod.snd) hqv
             have el : (qx ≫ (prodPiStarObj J C Z Y).actVal) ≫ prod.snd = qx ≫ prod.snd :=
               (Category.assoc qx _ _).trans ((congrArg _ (pmap_snd J _ _)).trans
                 (congrArg _ (Category.comp_id _)))
             have er : ((prodPiStarObj J C Z X).actVal ≫ pmap J (𝟙 Z.carrier) f) ≫
                 prod.snd = prod.snd ≫ f :=
               (Category.assoc _ _ _).trans ((congrArg _ (pmap_snd J _ _)).trans
                 ((pmap_snd_assoc J _ _ _).trans (congrArg (· ≫ f) (Category.comp_id _))))
             have hl : ((prodPiStarObj J C Z X).act ≫ pmap J (𝟙 Z.carrier) f) ≫
                 prod.snd = prod.snd ≫ f :=
               (Category.assoc _ _ _).trans ((congrArg _ (pmap_snd J _ _)).trans
                 ((pmap_snd_assoc J _ _ _).trans (congrArg (· ≫ f) (Category.comp_id _))))
             have hr : (qx ≫ (prodPiStarObj J C Z Y).act) ≫ prod.snd = qx ≫ prod.snd :=
               (Category.assoc qx _ _).trans ((congrArg _ (pmap_snd J _ _)).trans
                 (congrArg _ (Category.comp_id _)))
             exact hl.trans ((el.symm.trans (e.trans er)).symm.trans hr.symm)) } :
        prodPiStarObj J C Z X ⟶ prodPiStarObj J C Z Y) :=
    BinaryFan.IsLimit.hom_ext (prodPiStarIsLimit J C Z Y)
      (by
        change (eX.inv ≫ zf ≫ eY.hom) ≫ prodPiStarFst J C Z Y = _ ≫ prodPiStarFst J C Z Y
        rw [Category.assoc, Category.assoc, heY1, hzp, ← heX1, Iso.inv_hom_id_assoc]
        exact InternalPresheafHom_ext ((pmap_fst J (𝟙 Z.carrier) f).trans
          (Category.comp_id _)).symm)
      (by
        change (eX.inv ≫ zf ≫ eY.hom) ≫ prodPiStarSnd J C Z Y = _ ≫ prodPiStarSnd J C Z Y
        rw [Category.assoc, Category.assoc, heY2, hzq, ← heX2, Category.assoc,
          Iso.inv_hom_id_assoc]
        exact InternalPresheafHom_ext (by
          dsimp [prodPiStarSnd, piStar]
          exact prod.hom_ext
            (((Category.assoc _ _ _).trans ((congrArg _ (pmap_fst J (𝟙 C.obj) f)).trans
              ((congrArg _ (Category.comp_id _)).trans (prod.lift_fst _ _)))).trans
              ((Category.assoc _ _ _).trans ((congrArg _ (prod.lift_fst _ _)).trans
                ((pmap_fst_assoc J (𝟙 Z.carrier) f Z.proj).trans (congrArg (· ≫
                  Z.proj) (Category.comp_id _))))).symm)
            (((Category.assoc _ _ _).trans ((congrArg _ (pmap_snd J (𝟙 C.obj) f)).trans
              (prod.lift_snd_assoc _ _ _))).trans
              ((Category.assoc _ _ _).trans ((congrArg _ (prod.lift_snd _ _)).trans
                (pmap_snd J (𝟙 Z.carrier) f))).symm)))
  have hπ_comm : coequalizer.π (prodPiStarObj J C Z X).actVal (prodPiStarObj J C Z X).act ≫
      fX.hom ≫ pmap J (𝟙 Z₀) f ≫ fY.inv =
      (eX.inv ≫ zf ≫ eY.hom).hom ≫
        coequalizer.π (prodPiStarObj J C Z Y).actVal (prodPiStarObj J C Z Y).act := by
    apply (cancel_mono fY.hom).mp
    have hL1 : (coequalizer.π (prodPiStarObj J C Z X).actVal (prodPiStarObj J C Z X).act ≫
        fX.hom ≫ pmap J (𝟙 Z₀) f ≫ fY.inv) ≫ fY.hom =
        pmap J (coequalizer.π Z.actVal Z.act) (𝟙 X) ≫ pmap J (𝟙 Z₀) f :=
      ((Category.assoc _ _ fY.hom).trans
        (congrArg _ ((Category.assoc fX.hom _ fY.hom).trans
          (congrArg _ ((Category.assoc _ fY.inv fY.hom).trans
            ((congrArg _ fY.inv_hom_id).trans (Category.comp_id _))))))).trans
        ((Category.assoc _ fX.hom _).symm.trans
          (congrArg (· ≫ pmap J (𝟙 Z₀) f) (frobeniusIso_π J C Z X)))
    have hR1 : ((eX.inv ≫ zf ≫ eY.hom).hom ≫
        coequalizer.π (prodPiStarObj J C Z Y).actVal (prodPiStarObj J C Z Y).act) ≫ fY.hom =
        pmap J (𝟙 Z.carrier) f ≫ pmap J (coequalizer.π Z.actVal Z.act) (𝟙 Y) :=
      ((Category.assoc _ _ fY.hom).trans
        (congrArg _ (frobeniusIso_π J C Z Y))).trans
        (congrArg (fun r => r.hom ≫ pmap J (coequalizer.π Z.actVal Z.act) (𝟙 Y)) hzf_e)
    refine hL1.trans (Eq.trans ?_ hR1.symm)
    have h1 := (pmap_comp J (coequalizer.π Z.actVal Z.act) (𝟙 X) (𝟙 Z₀) f).trans
      (congrArg₂ (pmap J) (Category.comp_id _) (Category.id_comp f))
    have h2 := (pmap_comp J (𝟙 Z.carrier) f (coequalizer.π Z.actVal Z.act) (𝟙 Y)).trans
      (congrArg₂ (pmap J) (Category.id_comp _) (Category.comp_id f))
    exact h1.trans h2.symm
  let trX : (ZX ⟶ (piStar J C).obj A) ≃ (Z₀ ⨯ X ⟶ A) :=
    { toFun := fun k => fX.inv ≫ (piShriekHomEquiv J C _ A).symm (eX.inv ≫ k)
      invFun := fun l => eX.hom ≫ piShriekHomEquiv J C _ A (fX.hom ≫ l)
      left_inv := fun k => by simp
      right_inv := fun l => by simp }
  let trY : (ZY ⟶ (piStar J C).obj A) ≃ (Z₀ ⨯ Y ⟶ A) :=
    { toFun := fun k => fY.inv ≫ (piShriekHomEquiv J C _ A).symm (eY.inv ≫ k)
      invFun := fun l => eY.hom ≫ piShriekHomEquiv J C _ A (fY.hom ≫ l)
      left_inv := fun k => by simp
      right_inv := fun l => by simp }
  have htr : ∀ k : ZY ⟶ (piStar J C).obj A, trX (zf ≫ k) = pmap J (𝟙 Z₀) f ≫ trY k := fun k => by
    apply (cancel_epi fX.hom).mp
    apply (cancel_epi (coequalizer.π (prodPiStarObj J C Z X).actVal _)).mp
    have hR : coequalizer.π (prodPiStarObj J C Z X).actVal (prodPiStarObj J C Z X).act ≫
        fX.hom ≫ pmap J (𝟙 Z₀) f ≫ trY k =
        (eX.inv ≫ zf ≫ eY.hom).hom ≫ (eY.inv ≫ k).hom ≫ prod.snd := by
      have e1 : coequalizer.π (prodPiStarObj J C Z X).actVal (prodPiStarObj J C Z X).act ≫
          fX.hom ≫ pmap J (𝟙 Z₀) f ≫ trY k =
          (coequalizer.π (prodPiStarObj J C Z X).actVal (prodPiStarObj J C Z X).act ≫
            fX.hom ≫ pmap J (𝟙 Z₀) f ≫ fY.inv) ≫
            (piShriekHomEquiv J C (prodPiStarObj J C Z Y) A).symm (eY.inv ≫ k) :=
        (congrArg (coequalizer.π _ _ ≫ ·)
          ((congrArg (fX.hom ≫ ·) (Category.assoc _ fY.inv _).symm).trans
            (Category.assoc fX.hom _ _).symm)).trans
          (Category.assoc _ _ _).symm
      exact e1.trans ((congrArg (· ≫ _) hπ_comm).trans
        ((Category.assoc _ _ _).trans (congrArg _ (coequalizer.π_desc _ _))))
    have hL : coequalizer.π (prodPiStarObj J C Z X).actVal (prodPiStarObj J C Z X).act ≫
        fX.hom ≫ trX (zf ≫ k) = (eX.inv ≫ zf ≫ k).hom ≫ prod.snd :=
      (congrArg (coequalizer.π _ _ ≫ ·) (fX.hom_inv_id_assoc _)).trans
        (coequalizer.π_desc _ _)
    have heq : eX.inv ≫ zf ≫ k = (eX.inv ≫ zf ≫ eY.hom) ≫ (eY.inv ≫ k) := by
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    exact hL.trans ((congrArg (fun r => r.hom ≫ prod.snd) heq).trans
      ((Category.assoc _ _ _).trans hR.symm))
  obtain ⟨l₀, hl₀, huniq⟩ := hA (prod.fst : Z₀ ⨯ X ⟶ Z₀) prod.snd
    (prod.fst : Z₀ ⨯ Y ⟶ Z₀) prod.snd (pmap J (𝟙 Z₀) f)
    (Limits.prodIsProd Z₀ X) (Limits.prodIsProd Z₀ Y) ((pmap_fst J (𝟙 Z₀) f).trans
      (Category.comp_id _)) (pmap_snd J (𝟙 Z₀) f) (trX g)
  refine ⟨trY.symm l₀, ?_, fun k hk => ?_⟩
  · apply trX.injective
    rw [htr, Equiv.apply_symm_apply, hl₀]
  · apply trY.injective
    rw [Equiv.apply_symm_apply]
    exact huniq (trY k) ((htr k).symm.trans (congrArg trX hk))

private noncomputable def liftOmegaBarIsTerminal (T : SDTStructure (Sheaf J (Type u))) :
    let L' := (liftPMC J C T.pmc).lift
    let αIso := liftPiStarIso J C T.pmc
    IsTerminal ({ V := (piStar J C).obj T.omegaBar.V
                  str := (piStar J C).map T.omegaBar.str ≫ (αIso.app T.omegaBar.V).inv } :
      Endofunctor.Coalgebra L') := by
  let L := T.pmc.lift
  let L' := (liftPMC J C T.pmc).lift
  let αIso := liftPiStarIso J C T.pmc
  let ωbar' : Endofunctor.Coalgebra L' :=
    { V := (piStar J C).obj T.omegaBar.V
      str := (piStar J C).map T.omegaBar.str ≫ (αIso.app T.omegaBar.V).inv }
  exact
    IsTerminal.ofUniqueHom
      (fun B =>
        let B₀ : Endofunctor.Coalgebra L :=
          { V := B.V.carrier
            str := B.str.hom ≫ liftVal J C T.pmc B.V }
        let m₀ := T.omegaBar_isTerminal.from B₀
        have hinv : B.V.actVal ≫ m₀.f = B.V.act ≫ m₀.f := by
          let LB := L'.obj B.V
          let mD : pullback (LB.actVal ≫ liftVal J C T.pmc B.V) (T.pmc.eta.app B.V.carrier) ⟶
              LB.actObj := pullback.fst _ _
          have hpb_v : IsPullback mD (pullback.snd _ _)
              (LB.actVal ≫ liftVal J C T.pmc B.V) (T.pmc.eta.app B.V.carrier) :=
            IsPullback.of_hasPullback _ _
          have hmD_cls : IsClassifiedBy T.dom.truth mD := by
            rcases T.pmc.eta_classified B.V.carrier with ⟨_, _, hpE⟩
            exact ⟨_, _, hpb_v.paste_vert hpE⟩
          have hval : IsPullback mD (pullback.snd _ _) LB.actVal (liftEta0 J C T.pmc B.V) :=
            isPullback_liftEta0_of_val J C T.pmc B.V LB.actVal
          have hqx_w : (mD ≫ LB.actMor) ≫ C.tgt = pullback.snd _ _ ≫ B.V.proj :=
            ((Category.assoc mD _ _).trans ((congrArg _ LB.isPullback.w).trans
              ((Category.assoc mD _ _).symm.trans (congrArg (· ≫ _) hval.w)))).trans
              ((Category.assoc _ _ _).trans (congrArg _ (liftEta0_proj J C T.pmc B.V)))
          let qD : _ ⟶ B.V.actObj := B.V.isPullback.lift (mD ≫ LB.actMor) (pullback.snd _ _) hqx_w
          let actStr : LB.actObj ⟶ L.obj B.V.actObj :=
            (T.pmc.classify_partial mD qD hmD_cls).choose
          have hactStr : IsPullback mD qD actStr (T.pmc.eta.app B.V.actObj) :=
            (T.pmc.classify_partial mD qD hmD_cls).choose_spec.1
          have hstr_val : actStr ≫ L.map B.V.actVal = LB.actVal ≫ liftVal J C T.pmc B.V := by
            have h1 := hactStr.paste_vert (T.pmc.eta_cartesian B.V.actVal)
            rw [B.V.isPullback.lift_snd] at h1
            exact (T.pmc.classify_partial mD (pullback.snd _ _) hmD_cls).unique h1 hpb_v
          have hstr_act : actStr ≫ L.map B.V.act = LB.act ≫ liftVal J C T.pmc B.V := by
            have h1 := hactStr.paste_vert (T.pmc.eta_cartesian B.V.act)
            have h2 := ((slice_classify J C T.pmc B.V (LB.actMor ≫ C.src) mD (qD ≫ B.V.act)
              hmD_cls (by rw [Category.assoc, B.V.act_proj, ← Category.assoc,
                B.V.isPullback.lift_fst, Category.assoc])).choose_spec.1.2).paste_vert
              (liftEta0_val_isPullback J C T.pmc B.V)
            rw [Category.comp_id] at h2
            exact (T.pmc.classify_partial mD (qD ≫ B.V.act) hmD_cls).unique h1 h2
          let bLB : B.V.actObj ⟶ LB.actObj := LB.isPullback.lift B.V.actMor
            (B.V.actVal ≫ B.str.hom) (by rw [Category.assoc, B.str.hom_proj, B.V.isPullback.w])
          let Bact : Endofunctor.Coalgebra L := { V := B.V.actObj, str := bLB ≫ actStr }
          let cVal : Bact ⟶ B₀ :=
            { f := B.V.actVal
              h := by
                exact (Category.assoc bLB actStr _).trans ((congrArg _ hstr_val).trans
                  ((Category.assoc bLB _ _).symm.trans
                    ((congrArg (· ≫ _) (LB.isPullback.lift_snd _ _ _)).trans
                      (Category.assoc _ _ _)))) }
          let cAct : Bact ⟶ B₀ :=
            { f := B.V.act
              h := by
                exact (Category.assoc bLB actStr _).trans ((congrArg _ hstr_act).trans
                  ((Category.assoc bLB _ _).symm.trans
                    ((congrArg (· ≫ _) (B.str.hom_act bLB (LB.isPullback.lift_fst _ _ _)
                      (LB.isPullback.lift_snd _ _ _)).symm).trans
                      (Category.assoc _ _ _)))) }
          exact congrArg Endofunctor.Coalgebra.Hom.f
            (T.omegaBar_isTerminal.hom_ext (cVal ≫ m₀) (cAct ≫ m₀))
        let fHom : B.V ⟶ ωbar'.V := (homToPiStarEquiv J C B.V T.omegaBar.V).symm ⟨m₀.f, hinv⟩
        { f := fHom
          h := by
            apply (cancel_mono (αIso.app T.omegaBar.V).hom).mp
            apply (homToPiStarEquiv J C B.V (L.obj T.omegaBar.V)).injective
            ext1
            have hR : ((fHom ≫ ωbar'.str) ≫ (αIso.app T.omegaBar.V).hom).hom ≫ prod.snd =
                m₀.f ≫ T.omegaBar.str := by
              have he : (fHom ≫ ωbar'.str) ≫ (αIso.app T.omegaBar.V).hom =
                  fHom ≫ (piStar J C).map T.omegaBar.str := by
                exact (Category.assoc fHom _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
                  ((congrArg _ (αIso.app T.omegaBar.V).inv_hom_id).trans (Category.comp_id _))))
              rw [he]
              exact (Category.assoc fHom.hom _ _).trans
                ((congrArg _ (pmap_snd J (𝟙 C.obj) T.omegaBar.str)).trans
                  (prod.lift_snd_assoc _ _ _))
            have hL : ((B.str ≫ L'.map fHom) ≫ (αIso.app T.omegaBar.V).hom).hom ≫ prod.snd =
                (B.str.hom ≫ liftVal J C T.pmc B.V) ≫ L.map m₀.f := by
              have hα : ((αIso.app T.omegaBar.V).hom).hom ≫ prod.snd =
                  liftVal J C T.pmc ωbar'.V ≫ L.map prod.snd := prod.lift_snd _ _
              change B.str.hom ≫ (L'.map fHom).hom ≫
                ((αIso.app T.omegaBar.V).hom).hom ≫ prod.snd = _
              exact (congrArg (B.str.hom ≫ ·)
                ((congrArg ((L'.map fHom).hom ≫ ·) hα).trans
                  (((Category.assoc _ _ _).symm.trans
                    (congrArg (· ≫ _) (liftPMC_map_val J C T.pmc fHom))).trans
                    ((Category.assoc _ _ _).trans (congrArg _ ((L.map_comp _ _).symm.trans
                      (congrArg L.map (prod.lift_snd _ _)))))))).trans
                (Category.assoc _ _ _).symm
            exact hL.trans (m₀.h.trans hR.symm) })
      (fun B m => by
        apply Endofunctor.Coalgebra.Hom.ext
        apply (homToPiStarEquiv J C B.V T.omegaBar.V).injective
        ext1
        let B₀ : Endofunctor.Coalgebra L :=
          { V := B.V.carrier, str := B.str.hom ≫ liftVal J C T.pmc B.V }
        let m' : B₀ ⟶ T.omegaBar :=
          { f := m.f.hom ≫ prod.snd
            h := by
              have hm := congrArg
                (fun q => (q ≫ (αIso.app T.omegaBar.V).hom).hom ≫ prod.snd) m.h
              have hα : ((αIso.app T.omegaBar.V).hom).hom ≫ prod.snd =
                  liftVal J C T.pmc ωbar'.V ≫ L.map prod.snd := prod.lift_snd _ _
              have hL : ((B.str ≫ L'.map m.f) ≫ (αIso.app T.omegaBar.V).hom).hom ≫ prod.snd =
                  B₀.str ≫ L.map (m.f.hom ≫ prod.snd) := by
                change B.str.hom ≫ (L'.map m.f).hom ≫
                  ((αIso.app T.omegaBar.V).hom).hom ≫ prod.snd = _
                exact (congrArg (B.str.hom ≫ ·)
                  ((congrArg ((L'.map m.f).hom ≫ ·) hα).trans
                    (((Category.assoc _ _ _).symm.trans
                      (congrArg (· ≫ _) (liftPMC_map_val J C T.pmc m.f))).trans
                      ((Category.assoc _ _ _).trans
                        (congrArg _ (L.map_comp _ _).symm))))).trans
                  (Category.assoc _ _ _).symm
              have hR : ((m.f ≫ ωbar'.str) ≫ (αIso.app T.omegaBar.V).hom).hom ≫ prod.snd =
                  (m.f.hom ≫ prod.snd) ≫ T.omegaBar.str := by
                have he : (m.f ≫ ωbar'.str) ≫ (αIso.app T.omegaBar.V).hom =
                    m.f ≫ (piStar J C).map T.omegaBar.str := by
                  exact (Category.assoc m.f _ _).trans (congrArg _ ((Category.assoc _ _ _).trans
                    ((congrArg _ (αIso.app T.omegaBar.V).inv_hom_id).trans (Category.comp_id _))))
                rw [he]
                exact (Category.assoc m.f.hom _ _).trans
                  ((congrArg _ (pmap_snd J (𝟙 C.obj) T.omegaBar.str)).trans
                    (Category.assoc _ _ _).symm)
              rwa [hL, hR] at hm }
        have := congrArg Endofunctor.Coalgebra.Hom.f
          (T.omegaBar_isTerminal.hom_ext m' (T.omegaBar_isTerminal.from B₀))
        exact this.trans (prod.lift_snd _ _).symm)

private lemma liftIota_comm {D : Dominance (Sheaf J (Type u))} (P : PartialMapClassifier D)
    {A V : Sheaf J (Type u)} (sA : P.lift.obj A ⟶ A) (sV : V ⟶ P.lift.obj V) (ι : A ⟶ V)
    (hι : sA ≫ ι ≫ sV = P.lift.map ι) :
    (((liftPiStarIso J C P).app A).hom ≫ (piStar J C).map sA) ≫
      (piStar J C).map ι ≫ ((piStar J C).map sV ≫ ((liftPiStarIso J C P).app V).inv) =
      (liftPMC J C P).lift.map ((piStar J C).map ι) := by
  let α := liftPiStarIso J C P
  have h1 : (((α.app A).hom ≫ (piStar J C).map sA) ≫
      (piStar J C).map ι ≫ ((piStar J C).map sV ≫ (α.app V).inv)) =
      ((α.app A).hom ≫ ((piStar J C).map sA ≫ ((piStar J C).map ι ≫ (piStar J C).map sV))) ≫
        (α.app V).inv := by
    simp only [Category.assoc]
  have hM : (piStar J C).map sA ≫ ((piStar J C).map ι ≫ (piStar J C).map sV) =
      (piStar J C).map (P.lift.map ι) :=
    (congrArg _ ((piStar J C).map_comp ι sV).symm).trans
      (((piStar J C).map_comp sA (ι ≫ sV)).symm.trans (congrArg (piStar J C).map hι))
  have hnat : (α.app A).hom ≫ (piStar J C).map (P.lift.map ι) =
      (liftPMC J C P).lift.map ((piStar J C).map ι) ≫ (α.app V).hom :=
    (α.hom.naturality ι).symm
  exact h1.trans ((congrArg (fun r => ((α.app A).hom ≫ r) ≫ (α.app V).inv) hM).trans
    ((congrArg (· ≫ (α.app V).inv) hnat).trans
      ((Category.assoc _ _ _).trans
        ((congrArg _ (α.app V).hom_inv_id).trans (Category.comp_id _)))))

/-- Full SDT structure lifted from `Sheaf J (Type u)` to `InternalPresheaf C`. -/
noncomputable def liftSDTStructure (T : SDTStructure (Sheaf J (Type u))) : SDTStructure
  (InternalPresheaf C) := by
  let D' := liftDominance J C T.dom
  let P' := liftPMC J C T.pmc
  let L := T.pmc.lift
  let L' := P'.lift
  let αIso := liftPiStarIso J C T.pmc
  let init' := (piStar J C).obj T.init
  let hI' : IsInitial init' := piStar_isInitial J C T.isInitial
  -- Lambek's lemma: `T.omegaAlg.str` is an isomorphism
  let lambekInv : T.omegaAlg.a ⟶ L.obj T.omegaAlg.a :=
    (T.omegaAlg_isInitial.to ⟨L.obj T.omegaAlg.a, L.map T.omegaAlg.str⟩).f
  have hlambek1 : T.omegaAlg.str ≫ lambekInv = L.map (lambekInv ≫ T.omegaAlg.str) := by
    rw [L.map_comp]
    exact (T.omegaAlg_isInitial.to ⟨L.obj T.omegaAlg.a, L.map T.omegaAlg.str⟩).h.symm
  have hlambek_id : lambekInv ≫ T.omegaAlg.str = 𝟙 T.omegaAlg.a := by
    let m : T.omegaAlg ⟶ T.omegaAlg :=
      { f := lambekInv ≫ T.omegaAlg.str
        h := by rw [← hlambek1, Category.assoc] }
    exact congrArg Endofunctor.Algebra.Hom.f
      (T.omegaAlg_isInitial.hom_ext m (𝟙 T.omegaAlg))
  have hlambek_id2 : T.omegaAlg.str ≫ lambekInv = 𝟙 (L.obj T.omegaAlg.a) := by
    rw [hlambek1, hlambek_id, L.map_id]
  let ω' : Endofunctor.Algebra L' :=
    { a := (piStar J C).obj T.omegaAlg.a
      str := (αIso.app T.omegaAlg.a).hom ≫ (piStar J C).map T.omegaAlg.str }
  let ω'StrInv : ω'.a ⟶ L'.obj ω'.a :=
    (piStar J C).map lambekInv ≫ (αIso.app T.omegaAlg.a).inv
  have hω'StrInv : ω'StrInv ≫ ω'.str = 𝟙 ω'.a := by
    dsimp [ω', ω'StrInv]
    rw [Category.assoc, αIso.inv_hom_id_app_assoc, ← (piStar J C).map_comp, hlambek_id,
      (piStar J C).map_id]
  have hω'StrInv2 : ω'.str ≫ ω'StrInv = 𝟙 (L'.obj ω'.a) := by
    dsimp [ω', ω'StrInv]
    rw [Category.assoc, ← Category.assoc ((piStar J C).map T.omegaAlg.str),
      ← (piStar J C).map_comp, hlambek_id2, (piStar J C).map_id, Category.id_comp,
        αIso.hom_inv_id_app]; rfl
  have hincl : ∀ n : ℕ, iterLiftIncl L' hI' ω' n =
      (iterLiftPiStarIso J C T.pmc T.init n).hom ≫
        (piStar J C).map (iterLiftIncl L T.isInitial T.omegaAlg n) := by
    intro n
    induction n with
    | zero => exact hI'.hom_ext _ _
    | succ n ih =>
        change L'.map (iterLiftIncl L' hI' ω' n) ≫
            αIso.hom.app T.omegaAlg.a ≫ (piStar J C).map T.omegaAlg.str =
          (L'.map (iterLiftPiStarIso J C T.pmc T.init n).hom ≫
            αIso.hom.app (iterLiftObj T.pmc.lift T.init n)) ≫
            (piStar J C).map (L.map (iterLiftIncl L T.isInitial T.omegaAlg n) ≫ T.omegaAlg.str)
        rw [ih, L'.map_comp, Category.assoc, Category.assoc]
        refine congrArg (L'.map (iterLiftPiStarIso J C T.pmc T.init n).hom ≫ ·) ?_
        exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫
          _) (αIso.hom.naturality _)).trans ((Category.assoc _ _ _).trans
            (congrArg _ ((piStar J C).map_comp _ _).symm)))
  -- `ω'` is inductive (since `C.obj ⨯ -` and `C.mor ⨯ -` are left adjoints in `Sheaf J (Type u)`)
  have prod_ind : ∀ (B Y : Sheaf J (Type u)) (g : ∀ n : ℕ, B ⨯ iterLiftObj L T.init n ⟶ Y),
      (∀ n : ℕ, pmap J (𝟙 B) (iterLiftStep L T.isInitial n) ≫ g (n + 1) = g n) →
      ∃! u : B ⨯ T.omegaAlg.a ⟶ Y,
        ∀ n : ℕ, pmap J (𝟙 B) (iterLiftIncl L T.isInitial T.omegaAlg n) ≫ u = g n := by
    intro B Y g hg
    obtain ⟨u₀, hu₀, huniq⟩ := T.omegaAlg_inductive
      (fun n => MonoidalClosed.curry ((tensorProdIso J B _).hom ≫ g n))
      (fun n => MonoidalClosed.uncurry_injective (by
        rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
          MonoidalClosed.uncurry_curry, ← Category.assoc, tensorProdIso_whisker,
          Category.assoc, hg n]))
    refine ⟨(tensorProdIso J B _).inv ≫ MonoidalClosed.uncurry u₀, fun n => ?_, fun u hu => ?_⟩
    · apply (cancel_epi (tensorProdIso J B _).hom).mp
      rw [← Category.assoc, ← tensorProdIso_whisker, Category.assoc,
        Iso.hom_inv_id_assoc, ← MonoidalClosed.uncurry_natural_left, hu₀ n,
        MonoidalClosed.uncurry_curry]
    · apply (cancel_epi (tensorProdIso J B _).hom).mp
      rw [Iso.hom_inv_id_assoc]
      apply MonoidalClosed.curry_injective
      rw [MonoidalClosed.curry_uncurry]
      exact huniq (MonoidalClosed.curry ((tensorProdIso J B _).hom ≫ u))
        fun n => MonoidalClosed.uncurry_injective (by
          rw [MonoidalClosed.uncurry_natural_left, MonoidalClosed.uncurry_curry,
            MonoidalClosed.uncurry_curry, ← Category.assoc, tensorProdIso_whisker,
            Category.assoc, hu n])
  have hω'Ind : IsInductiveChain L' hI' ω' := by
    intro X f hf
    let g : ∀ n : ℕ, C.obj ⨯ iterLiftObj L T.init n ⟶ X.carrier := fun n =>
      ((iterLiftPiStarIso J C T.pmc T.init n).inv ≫ f n).hom
    have hg : ∀ n : ℕ, pmap J (𝟙 C.obj) (iterLiftStep L T.isInitial n) ≫ g (n + 1) = g n :=
      fun n => by
        have hst := iterLiftPiStarIso_step J C T.pmc T.isInitial hI' n
        have hst' : (piStar J C).map (iterLiftStep L T.isInitial n) ≫
            (iterLiftPiStarIso J C T.pmc T.init (n + 1)).inv =
            (iterLiftPiStarIso J C T.pmc T.init n).inv ≫ iterLiftStep L' hI' n := by
          rw [Iso.comp_inv_eq, Category.assoc, Iso.eq_inv_comp, hst]
        have h1 := congrArg (· ≫ f (n + 1)) hst'
        simp only [Category.assoc, hf n] at h1
        exact congrArg InternalPresheaf.Hom.hom h1
    obtain ⟨u₀, hu₀, huniq⟩ := prod_ind C.obj X.carrier g hg
    have hu_proj : u₀ ≫ X.proj = prod.fst :=
      (prod_ind C.obj C.obj (fun _ => prod.fst) (fun _ => by rw [pmap_fst,
                                                        Category.comp_id])).unique
        (fun n => by
          rw [← Category.assoc, hu₀ n]
          exact ((iterLiftPiStarIso J C T.pmc T.init n).inv ≫ f n).hom_proj)
        (fun _ => by rw [pmap_fst, Category.comp_id])
    have hu_hom : ∃ uHom : ω'.a ⟶ X, uHom.hom = u₀ :=
      ⟨{ hom := u₀
         hom_proj := hu_proj
         hom_act := fun qx hqm hqv => by
          refine (prod_ind C.mor X.carrier
            (fun n => pmap J C.src (iterLiftIncl L T.isInitial T.omegaAlg n) ≫ u₀)
            (fun n => by
              have : pmap J (𝟙 C.mor) (iterLiftStep L T.isInitial n) ≫
                  pmap J C.src (iterLiftIncl L T.isInitial T.omegaAlg (n + 1)) =
                  pmap J C.src (iterLiftStep L T.isInitial n ≫
                    iterLiftIncl L T.isInitial T.omegaAlg (n + 1)) := by
                      simp only [pmap_comp, Category.id_comp]
              rw [← Category.assoc, this]; clear this
              have hstep : iterLiftStep L T.isInitial n ≫
                  iterLiftIncl L T.isInitial T.omegaAlg (n + 1) =
                  iterLiftIncl L T.isInitial T.omegaAlg n := by
                induction n with
                | zero => exact T.isInitial.hom_ext _ _
                | succ m ihm =>
                    exact (Category.assoc (L.map (iterLiftStep L T.isInitial m)) _
                      T.omegaAlg.str).symm.trans (congrArg (· ≫
                        T.omegaAlg.str) ((L.map_comp (iterLiftStep L T.isInitial m) (iterLiftIncl L
                          T.isInitial T.omegaAlg (m + 1))).symm.trans (congrArg L.map ihm)))
              rw [hstep])).unique
            (fun n => by
              have : pmap J (𝟙 C.mor) (iterLiftIncl L T.isInitial T.omegaAlg n) ≫
                  pmap J C.src (𝟙 T.omegaAlg.a) =
                  pmap J C.src (iterLiftIncl L T.isInitial T.omegaAlg n) :=
                    (pmap_comp J (𝟙 C.mor) _ C.src (𝟙 T.omegaAlg.a)).trans
                                                (by rw [Category.id_comp, Category.comp_id])
              simpa [ω', piStar, ← Category.assoc] using congrArg (· ≫ u₀) this)
            (fun n => by
              let kn := (iterLiftPiStarIso J C T.pmc T.init n).inv ≫ f n
              let qn : C.mor ⨯ iterLiftObj L T.init n ⟶ X.actObj :=
                pmap J (𝟙 C.mor) (iterLiftIncl L T.isInitial T.omegaAlg n) ≫ qx
              have hact_n := kn.hom_act qn
                ((Category.assoc _ qx X.actMor).trans ((congrArg _ hqm).trans
                  ((pmap_fst J (𝟙 C.mor) _).trans (Category.comp_id _))))
                (by
                  have h1 : pmap J (𝟙 C.mor) (iterLiftIncl L T.isInitial T.omegaAlg n) ≫
                      pmap J C.tgt (𝟙 T.omegaAlg.a) =
                      pmap J C.tgt (𝟙 _) ≫
                        pmap J (𝟙 C.obj) (iterLiftIncl L T.isInitial T.omegaAlg n) := by
                    simp only [pmap_comp, Category.id_comp, Category.comp_id]
                  exact ((Category.assoc _ qx X.actVal).trans ((congrArg _ hqv).trans
                    ((Category.assoc _ _ u₀).symm.trans ((congrArg (· ≫ u₀) h1).trans
                      ((Category.assoc _ _ u₀).trans (congrArg _ (hu₀ n))))))))
              have h2 : pmap J C.src (iterLiftIncl L T.isInitial T.omegaAlg n) =
                  pmap J C.src (𝟙 _) ≫
                    pmap J (𝟙 C.obj) (iterLiftIncl L T.isInitial T.omegaAlg n) := by
                simp only [pmap_comp, Category.id_comp, Category.comp_id]
              exact ((Category.assoc _ qx X.act).symm.trans (hact_n.symm.trans
                ((congrArg _ (hu₀ n).symm).trans ((Category.assoc _ _ u₀).symm.trans
                  (congrArg (· ≫ u₀) h2.symm)))))) }, rfl⟩
    rcases hu_hom with ⟨uHom, huHom⟩
    refine ⟨uHom, fun n => InternalPresheafHom_ext ?_, fun v hv => InternalPresheafHom_ext ?_⟩
    · have := congrArg ((iterLiftPiStarIso J C T.pmc T.init n).hom.hom ≫ ·) (hu₀ n)
      have h1 : (iterLiftIncl L' hI' ω' n).hom =
          (iterLiftPiStarIso J C T.pmc T.init n).hom.hom ≫
            pmap J (𝟙 C.obj) (iterLiftIncl L T.isInitial T.omegaAlg n) :=
        congrArg InternalPresheaf.Hom.hom (hincl n)
      have h2 : (iterLiftPiStarIso J C T.pmc T.init n).hom.hom ≫ g n = (f n).hom := by
        dsimp [g]
        change ((iterLiftPiStarIso J C T.pmc T.init n).hom ≫
          (iterLiftPiStarIso J C T.pmc T.init n).inv ≫ f n).hom = (f n).hom
        rw [Iso.hom_inv_id_assoc]
      rw [h2] at this
      change (iterLiftIncl L' hI' ω' n).hom ≫ uHom.hom = (f n).hom
      rw [← this, huHom, h1]; exact Category.assoc _ _ _
    · rw [huHom]
      refine huniq v.hom fun n => ?_
      have := congrArg ((iterLiftPiStarIso J C T.pmc T.init n).inv ≫ ·) (hv n)
      rw [hincl n, Category.assoc, Iso.inv_hom_id_assoc] at this
      exact congrArg InternalPresheaf.Hom.hom this
  -- Initiality of `ω'` from `hω'Ind` + `ω'StrInv`
  have step_incl : ∀ (B : Endofunctor.Algebra L') (n : ℕ),
      iterLiftStep L' hI' n ≫ iterLiftIncl L' hI' B (n + 1) = iterLiftIncl L' hI' B n := by
    intro B n
    induction n with
    | zero => exact hI'.hom_ext _ _
    | succ m ihm =>
        dsimp [iterLiftStep, iterLiftIncl]
        exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫
          B.str) ((L'.map_comp _ _).symm.trans (congrArg L'.map ihm)))
  have hω'Init : IsInitial ω' :=
    IsInitial.ofUniqueHom
      (fun B =>
        let u := (hω'Ind (iterLiftIncl L' hI' B) (step_incl B)).choose
        have hu : ∀ n, iterLiftIncl L' hI' ω' n ≫ u = iterLiftIncl L' hI' B n :=
          (hω'Ind (iterLiftIncl L' hI' B) (step_incl B)).choose_spec.1
        { f := u
          h := by
            have h1 : ω'StrInv ≫ L'.map u ≫ B.str = u :=
              (hω'Ind (iterLiftIncl L' hI' B) (step_incl B)).unique
                (fun n => by
                  have hinc : iterLiftIncl L' hI' ω' n ≫ ω'StrInv =
                      iterLiftStep L' hI' n ≫ L'.map (iterLiftIncl L' hI' ω' n) :=
                    (congrArg (· ≫ ω'StrInv) (step_incl ω' n).symm).trans
                      ((Category.assoc (iterLiftStep L' hI' n) _ ω'StrInv).trans
                        (congrArg (iterLiftStep L' hI' n ≫ ·)
                          ((Category.assoc _ ω'.str ω'StrInv).trans
                            ((congrArg _ hω'StrInv2).trans (Category.comp_id _)))))
                  have hmu : L'.map (iterLiftIncl L' hI' ω' n) ≫ (L'.map u ≫ B.str) =
                      iterLiftIncl L' hI' B (n + 1) :=
                    (Category.assoc _ _ B.str).symm.trans
                      (congrArg (· ≫
                        B.str) ((L'.map_comp _ u).symm.trans (congrArg L'.map (hu n))))
                  exact (congrArg (· ≫ (L'.map u ≫ B.str)) hinc).trans
                    ((Category.assoc _ _ _).trans ((congrArg _ hmu).trans (step_incl B n))))
                hu
            have := congrArg (ω'.str ≫ ·) h1
            rwa [← Category.assoc, hω'StrInv2, Category.id_comp] at this })
      (fun B m => Endofunctor.Algebra.Hom.ext
        ((hω'Ind (iterLiftIncl L' hI' B) (step_incl B)).unique
          (fun n => by
            induction n with
            | zero => exact hI'.hom_ext _ _
            | succ k ihk =>
                exact (Category.assoc (L'.map _) ω'.str m.f).trans ((congrArg _ m.h.symm).trans
                  ((Category.assoc _ _ B.str).symm.trans (congrArg (· ≫
                    B.str) ((L'.map_comp _ _).symm.trans (congrArg L'.map ihk))))))
          (hω'Ind (iterLiftIncl L' hI' B) (step_incl B)).choose_spec.1))
  let ωbar' : Endofunctor.Coalgebra L' :=
    { V := (piStar J C).obj T.omegaBar.V
      str := (piStar J C).map T.omegaBar.str ≫ (αIso.app T.omegaBar.V).inv }
  have hωbar'Term : IsTerminal ωbar' := liftOmegaBarIsTerminal J C T
  exact
    { dom := D'
      hasFiniteJoins := liftDominance_hasFiniteJoins J C T.hasFiniteJoins
      phoa := liftDominance_phoa J C T.phoa
      pmc := P'
      init := init'
      isInitial := hI'
      omegaAlg := ω'
      omegaAlg_isInitial := hω'Init
      omegaAlg_inductive := hω'Ind
      omegaBar := ωbar'
      omegaBar_isTerminal := hωbar'Term
      iota := (piStar J C).map T.iota
      iota_comm := liftIota_comm J C T.pmc T.omegaAlg.str T.omegaBar.str T.iota T.iota_comm
      sig_complete := liftInternallyComplete J C T.sig_complete
      sig_predomain := isInternallyComplete_of_iso (αIso.app T.dom.sig).symm
        (liftInternallyComplete J C T.sig_predomain) }

end LiftSDTComplete

end Mo393246

/-- Every internal presheaf category on an internal category in a Grothendieck SDT-topos is again a
Grothendieck SDT-topos. -/
theorem OMA.solution : type_of% @OMA.S_mo_393246.main := by
  rintro E _ ⟨⟨S, _, J, ⟨eqv⟩⟩, ⟨sdt⟩⟩ C
  let C₀ := Mo393246.mapInternalCategory eqv C
  let eP := Mo393246.internalPresheafEquiv eqv C
  refine ⟨⟨Mo393246.GrothSite J C₀, inferInstance, Mo393246.grothTopology J C₀,
      ⟨eP.trans (Mo393246.internalPresheafEquivGrothSheaf J C₀)⟩⟩,
    ⟨Mo393246.mapSDTStructure eP.symm
      (Mo393246.liftSDTStructure J C₀ (Mo393246.mapSDTStructure eqv sdt))⟩⟩
