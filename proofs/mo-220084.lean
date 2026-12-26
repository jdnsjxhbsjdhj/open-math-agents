import OMAStatements.S_mo_220084
import Mathlib.AlgebraicTopology.Quasicategory.Basic
import Mathlib.AlgebraicTopology.Quasicategory.TwoTruncated
import Mathlib.AlgebraicTopology.SimplicialSet.CoherentIso
import Mathlib.AlgebraicTopology.SimplicialSet.Nerve
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.CategoryTheory.SmallObject.Basic
import Mathlib.CategoryTheory.SmallObject.TransfiniteIteration
import Mathlib.Order.SuccPred.InitialSeg
import Mathlib.SetTheory.Cardinal.Aleph
import Mathlib.SetTheory.Cardinal.Regular
import Mathlib.Tactic.FinCases

universe u

namespace OMA.Mo220084

open CategoryTheory Simplicial SSet Limits Opposite MorphismProperty
open HomotopicalAlgebra SmallObject OMA.S_mo_220084

lemma markedHom_ext {X Y : MarkedSSet.{u}} {f g : X ⟶ Y} (h : f.hom = g.hom) : f = g := by
  rcases f with ⟨fh, fm⟩
  rcases g with ⟨gh, gm⟩
  cases h
  rfl

def forgetMarking : MarkedSSet.{u} ⥤ SSet.{u} where
  obj X := X.carrier
  map f := f.hom
  map_id _ := rfl
  map_comp _ _ := rfl

noncomputable def markedColimit {J : Type u} [SmallCategory J] (F : J ⥤ MarkedSSet.{u}) :
    MarkedSSet.{u} where
  carrier := colimit (F ⋙ forgetMarking)
  marked :=
    Set.range ((colimit (F ⋙ forgetMarking)).σ 0) ∪
      { e | ∃ (j : J) (e₀ : (F.obj j).carrier _⦋1⦌),
          e₀ ∈ (F.obj j).marked ∧
            (colimit.ι (F ⋙ forgetMarking) j).app (op ⦋1⦌) e₀ = e }
  deg_mem x := Or.inl ⟨x, rfl⟩

noncomputable def markedColimitCocone {J : Type u} [SmallCategory J] (F : J ⥤ MarkedSSet.{u}) :
    Cocone F where
  pt := markedColimit F
  ι :=
    { app := fun j =>
        { hom := colimit.ι (F ⋙ forgetMarking) j
          map_marked := fun e he => Or.inr ⟨j, e, he, rfl⟩ }
      naturality := fun _ _ φ => markedHom_ext (colimit.w (F ⋙ forgetMarking) φ) }

noncomputable def markedColimitIsColimit {J : Type u} [SmallCategory J]
    (F : J ⥤ MarkedSSet.{u}) : IsColimit (markedColimitCocone F) where
  desc s :=
    { hom := colimit.desc (F ⋙ forgetMarking) (forgetMarking.mapCocone s)
      map_marked := by
        rintro e (⟨x, rfl⟩ | ⟨j, e₀, he₀, rfl⟩)
        · have hnat :
            (colimit.desc (F ⋙ forgetMarking) (forgetMarking.mapCocone s)).app (op ⦋1⦌)
                ((colimit (F ⋙ forgetMarking)).σ 0 x) =
              s.pt.carrier.σ 0
                ((colimit.desc (F ⋙ forgetMarking) (forgetMarking.mapCocone s)).app (op ⦋0⦌) x) :=
            ConcreteCategory.congr_hom
              ((colimit.desc (F ⋙ forgetMarking) (forgetMarking.mapCocone s)).naturality
                (SimplexCategory.σ (n := 0) 0).op) x
          exact hnat.symm ▸ s.pt.deg_mem _
        · have hfac :
            (colimit.desc (F ⋙ forgetMarking) (forgetMarking.mapCocone s)).app (op ⦋1⦌)
                ((colimit.ι (F ⋙ forgetMarking) j).app (op ⦋1⦌) e₀) =
              (s.ι.app j).hom.app (op ⦋1⦌) e₀ :=
            ConcreteCategory.congr_hom
              (NatTrans.congr_app
                (colimit.ι_desc (forgetMarking.mapCocone s) j) (op ⦋1⦌)) e₀
          exact hfac.symm ▸ (s.ι.app j).map_marked he₀ }
  fac s j := markedHom_ext (colimit.ι_desc (forgetMarking.mapCocone s) j)
  uniq s m hm :=
    markedHom_ext
      (colimit.hom_ext fun j =>
        (congr_arg MarkedHom.hom (hm j)).trans
          (colimit.ι_desc (forgetMarking.mapCocone s) j).symm)

noncomputable instance instHasColimitsMarkedSSet : HasColimitsOfSize.{u, u} MarkedSSet.{u} where
  has_colimits_of_shape _ _ :=
    { has_colimit := fun F => ⟨⟨⟨markedColimitCocone F, markedColimitIsColimit F⟩⟩⟩ }

noncomputable instance instPreservesColimitsForgetMarking :
    PreservesColimitsOfSize.{u, u} forgetMarking.{u} where
  preservesColimitsOfShape :=
    { preservesColimit := fun {F} =>
        preservesColimit_of_preserves_colimit_cocone (markedColimitIsColimit F)
          (colimit.isColimit (F ⋙ forgetMarking)) }

lemma isWeaklySaturated_respectsIso {W : MorphismProperty MarkedSSet.{u}}
    (hW : IsWeaklySaturated W) : W.RespectsIso := by
  have : W.IsStableUnderRetracts := hW.2.2.2
  exact inferInstance

section CoproductFromTransfinite

open Classical in
lemma isWeaklySaturated_coproducts {W : MorphismProperty MarkedSSet.{u}}
    (hW : IsWeaklySaturated W) : W.IsStableUnderCoproducts.{u} := by
  have : W.RespectsIso := isWeaklySaturated_respectsIso hW
  have : W.IsStableUnderCobaseChange := hW.2.1
  have : W.IsStableUnderTransfiniteComposition.{u} := hW.2.2.1
  refine ⟨fun J => IsStableUnderCoproductsOfShape.mk W J ?_⟩
  intro X₁ X₂ _ _ f hf
  by_cases hJ : Nonempty J
  · let _ : LinearOrder J := linearOrderOfSTO (WellOrderingRel (α := J))
    have hwf : WellFounded ((· < ·) : J → J → Prop) :=
      IsWellFounded.wf (r := WellOrderingRel (α := J))
    let _ : WellFoundedLT J := ⟨hwf⟩
    let _ : SuccOrder J := SuccOrder.ofLinearWellFoundedLT J
    let _ : OrderBot J :=
      { bot := hwf.min Set.univ ⟨hJ.some, Set.mem_univ _⟩
        bot_le := fun a => not_lt.mp (hwf.not_lt_min Set.univ (Set.mem_univ a)) }
    let objFam : WithTop J → J → MarkedSSet.{u} := fun a i =>
      if (i : WithTop J) < a then X₂ i else X₁ i
    let stepMap : {a b : WithTop J} → a ≤ b → (i : J) → (objFam a i ⟶ objFam b i) :=
      fun {a b} hab i =>
        if hia : (i : WithTop J) < a then
          eqToHom (if_pos hia) ≫ eqToHom (if_pos (lt_of_lt_of_le hia hab)).symm
        else if hib : (i : WithTop J) < b then
          eqToHom (if_neg hia) ≫ f i ≫ eqToHom (if_pos hib).symm
        else
          eqToHom (if_neg hia) ≫ eqToHom (if_neg hib).symm
    have stepMap_id : ∀ (a : WithTop J) (i : J), stepMap (le_refl a) i = 𝟙 (objFam a i) := by
      intro a i; dsimp only [stepMap]
      by_cases h : (i : WithTop J) < a <;> simp [h]
    have stepMap_comp : ∀ {a b c : WithTop J} (hab : a ≤ b) (hbc : b ≤ c) (i : J),
        stepMap hab i ≫ stepMap hbc i = stepMap (le_trans hab hbc) i := by
      intro a b c hab hbc i; dsimp only [stepMap]
      by_cases ha : (i : WithTop J) < a
      · have hb : (i : WithTop J) < b := lt_of_lt_of_le ha hab
        have hc : (i : WithTop J) < c := lt_of_lt_of_le hb hbc
        rw [dif_pos ha, dif_pos hb, dif_pos ha]; simp
      · by_cases hb : (i : WithTop J) < b
        · have hc : (i : WithTop J) < c := lt_of_lt_of_le hb hbc
          simp [ha, hb, hc]
        · by_cases hc : (i : WithTop J) < c <;> simp [ha, hb, hc]
    let F : WithTop J ⥤ MarkedSSet.{u} :=
      { obj := fun a => ∐ (objFam a)
        map := fun φ => Limits.Sigma.map (stepMap (leOfHom φ))
        map_id := fun a => Sigma.hom_ext _ _ fun i => by
          rw [Sigma.ι_map, stepMap_id, Category.id_comp, Category.comp_id]
        map_comp := fun φ ψ => Sigma.hom_ext _ _ fun i => by
          rw [Sigma.ι_map, Sigma.ι_map_assoc, Sigma.ι_map, ← Category.assoc,
            stepMap_comp (leOfHom φ) (leOfHom ψ)] }
    have hcont : F.IsWellOrderContinuous :=
      { nonempty_isColimit := fun a ha => ⟨by
          let sub := Set.Iio a
          let G : sub ⥤ MarkedSSet.{u} := (Set.principalSegIio a).monotone.functor ⋙ F
          let c : Cocone G :=
            { pt := F.obj a
              ι :=
                { app := fun b => F.map (homOfLE b.2.le)
                  naturality := fun b₁ b₂ φ => by
                    have hcomp : F.map (homOfLE (leOfHom φ)) ≫ F.map (homOfLE b₂.2.le) =
                        F.map (homOfLE b₁.2.le) := by
                      rw [← F.map_comp]
                    exact hcomp.trans (Category.comp_id _).symm } }
          have hreach : ∀ i : J, (i : WithTop J) < a →
              ∃ b : sub, (i : WithTop J) < b.1 := by
            intro i hia
            have hlt : Order.succ (i : WithTop J) < a := ha.succ_lt hia
            exact ⟨⟨Order.succ (i : WithTop J), hlt⟩, Order.lt_succ_of_not_isMax (by simp)⟩
          have hbot_lt : (⊥ : WithTop J) < a :=
            lt_of_le_of_ne bot_le (fun h => ha.ne_bot h.symm)
          let b0 : sub := ⟨⊥, hbot_lt⟩
          refine
            { desc := fun s => Sigma.desc fun i =>
                if hia : (i : WithTop J) < a then
                  let b := (hreach i hia).choose
                  eqToHom (if_pos hia) ≫ eqToHom (if_pos (hreach i hia).choose_spec).symm ≫
                    Sigma.ι (objFam b.1) i ≫ s.ι.app b
                else
                  eqToHom (if_neg hia) ≫
                    eqToHom (if_neg (fun h : (i : WithTop J) < b0.1 =>
                      hia (lt_trans h b0.2))).symm ≫
                    Sigma.ι (objFam b0.1) i ≫ s.ι.app b0
              fac := fun s b => Sigma.hom_ext _ _ fun i => by
                have hble : b.1 ≤ a := le_of_lt b.2
                let d0 : F.obj a ⟶ s.pt := Sigma.desc (f := objFam a) (fun (j : J) =>
                  if hja : (j : WithTop J) < a then
                    eqToHom (if_pos hja) ≫ eqToHom (if_pos (hreach j hja).choose_spec).symm ≫
                      Sigma.ι (objFam (hreach j hja).choose.1) j ≫ s.ι.app (hreach j hja).choose
                  else
                    eqToHom (if_neg hja) ≫
                      eqToHom (if_neg (fun h : (j : WithTop J) < b0.1 => hja (lt_trans h
                        b0.2))).symm ≫
                      Sigma.ι (objFam b0.1) j ≫ s.ι.app b0)
                have h1 : Sigma.ι (objFam b.1) i ≫ Limits.Sigma.map (stepMap hble) ≫ d0 =
                    stepMap hble i ≫ Sigma.ι (objFam a) i ≫ d0 := Sigma.ι_map_assoc _ _ _
                change Sigma.ι (objFam b.1) i ≫ Limits.Sigma.map (stepMap hble) ≫ d0 = _
                rw [h1, Sigma.ι_desc]
                by_cases hib : (i : WithTop J) < b.1
                · have hia : (i : WithTop J) < a := lt_trans hib b.2
                  rw [dif_pos hia]
                  let b' := (hreach i hia).choose
                  have hib' : (i : WithTop J) < b'.1 := (hreach i hia).choose_spec
                  have hstep : stepMap b.2.le i ≫ eqToHom (if_pos hia) = eqToHom (if_pos hib) := by
                    simp [stepMap, hib]
                  rw [← Category.assoc (stepMap b.2.le i), hstep]
                  rcases le_total b b' with hbb' | hb'b
                  · have hbb1 : b.1 ≤ b'.1 := hbb'
                    have h1 : stepMap hbb1 i ≫ Sigma.ι (objFam b'.1) i ≫ s.ι.app b' =
                        Sigma.ι (objFam b.1) i ≫ s.ι.app b :=
                      (Sigma.ι_map_assoc (stepMap hbb1) i (s.ι.app b')).symm.trans
                        (Sigma.ι (objFam b.1) i ≫= s.w (homOfLE hbb'))
                    have hs : stepMap hbb1 i = eqToHom (if_pos hib) ≫ eqToHom (if_pos hib').symm :=
                      dif_pos hib
                    rw [hs, Category.assoc] at h1; exact h1
                  · have hb'b1 : b'.1 ≤ b.1 := hb'b
                    have h1 : stepMap hb'b1 i ≫ Sigma.ι (objFam b.1) i ≫ s.ι.app b =
                        Sigma.ι (objFam b'.1) i ≫ s.ι.app b' :=
                      (Sigma.ι_map_assoc (stepMap hb'b1) i (s.ι.app b)).symm.trans
                        (Sigma.ι (objFam b'.1) i ≫= s.w (homOfLE hb'b))
                    have hs : stepMap hb'b1 i = eqToHom (if_pos hib') ≫ eqToHom (if_pos hib).symm :=
                      dif_pos hib'
                    rw [← h1, hs]; simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
                      Category.id_comp]; rfl
                · by_cases hia : (i : WithTop J) < a
                  · rw [dif_pos hia]
                    let b' := (hreach i hia).choose
                    have hib' : (i : WithTop J) < b'.1 := (hreach i hia).choose_spec
                    have hbb' : b ≤ b' :=
                      le_of_lt (lt_of_not_ge fun h => hib (lt_of_lt_of_le hib' h))
                    have hbb1 : b.1 ≤ b'.1 := hbb'
                    have h1 : stepMap hbb1 i ≫ Sigma.ι (objFam b'.1) i ≫ s.ι.app b' =
                        Sigma.ι (objFam b.1) i ≫ s.ι.app b :=
                      (Sigma.ι_map_assoc (stepMap hbb1) i (s.ι.app b')).symm.trans
                        (Sigma.ι (objFam b.1) i ≫= s.w (homOfLE hbb'))
                    have hs : stepMap hbb1 i =
                        eqToHom (if_neg hib) ≫ f i ≫ eqToHom (if_pos hib').symm := by
                      simp [stepMap, hib, hib']
                    have hs2 : stepMap hble i =
                        eqToHom (if_neg hib) ≫ f i ≫ eqToHom (if_pos hia).symm := by
                      simp [stepMap, hib, hia]
                    rw [hs2]
                    rw [hs] at h1
                    simp only [Category.assoc, eqToHom_trans_assoc] at h1 ⊢
                    exact h1
                  · rw [dif_neg hia]
                    have hb0b : b0 ≤ b := Subtype.mk_le_mk.mpr bot_le
                    have hb0b1 : b0.1 ≤ b.1 := hb0b
                    have hib0 : ¬ (i : WithTop J) < b0.1 := fun h => hia (lt_trans h b0.2)
                    have h1 : stepMap hb0b1 i ≫ Sigma.ι (objFam b.1) i ≫ s.ι.app b =
                        Sigma.ι (objFam b0.1) i ≫ s.ι.app b0 :=
                      (Sigma.ι_map_assoc (stepMap hb0b1) i (s.ι.app b)).symm.trans
                        (Sigma.ι (objFam b0.1) i ≫= s.w (homOfLE hb0b))
                    have hs : stepMap hb0b1 i =
                        eqToHom (if_neg hib0) ≫ eqToHom (if_neg hib).symm := by
                      simp [stepMap, hib0, hib]
                    have hs2 : stepMap hble i =
                        eqToHom (if_neg hib) ≫ eqToHom (if_neg hia).symm := by
                      simp [stepMap, hib, hia]
                    rw [← h1, hs, hs2]
                    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl,
                      Category.id_comp]; rfl
              uniq := fun s m hm => Sigma.hom_ext _ _ fun i => by
                simp only [Sigma.ι_desc]
                by_cases hia : (i : WithTop J) < a
                · rw [dif_pos hia]
                  let b := (hreach i hia).choose
                  have hib : (i : WithTop J) < b.1 := (hreach i hia).choose_spec
                  rw [← hm b]
                  have hble : b.1 ≤ a := le_of_lt b.2
                  have h1 : Sigma.ι (objFam b.1) i ≫ Limits.Sigma.map (stepMap hble) ≫ m =
                      stepMap hble i ≫ Sigma.ι (objFam a) i ≫ m := Sigma.ι_map_assoc _ _ _
                  change Sigma.ι (objFam a) i ≫ m =
                    _ ≫ _ ≫ (Sigma.ι (objFam b.1) i ≫ Limits.Sigma.map (stepMap hble) ≫ m)
                  rw [h1]
                  have hs : stepMap hble i = eqToHom (if_pos hib) ≫ eqToHom (if_pos hia).symm :=
                    dif_pos hib
                  let e1 : objFam a i ⟶ X₂ i := eqToHom (if_pos hia)
                  let e2 : X₂ i ⟶ objFam b.1 i := eqToHom (if_pos hib).symm
                  have hc : e1 ≫ e2 ≫ stepMap hble i = 𝟙 (objFam a i) := by
                    dsimp [e1, e2]; rw [hs]; simp
                  have hassoc : e1 ≫ e2 ≫ stepMap hble i ≫ Sigma.ι (objFam a) i ≫ m =
                      (e1 ≫ e2 ≫ stepMap hble i) ≫ (Sigma.ι (objFam a) i ≫ m) := by
                    simp only [Category.assoc]
                  exact (hassoc.trans ((congr_arg (· ≫ (Sigma.ι (objFam a) i ≫ m)) hc).trans
                    (Category.id_comp _))).symm
                · rw [dif_neg hia]
                  have hib0 : ¬ (i : WithTop J) < b0.1 := fun h => hia (lt_trans h b0.2)
                  rw [← hm b0]
                  have hble : b0.1 ≤ a := le_of_lt b0.2
                  have h1 : Sigma.ι (objFam b0.1) i ≫ Limits.Sigma.map (stepMap hble) ≫ m =
                      stepMap hble i ≫ Sigma.ι (objFam a) i ≫ m := Sigma.ι_map_assoc _ _ _
                  change Sigma.ι (objFam a) i ≫ m =
                    _ ≫ _ ≫ (Sigma.ι (objFam b0.1) i ≫ Limits.Sigma.map (stepMap hble) ≫ m)
                  rw [h1]
                  have hs : stepMap hble i =
                      eqToHom (if_neg hib0) ≫ eqToHom (if_neg hia).symm := by
                    simp [stepMap, hib0, hia]
                  let e1 : objFam a i ⟶ X₁ i := eqToHom (if_neg hia)
                  let e2 : X₁ i ⟶ objFam b0.1 i := eqToHom (if_neg hib0).symm
                  have hc : e1 ≫ e2 ≫ stepMap hble i = 𝟙 (objFam a i) := by
                    dsimp [e1, e2]; rw [hs]; simp
                  have hassoc : e1 ≫ e2 ≫ stepMap hble i ≫ Sigma.ι (objFam a) i ≫ m =
                      (e1 ≫ e2 ≫ stepMap hble i) ≫ (Sigma.ι (objFam a) i ≫ m) := by
                    simp only [Category.assoc]
                  exact (hassoc.trans ((congr_arg (· ≫ (Sigma.ι (objFam a) i ≫ m)) hc).trans
                    (Category.id_comp _))).symm }⟩ }
    have hsucc : ∀ (a : WithTop J) (ha : ¬ IsMax a),
        W (F.map (homOfLE (Order.le_succ a))) := by
      intro a ha
      cases a with
      | top => exact (ha isMax_top).elim
      | coe j =>
        have hlt_succ : ∀ i : J, (i : WithTop J) < Order.succ (j : WithTop J) ↔ i ≤ j := by
          intro i
          constructor
          · intro h; exact WithTop.coe_le_coe.mp (Order.le_of_lt_succ h)
          · intro h;
              exact Order.lt_succ_iff_of_not_isMax (by simp) |>.mpr (WithTop.coe_le_coe.mpr h)
        have hjj : ¬ (j : WithTop J) < (j : WithTop J) := lt_irrefl _
        have hjj' : (j : WithTop J) < Order.succ (j : WithTop J) := (hlt_succ j).mpr le_rfl
        let topM : X₁ j ⟶ F.obj (j : WithTop J) :=
          eqToHom (if_neg hjj).symm ≫ Sigma.ι (objFam (j : WithTop J)) j
        let botM : X₂ j ⟶ F.obj (Order.succ (j : WithTop J)) :=
          eqToHom (if_pos hjj').symm ≫ Sigma.ι (objFam (Order.succ (j : WithTop J))) j
        have hsq : CommSq topM (f j) (F.map (homOfLE (Order.le_succ (j : WithTop J)))) botM :=
          ⟨by simp [topM, botM, F, stepMap, hjj']⟩
        have hpo : IsPushout topM (f j)
            (F.map (homOfLE (Order.le_succ (j : WithTop J)))) botM := by
          refine IsPushout.of_isColimit' hsq ?_
          refine PushoutCocone.IsColimit.mk _
            (fun s => Sigma.desc fun i =>
              if hij : i = j then
                eqToHom (by subst hij; rfl) ≫ eqToHom (if_pos hjj') ≫ s.inr
              else if hlt : (i : WithTop J) < (j : WithTop J) then
                have hlt' : (i : WithTop J) < Order.succ (j : WithTop J) :=
                  lt_of_lt_of_le hlt (Order.le_succ _)
                eqToHom (if_pos hlt') ≫ eqToHom (if_pos hlt).symm ≫
                  Sigma.ι (objFam (j : WithTop J)) i ≫ s.inl
              else
                have hlt' : ¬ (i : WithTop J) < Order.succ (j : WithTop J) := fun h =>
                  hij (le_antisymm ((hlt_succ i).mp h)
                    (le_of_not_gt fun h' => hlt (WithTop.coe_lt_coe.mpr h')))
                eqToHom (if_neg hlt') ≫ eqToHom (if_neg hlt).symm ≫
                  Sigma.ι (objFam (j : WithTop J)) i ≫ s.inl)
            (fun s => Sigma.hom_ext _ _ fun i => by
              dsimp only [F]; rw [Sigma.ι_map_assoc, Sigma.ι_desc]
              by_cases hij : i = j
              · subst hij
                have hc := s.condition
                simp only [topM, Category.assoc] at hc
                simp [stepMap, ← hc]
              · simp only [dif_neg hij]
                by_cases hlt : (i : WithTop J) < (j : WithTop J)
                · have hlt' : (i : WithTop J) < Order.succ (j : WithTop J) :=
                    lt_of_lt_of_le hlt (Order.le_succ _)
                  simp [stepMap, hlt]
                · have hlt' : ¬ (i : WithTop J) < Order.succ (j : WithTop J) := fun h =>
                    hij (le_antisymm ((hlt_succ i).mp h)
                      (le_of_not_gt fun h' => hlt (WithTop.coe_lt_coe.mpr h')))
                  simp [stepMap, hlt, hlt'])
            (fun s => by dsimp [botM]; simp)
            (fun s m hml hmr => Sigma.hom_ext _ _ fun i => by
              simp only [Sigma.ι_desc]
              by_cases hij : i = j
              · subst hij; simp [← hmr, botM]
              · simp only [dif_neg hij]
                by_cases hlt : (i : WithTop J) < (j : WithTop J)
                · have hlt' : (i : WithTop J) < Order.succ (j : WithTop J) :=
                    lt_of_lt_of_le hlt (Order.le_succ _)
                  rw [← hml]; dsimp [F]; rw [Sigma.ι_map_assoc]; simp [stepMap, hlt]
                · have hlt' : ¬ (i : WithTop J) < Order.succ (j : WithTop J) := fun h =>
                    hij (le_antisymm ((hlt_succ i).mp h)
                      (le_of_not_gt fun h' => hlt (WithTop.coe_lt_coe.mpr h')))
                  rw [← hml]; dsimp [F]; rw [Sigma.ι_map_assoc]; simp [stepMap, hlt, hlt'])
        exact W.of_isPushout hpo (hf j)
    let cTop : Cocone F :=
      { pt := F.obj ⊤
        ι :=
          { app := fun a => F.map (homOfLE le_top)
            naturality := fun a b φ => by
              have hcomp : F.map φ ≫ F.map (homOfLE le_top) = F.map (homOfLE le_top) := by
                rw [← F.map_comp]
              exact hcomp.trans (Category.comp_id _).symm } }
    have hcTop : IsColimit cTop :=
      { desc := fun s => s.ι.app ⊤
        fac := fun s a => s.w (homOfLE le_top)
        uniq := fun s m hm => by have h1 : cTop.ι.app ⊤ = 𝟙 _ := F.map_id ⊤; simpa [h1] using hm ⊤ }
    have hbot_eq : (⊥ : WithTop J) = ((⊥ : J) : WithTop J) := rfl
    have hno_bot : ∀ i : J, ¬ (i : WithTop J) < (⊥ : WithTop J) := fun i h =>
      not_lt_bot (WithTop.coe_lt_coe.mp (hbot_eq ▸ h))
    have hall_top : ∀ i : J, (i : WithTop J) < (⊤ : WithTop J) := fun i => WithTop.coe_lt_top i
    let eBot : F.obj ⊥ ≅ ∐ X₁ :=
      Sigma.mapIso fun i => eqToIso (if_neg (hno_bot i))
    let eTop : F.obj ⊤ ≅ ∐ X₂ :=
      Sigma.mapIso fun i => eqToIso (if_pos (hall_top i))
    let tc : W.TransfiniteCompositionOfShape (WithTop J)
        (F.map (homOfLE (bot_le : (⊥ : WithTop J) ≤ ⊤))) :=
      { F := F
        isoBot := Iso.refl _
        incl := cTop.ι
        isColimit := hcTop
        fac := Category.id_comp _
        map_mem := hsucc }
    have hWmap : W (F.map (homOfLE (bot_le : (⊥ : WithTop J) ≤ ⊤))) := by
      have := hW.2.2.1.isStableUnderTransfiniteCompositionOfShape (WithTop J)
      exact W.transfiniteCompositionsOfShape_le (WithTop J) _ ⟨tc⟩
    let hiso : CategoryTheory.Arrow.mk (Limits.Sigma.map f) ≅
        CategoryTheory.Arrow.mk (F.map (homOfLE (bot_le : (⊥ : WithTop J) ≤ ⊤))) :=
      CategoryTheory.Arrow.isoMk eBot.symm eTop.symm (Sigma.hom_ext _ _ fun i => by
        dsimp [eBot, eTop, F, Sigma.mapIso]; simp only [Sigma.ι_map_assoc]; simp [stepMap];
          exact (congr_arg (f i ≫ ·) (Category.id_comp _)).symm)
    exact (W.arrow_mk_iso_iff hiso).mpr hWmap
  · have : IsEmpty J := not_nonempty_iff.mp hJ
    have : IsIso (Limits.Sigma.map f) :=
      ⟨⟨Sigma.desc (fun j => isEmptyElim j),
        Sigma.hom_ext _ _ (fun j => isEmptyElim j),
        Sigma.hom_ext _ _ (fun j => isEmptyElim j)⟩⟩
    exact hW.1 _ (MorphismProperty.isomorphisms.infer_property (Limits.Sigma.map f))

end CoproductFromTransfinite

def innerHornTwoMarked : MarkedSSet.{u} where
  carrier := Δ[2]
  marked :=
    Set.range ((Δ[2] : SSet.{u}).σ 0) ∪
      Set.range (Λ[2, 1].ι.app (op ⦋1⦌))
  deg_mem x := Or.inl ⟨x, rfl⟩

def innerHornTwoInl : sharp (Λ[2, 1] : SSet.{u}) ⟶ innerHornTwoMarked.{u} where
  hom := Λ[2, 1].ι
  map_marked := fun e _ => Or.inr ⟨e, rfl⟩

def innerHornTwoInr : flat (Δ[2] : SSet.{u}) ⟶ innerHornTwoMarked.{u} where
  hom := 𝟙 (Δ[2] : SSet.{u})
  map_marked := fun _ he => Or.inl he

def compMarkedInclusion : innerHornTwoMarked.{u} ⟶ sharp (Δ[2] : SSet.{u}) where
  hom := 𝟙 (Δ[2] : SSet.{u})
  map_marked := fun _ _ => Set.mem_univ _

lemma innerHornTwo_isPushout :
    IsPushout (flatToSharp (Λ[2, 1] : SSet.{u}))
      (flatMap (Λ[2, 1].ι : _ ⟶ (Δ[2] : SSet.{u})))
      innerHornTwoInl.{u} innerHornTwoInr.{u} := by
  have hsq : CommSq (flatToSharp (Λ[2, 1] : SSet.{u}))
      (flatMap (Λ[2, 1].ι : _ ⟶ (Δ[2] : SSet.{u})))
      innerHornTwoInl.{u} innerHornTwoInr.{u} :=
    ⟨markedHom_ext ((Category.id_comp _).trans (Category.comp_id _).symm)⟩
  refine IsPushout.of_isColimit' hsq ?_
  refine PushoutCocone.IsColimit.mk _
    (fun s =>
      { hom := s.inr.hom
        map_marked := by
          intro e he
          rcases he with he | ⟨e₀, rfl⟩
          · exact s.inr.map_marked he
          · have hcomm : (Λ[2, 1].ι : _ ⟶ (Δ[2] : SSet.{u})) ≫ s.inr.hom = s.inl.hom := by
              have hc : (𝟙 _ : (Λ[2, 1] : SSet.{u}) ⟶ _) ≫ s.inl.hom =
                  Λ[2, 1].ι ≫ s.inr.hom := congr_arg MarkedHom.hom s.condition
              exact hc.symm.trans (Category.id_comp _)
            change ((Λ[2, 1].ι : _ ⟶ (Δ[2] : SSet.{u})) ≫ s.inr.hom).app (op ⦋1⦌) e₀ ∈ s.pt.marked
            rw [hcomm]
            exact s.inl.map_marked (Set.mem_univ e₀) })
    (fun s => markedHom_ext (by
      have hc : (𝟙 _ : (Λ[2, 1] : SSet.{u}) ⟶ _) ≫ s.inl.hom =
          Λ[2, 1].ι ≫ s.inr.hom := congr_arg MarkedHom.hom s.condition
      exact hc.symm.trans (Category.id_comp _)))
    (fun s => markedHom_ext (Category.id_comp s.inr.hom))
    (fun s m _ hmr => markedHom_ext
      ((Category.id_comp m.hom).symm.trans (show (innerHornTwoInr ≫ m).hom =
        s.inr.hom from congr_arg MarkedHom.hom hmr)))

lemma gen3_compMarkedInclusion : IsMarkedAnodyneGen3 compMarkedInclusion.{u} :=
  ⟨innerHornTwoMarked.{u}, innerHornTwoInl.{u}, innerHornTwoInr.{u}, compMarkedInclusion.{u},
    innerHornTwo_isPushout.{u},
    markedHom_ext (Category.comp_id _),
    markedHom_ext rfl,
    rfl⟩

lemma gen3_arrowIso {X Y : MarkedSSet.{u}} {f : X ⟶ Y} (hf : IsMarkedAnodyneGen3 f) :
    Nonempty (CategoryTheory.Arrow.mk f ≅ CategoryTheory.Arrow.mk compMarkedInclusion.{u}) := by
  rcases hf with ⟨P, inl, inr, h, hpo, hinl, hinr, hmk⟩
  let eP : P ≅ innerHornTwoMarked.{u} :=
    IsColimit.coconePointUniqueUpToIso hpo.isColimit innerHornTwo_isPushout.{u}.isColimit
  have heP_inl : inl ≫ eP.hom = innerHornTwoInl.{u} :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hpo.isColimit
      innerHornTwo_isPushout.{u}.isColimit WalkingSpan.left
  have heP_inr : inr ≫ eP.hom = innerHornTwoInr.{u} :=
    IsColimit.comp_coconePointUniqueUpToIso_hom hpo.isColimit
      innerHornTwo_isPushout.{u}.isColimit WalkingSpan.right
  have hcomm : eP.hom ≫ compMarkedInclusion.{u} = h := by
    refine PushoutCocone.IsColimit.hom_ext hpo.isColimit ?_ ?_
    · exact (Category.assoc inl eP.hom compMarkedInclusion.{u}).symm.trans
        ((congr_arg (· ≫ compMarkedInclusion.{u}) heP_inl).trans
          ((markedHom_ext (Category.comp_id _)).trans hinl.symm))
    · exact (Category.assoc inr eP.hom compMarkedInclusion.{u}).symm.trans
        ((congr_arg (· ≫ compMarkedInclusion.{u}) heP_inr).trans hinr.symm)
  let hIso : CategoryTheory.Arrow.mk h ≅ CategoryTheory.Arrow.mk compMarkedInclusion.{u} :=
    CategoryTheory.Arrow.isoMk eP (Iso.refl _) (hcomm.trans (Category.comp_id h).symm)
  exact ⟨(eqToIso hmk).trans hIso⟩

abbrev KType (n : ℕ) := ULift.{u} { v : Fin (n + 1) → Bool // NoThreeAlt v }

def kV0 : twoSimplexEquiv.{u} _⦋0⦌ :=
  (ULift.up ⟨fun _ => false, by intro i₀ i₁ i₂ i₃ h01 h12 h23; omega⟩ : KType 0)

def kV1 : twoSimplexEquiv.{u} _⦋0⦌ :=
  (ULift.up ⟨fun _ => true, by intro i₀ i₁ i₂ i₃ h01 h12 h23; omega⟩ : KType 0)

def kF : twoSimplexEquiv.{u} _⦋1⦌ :=
  (ULift.up ⟨fun i => if i = 0 then false else true, by
    intro i₀ i₁ i₂ i₃ h01 h12 h23; omega⟩ : KType 1)

def kG : twoSimplexEquiv.{u} _⦋1⦌ :=
  (ULift.up ⟨fun i => if i = 0 then true else false, by
    intro i₀ i₁ i₂ i₃ h01 h12 h23; omega⟩ : KType 1)

def kSigma1 : twoSimplexEquiv.{u} _⦋2⦌ :=
  (ULift.up ⟨fun i => if i.1 = 1 then true else false, by
    intro i₀ i₁ i₂ i₃ h01 h12 h23; omega⟩ : KType 2)

def kSigma2 : twoSimplexEquiv.{u} _⦋2⦌ :=
  (ULift.up ⟨fun i => if i.1 = 1 then false else true, by
    intro i₀ i₁ i₂ i₃ h01 h12 h23; omega⟩ : KType 2)

def kSwap : twoSimplexEquiv.{u} ⟶ twoSimplexEquiv.{u} where
  app m := TypeCat.ofHom fun (s : KType m.unop.len) =>
    (ULift.up
      ⟨fun i => !(s.down.1 i), fun i₀ i₁ i₂ i₃ h01 h12 h23 ⟨e01, e12, e23⟩ =>
        s.down.2 i₀ i₁ i₂ i₃ h01 h12 h23
          ⟨fun h => e01 (congr_arg Bool.not h),
            fun h => e12 (congr_arg Bool.not h),
            fun h => e23 (congr_arg Bool.not h)⟩⟩ : KType m.unop.len)
  naturality _ _ _ := rfl

lemma kSwap_kF : kSwap.{u}.app (op ⦋1⦌) kF.{u} = kG.{u} := by
  apply ULift.ext; apply Subtype.ext; funext i
  fin_cases i <;> rfl

lemma kEdges (e : twoSimplexEquiv.{u} _⦋1⦌) :
    e = twoSimplexEquiv.{u}.σ 0 kV0.{u} ∨
      e = twoSimplexEquiv.{u}.σ 0 kV1.{u} ∨
      e = kF.{u} ∨ e = kG.{u} := by
  let e' : KType 1 := e
  cases h0 : e'.down.1 0 <;> cases h1 : e'.down.1 1
  · left; apply (ULift.ext (x := e') (y := _)); apply Subtype.ext; funext i
    fin_cases i
    · exact h0
    · exact h1
  · right; right; left; apply (ULift.ext (x := e') (y := _)); apply Subtype.ext; funext i
    fin_cases i
    · exact h0
    · exact h1
  · right; right; right; apply (ULift.ext (x := e') (y := _)); apply Subtype.ext; funext i
    fin_cases i
    · exact h0
    · exact h1
  · right; left; apply (ULift.ext (x := e') (y := _)); apply Subtype.ext; funext i
    fin_cases i
    · exact h0
    · exact h1

section KDesc

open Classical in
noncomputable def kClassifyFalse {n : ℕ} (v : Fin (n + 1) → Bool)
    (hv : NoThreeAlt v) (h0 : v 0 = false) : (⦋n⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun i =>
        if v i = true then 1
        else if ∃ j : Fin (n + 1), j < i ∧ v j = true then 2
        else 0
      monotone' := by
        intro a b hab
        by_cases ha : v a = true
        · simp only [ha, ↓reduceIte]
          by_cases hb : v b = true
          · simp [hb]
          · have hlt : a < b := lt_of_le_of_ne hab (fun h => hb (h ▸ ha))
            have hex : ∃ j, j < b ∧ v j = true := ⟨a, hlt, ha⟩
            simp [hb, hex]
        · simp only [ha, Bool.false_eq_true, ↓reduceIte]
          by_cases hex : ∃ j, j < a ∧ v j = true
          · simp only [hex, ↓reduceIte]
            rcases hex with ⟨j, hja, hvj⟩
            have h0j : (0 : Fin (n + 1)) < j :=
              lt_of_le_of_ne (Fin.zero_le j) (fun h => by rw [← h, h0] at hvj; cases hvj)
            have hb : v b ≠ true := by
              intro hvb
              have hab' : a < b := lt_of_le_of_ne hab (fun h => ha (h ▸ hvb))
              have hfa : v a = false := Bool.eq_false_iff.mpr ha
              exact hv 0 j a b h0j hja hab' (by simp [h0, hvj, hfa, hvb])
            have hexb : ∃ j', j' < b ∧ v j' = true := ⟨j, lt_of_lt_of_le hja hab, hvj⟩
            simp [hb, hexb]
          · simp [hex] }

noncomputable def kClassifyTrue {n : ℕ} (v : Fin (n + 1) → Bool)
    (hv : NoThreeAlt v) (h0 : v 0 = true) : (⦋n⦌ : SimplexCategory) ⟶ ⦋2⦌ :=
  kClassifyFalse (fun i => !(v i))
    (fun i₀ i₁ i₂ i₃ h01 h12 h23 ⟨e01, e12, e23⟩ =>
      hv i₀ i₁ i₂ i₃ h01 h12 h23
        ⟨fun h => e01 (congr_arg Bool.not h),
          fun h => e12 (congr_arg Bool.not h),
          fun h => e23 (congr_arg Bool.not h)⟩)
    (by simp [h0])

lemma const0_of_delta1 {X : SSet.{u}} {x : X _⦋0⦌} {τ : X _⦋2⦌}
    (hd1 : X.δ 1 τ = X.σ 0 x) {m : ℕ} (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋2⦌)
    (hα : ∀ i : Fin (m + 1), α.toOrderHom i ≠ 1) :
    X.map α.op τ = X.map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op x := by
  let β : (⦋m⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
    SimplexCategory.Hom.mk
      { toFun := fun i => if α.toOrderHom i = 0 then 0 else 1
        monotone' := by
          intro a b hab
          by_cases ha : α.toOrderHom a = 0
          · simp [ha]
          · have hb : α.toOrderHom b ≠ 0 := by
              intro h0
              have := α.toOrderHom.monotone hab
              rw [h0] at this
              exact ha (Fin.le_zero_iff.mp this)
            simp [ha, hb] }
  have hfac : α = β ≫ SimplexCategory.δ (n := 1) 1 := by
    ext i : 3
    have hi := hα i
    have hval := (α.toOrderHom i).2
    by_cases h0 : α.toOrderHom i = 0
    · have hb0 : β.toOrderHom i = 0 := if_pos h0
      simp [SimplexCategory.comp_toOrderHom, h0, hb0]; rfl
    · have hb1 : β.toOrderHom i = 1 := if_neg h0
      have h2 : (α.toOrderHom i).1 = 2 := by
        have hlt3 : (α.toOrderHom i).1 < 3 := hval
        have hne0 : (α.toOrderHom i).1 ≠ 0 := fun h => h0 (Fin.ext h)
        have hne1 : (α.toOrderHom i).1 ≠ 1 := fun h => hi (Fin.ext h)
        omega
      have h2' : α.toOrderHom i = 2 := Fin.ext h2
      simp [SimplexCategory.comp_toOrderHom, h2', hb1]; rfl
  have hconst : β ≫ SimplexCategory.σ (n := 0) 0 = SimplexCategory.const ⦋m⦌ ⦋0⦌ 0 := by
    ext i : 3; exact Fin.eq_zero _
  rw [hfac, op_comp, Functor.map_comp_apply]
  change X.map β.op (X.δ 1 τ) = _
  rw [hd1]
  change X.map β.op (X.map (SimplexCategory.σ (n := 0) 0).op x) = _
  rw [← Functor.map_comp_apply, ← op_comp, hconst]

noncomputable def kDescApp {X : SSet.{u}} (τ₁ τ₂ : X _⦋2⦌) {m : ℕ} (s : KType.{u} m) :
    X.obj (op (SimplexCategory.mk m)) :=
  if h0 : s.down.1 0 = false then
    X.map (kClassifyFalse s.down.1 s.down.2 h0).op τ₁
  else
    X.map (kClassifyTrue s.down.1 s.down.2 (Bool.eq_true_of_not_eq_false h0)).op τ₂

noncomputable def kDesc {X : SSet.{u}} (x y : X _⦋0⦌) (f g : X _⦋1⦌) (τ₁ τ₂ : X _⦋2⦌)
    (hτ₁_2 : X.δ 2 τ₁ = f) (hτ₁_1 : X.δ 1 τ₁ = X.σ 0 x) (hτ₁_0 : X.δ 0 τ₁ = g)
    (hτ₂_2 : X.δ 2 τ₂ = g) (hτ₂_1 : X.δ 1 τ₂ = X.σ 0 y) (hτ₂_0 : X.δ 0 τ₂ = f) :
    twoSimplexEquiv.{u} ⟶ X where
  app m := TypeCat.ofHom fun (s : KType.{u} m.unop.len) => kDescApp τ₁ τ₂ s
  naturality := by
    rintro ⟨m⟩ ⟨k⟩ φ
    induction m using SimplexCategory.rec with | _ m =>
    induction k using SimplexCategory.rec with | _ k =>
    ext (s : KType.{u} m)
    let θ : (⦋k⦌ : SimplexCategory) ⟶ ⦋m⦌ := φ.unop
    let v := s.down.1
    let hv := s.down.2
    let w : Fin (k + 1) → Bool := fun i => v (θ.toOrderHom i)
    have hw : NoThreeAlt w := ((twoSimplexEquiv.{u}.map φ s : KType.{u} k).down.2)
    have aux :
        ∀ (x' y' : X _⦋0⦌) (f' g' : X _⦋1⦌) (σ₁ σ₂ : X _⦋2⦌)
          (_ : X.δ 2 σ₁ = f') (h11 : X.δ 1 σ₁ = X.σ 0 x') (h10 : X.δ 0 σ₁ = g')
          (h22 : X.δ 2 σ₂ = g') (_ : X.δ 1 σ₂ = X.σ 0 y') (_ : X.δ 0 σ₂ = f')
          (v' : Fin (m + 1) → Bool) (hv' : NoThreeAlt v') (hv0 : v' 0 = false),
          let w' : Fin (k + 1) → Bool := fun i => v' (θ.toOrderHom i)
          have hw' : NoThreeAlt w' := fun i₀ i₁ i₂ i₃ a b c ⟨d, e, q⟩ =>
            hv' _ _ _ _
              (lt_of_le_of_ne (θ.toOrderHom.monotone a.le)
                (fun h => d (congr_arg v' h)))
              (lt_of_le_of_ne (θ.toOrderHom.monotone b.le)
                (fun h => e (congr_arg v' h)))
              (lt_of_le_of_ne (θ.toOrderHom.monotone c.le)
                (fun h => q (congr_arg v' h)))
              ⟨d, e, q⟩
          kDescApp σ₁ σ₂ (ULift.up ⟨w', hw'⟩ : KType.{u} k) =
            X.map θ.op (X.map (kClassifyFalse v' hv' hv0).op σ₁) := by
      intro x' y' f' g' σ₁ σ₂ _ h11 h10 h22 _ _ v' hv' hv0 w' hw'
      rw [← Functor.map_comp_apply, ← op_comp]
      dsimp only [kDescApp]
      by_cases hw0f : w' 0 = false
      · rw [dif_pos hw0f]
        have hw0 : w' 0 = false := hw0f
        by_cases hany : ∃ i : Fin (k + 1), w' i = true
        · have hcl : kClassifyFalse w' hw' hw0 = θ ≫ kClassifyFalse v' hv' hv0 := by
            ext i : 3
            change (if w' i = true then (1 : Fin 3) else if ∃ j : Fin (k + 1), j < i ∧ w' j =
              true then 2 else 0) =
              (if v' (θ.toOrderHom i) =
                true then 1 else if ∃ r : Fin (m + 1), r < θ.toOrderHom i ∧ v' r =
                  true then 2 else 0)
            change (if v' (θ.toOrderHom i) =
              true then (1 : Fin 3) else if ∃ j : Fin (k + 1), j < i ∧ v' (θ.toOrderHom j) =
                true then 2 else 0) = _
            by_cases hwi : v' (θ.toOrderHom i) = true
            · simp [hwi]
            · simp only [hwi, Bool.false_eq_true, ↓reduceIte]
              have hiff :
                  (∃ j : Fin (k + 1), j < i ∧ v' (θ.toOrderHom j) = true) ↔
                  (∃ r : Fin (m + 1), r < θ.toOrderHom i ∧ v' r = true) := by
                constructor
                · rintro ⟨j, hji, hvj⟩
                  exact ⟨θ.toOrderHom j,
                    lt_of_le_of_ne (θ.toOrderHom.monotone hji.le)
                      (fun h => by rw [h] at hvj; simp [hwi] at hvj), hvj⟩
                · rintro ⟨r, hri, hvr⟩
                  rcases hany with ⟨i₁, hwi₁⟩
                  by_cases hlt : i₁ < i
                  · exact ⟨i₁, hlt, hwi₁⟩
                  · exfalso
                    have hle : θ.toOrderHom i ≤ θ.toOrderHom i₁ :=
                      θ.toOrderHom.monotone (le_of_not_gt hlt)
                    have hlt' : θ.toOrderHom i < θ.toOrderHom i₁ :=
                      lt_of_le_of_ne hle (fun h => by
                        have h1 : v' (θ.toOrderHom i₁) = true := hwi₁
                        rw [← h] at h1; simp [hwi] at h1)
                    have h0r : (0 : Fin (m + 1)) < r :=
                      lt_of_le_of_ne (Fin.zero_le r)
                        (fun h => by rw [← h, hv0] at hvr; cases hvr)
                    have hfi : v' (θ.toOrderHom i) = false := Bool.eq_false_iff.mpr hwi
                    have hwi1' : v' (θ.toOrderHom i₁) = true := hwi₁
                    exact hv' 0 r (θ.toOrderHom i) (θ.toOrderHom i₁) h0r hri hlt'
                      (by simp [hv0, hvr, hfi, hwi1'])
              by_cases h1 : ∃ j : Fin (k + 1), j < i ∧ v' (θ.toOrderHom j) = true
              · have h2 := hiff.mp h1; simp [h1, h2]
              · have h2 : ¬ ∃ r : Fin (m + 1), r < θ.toOrderHom i ∧ v' r = true :=
                  fun h => h1 (hiff.mpr h)
                simp [h1, h2]
          rw [hcl]
        · have hno1 : ∀ i, (kClassifyFalse w' hw' hw0).toOrderHom i ≠ 1 := by
            intro i
            have hwi : w' i ≠ true := fun h => hany ⟨i, h⟩
            have hnex : ¬ ∃ j, j < i ∧ w' j = true := fun ⟨j, _, h⟩ => hany ⟨j, h⟩
            change (if w' i = true then (1 : Fin 3) else if ∃ j, j < i ∧ w' j =
              true then 2 else 0) ≠ 1
            simp [hwi, hnex]
          have hno2 : ∀ i, (θ ≫ kClassifyFalse v' hv' hv0).toOrderHom i ≠ 1 := by
            intro i
            have hwi : v' (θ.toOrderHom i) ≠ true := fun h => hany ⟨i, h⟩
            change (if v' (θ.toOrderHom i) =
              true then (1 : Fin 3) else if ∃ r, r < θ.toOrderHom i ∧ v' r = true then 2 else 0) ≠ 1
            rw [if_neg hwi]; split_ifs <;> simp
          rw [const0_of_delta1 h11 _ hno1, const0_of_delta1 h11 _ hno2]
      · rw [dif_neg hw0f]
        have hw0 : w' 0 = true := Bool.eq_true_of_not_eq_false hw0f
        let γ : (⦋k⦌ : SimplexCategory) ⟶ ⦋1⦌ :=
          SimplexCategory.Hom.mk
            { toFun := fun i => if w' i = true then 0 else 1
              monotone' := by
                intro a b hab
                by_cases ha : w' a = true
                · simp [ha]
                · simp only [ha, Bool.false_eq_true, ↓reduceIte]
                  have hb : w' b ≠ true := by
                    intro hvb
                    have h0a : (0 : Fin (m + 1)) < θ.toOrderHom 0 :=
                      lt_of_le_of_ne (Fin.zero_le _)
                        (fun h => by
                          have : w' 0 = false := by change v' _ = _; rw [← h, hv0]
                          rw [hw0] at this; cases this)
                    have hza : θ.toOrderHom 0 < θ.toOrderHom a :=
                      lt_of_le_of_ne (θ.toOrderHom.monotone (Fin.zero_le a))
                        (fun h => ha (by change v' _ = _; rw [← h]; exact hw0))
                    have hab' : θ.toOrderHom a < θ.toOrderHom b :=
                      lt_of_le_of_ne (θ.toOrderHom.monotone hab)
                        (fun h => ha (by change v' _ = _; rw [h]; exact hvb))
                    have hfa : v' (θ.toOrderHom a) = false := Bool.eq_false_iff.mpr ha
                    have h0t : v' (θ.toOrderHom 0) = true := hw0
                    have hbt : v' (θ.toOrderHom b) = true := hvb
                    exact hv' 0 (θ.toOrderHom 0) (θ.toOrderHom a) (θ.toOrderHom b)
                      h0a hza hab' (by simp [hv0, h0t, hfa, hbt])
                  simp [hb] }
        have hfac1 : kClassifyTrue w' hw' hw0 = γ ≫ SimplexCategory.δ (n := 1) 2 := by
          ext i : 3
          change (if (!w' i) = true then (1 : Fin 3) else if ∃ j : Fin (k + 1), j < i ∧ (!w' j) =
            true then 2 else 0) =
            ((SimplexCategory.δ (n := 1) 2).toOrderHom (if w' i = true then 0 else 1))
          by_cases hwi : w' i = true
          · have hnex : ¬ ∃ j : Fin (k + 1), j < i ∧ (!w' j) = true := by
              rintro ⟨j, hji, hj⟩
              have hjf : w' j = false := by simpa using hj
              have h0z : (0 : Fin (m + 1)) < θ.toOrderHom 0 :=
                lt_of_le_of_ne (Fin.zero_le _)
                  (fun h => by
                    have : w' 0 = false := by change v' _ = _; rw [← h, hv0]
                    rw [hw0] at this; cases this)
              have hzj : θ.toOrderHom 0 < θ.toOrderHom j :=
                lt_of_le_of_ne (θ.toOrderHom.monotone (Fin.zero_le j))
                  (fun h => by
                    have : w' j = true := by change v' _ = _; rw [← h]; exact hw0
                    rw [hjf] at this; cases this)
              have hji' : θ.toOrderHom j < θ.toOrderHom i :=
                lt_of_le_of_ne (θ.toOrderHom.monotone hji.le)
                  (fun h => by
                    have : w' j = true := by change v' _ = _; rw [h]; exact hwi
                    rw [hjf] at this; cases this)
              have h0t : v' (θ.toOrderHom 0) = true := hw0
              have hjf' : v' (θ.toOrderHom j) = false := hjf
              have hit : v' (θ.toOrderHom i) = true := hwi
              exact hv' 0 (θ.toOrderHom 0) (θ.toOrderHom j) (θ.toOrderHom i)
                h0z hzj hji' (by simp [hv0, h0t, hjf', hit])
            rw [show (!w' i) =
              false by simp [hwi], if_neg Bool.false_ne_true, if_neg hnex, if_pos hwi]; rfl
          · have hwf : w' i = false := Bool.eq_false_iff.mpr hwi
            rw [show (!w' i) = true by simp [hwf], if_pos rfl, if_neg hwi]; rfl
        have hfac2 : θ ≫ kClassifyFalse v' hv' hv0 = γ ≫ SimplexCategory.δ (n := 1) 0 := by
          ext i : 3
          change (if v' (θ.toOrderHom i) =
            true then (1 : Fin 3) else if ∃ r : Fin (m + 1), r < θ.toOrderHom i ∧ v' r =
              true then 2 else 0) =
            ((SimplexCategory.δ (n := 1) 0).toOrderHom (if w' i = true then 0 else 1))
          by_cases hwi : w' i = true
          · have hwi' : v' (θ.toOrderHom i) = true := hwi
            rw [if_pos hwi', if_pos hwi]; rfl
          · have hwi' : v' (θ.toOrderHom i) = false := Bool.eq_false_iff.mpr hwi
            have hex : ∃ r : Fin (m + 1), r < θ.toOrderHom i ∧ v' r = true :=
              ⟨θ.toOrderHom 0,
                lt_of_le_of_ne (θ.toOrderHom.monotone (Fin.zero_le i))
                  (fun h => hwi (by change v' _ = _; rw [← h]; exact hw0)), hw0⟩
            rw [if_neg (show v' (θ.toOrderHom i) ≠ true by simp [hwi']), if_pos hex, if_neg hwi];
              rfl
        rw [hfac1, hfac2, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        change X.map γ.op (X.δ 2 σ₂) = X.map γ.op (X.δ 0 σ₁)
        rw [h22, h10]
    change kDescApp τ₁ τ₂ (ULift.up ⟨w, hw⟩ : KType.{u} k) =
      X.map θ.op (kDescApp τ₁ τ₂ s)
    have hcases : ∀ hv0 : v 0 = false,
        kDescApp τ₁ τ₂ (ULift.up ⟨w, hw⟩ : KType.{u} k) =
          X.map θ.op (X.map (kClassifyFalse v hv hv0).op τ₁) :=
      fun hv0 => aux x y f g τ₁ τ₂ hτ₁_2 hτ₁_1 hτ₁_0 hτ₂_2 hτ₂_1 hτ₂_0 v hv hv0
    dsimp only [kDescApp]
    by_cases hv0f : v 0 = false
    · rw [dif_pos hv0f]; exact hcases hv0f
    · rw [dif_neg hv0f]
      have hv0 : v 0 = true := Bool.eq_true_of_not_eq_false hv0f
      have hv0' : (!v 0) = false := by simp [hv0]
      have hv' : NoThreeAlt (fun i => !v i) := fun i₀ i₁ i₂ i₃ a b c ⟨d, e, q⟩ =>
        hv i₀ i₁ i₂ i₃ a b c
          ⟨fun h => d (congr_arg Bool.not h),
            fun h => e (congr_arg Bool.not h),
            fun h => q (congr_arg Bool.not h)⟩
      have hres := aux y x g f τ₂ τ₁ hτ₂_2 hτ₂_1 hτ₂_0 hτ₁_2 hτ₁_1 hτ₁_0 (fun i => !v i) hv' hv0'
      dsimp only [kDescApp, kClassifyTrue] at hres ⊢
      by_cases hw0f : w 0 = false
      · rw [dif_pos hw0f]
        have hnot : ¬ (!v (θ.toOrderHom 0)) = false := by
          change ¬ (!w 0) = false; simp [hw0f]
        rw [dif_neg hnot] at hres
        have hkk : ∀ (hnw) (ht : (!!v (θ.toOrderHom 0)) = false),
            kClassifyFalse (fun i => !!v (θ.toOrderHom i)) hnw ht = kClassifyFalse w hw hw0f :=
          fun _ _ => by
            ext i : 3
            change (if (!!w i) = true then (1 : Fin 3) else
                if ∃ j : Fin (k + 1), j < i ∧ (!!w j) = true then 2 else 0) =
              (if w i = true then 1 else if ∃ j : Fin (k + 1), j < i ∧ w j = true then 2 else 0)
            simp only [Bool.not_not]
        exact (congr_arg (fun g => X.map g.op τ₁) (hkk _ _)).symm.trans hres
      · rw [dif_neg hw0f]
        have hw0 : w 0 = true := Bool.eq_true_of_not_eq_false hw0f
        have hpos : (!v (θ.toOrderHom 0)) = false := by
          change (!w 0) = false; simp [hw0]
        rw [dif_pos hpos] at hres
        exact hres

lemma kDesc_kF {X : SSet.{u}} (x y : X _⦋0⦌) (f g : X _⦋1⦌) (τ₁ τ₂ : X _⦋2⦌)
    (hτ₁_2 : X.δ 2 τ₁ = f) (hτ₁_1 : X.δ 1 τ₁ = X.σ 0 x) (hτ₁_0 : X.δ 0 τ₁ = g)
    (hτ₂_2 : X.δ 2 τ₂ = g) (hτ₂_1 : X.δ 1 τ₂ = X.σ 0 y) (hτ₂_0 : X.δ 0 τ₂ = f) :
    (kDesc x y f g τ₁ τ₂ hτ₁_2 hτ₁_1 hτ₁_0 hτ₂_2 hτ₂_1 hτ₂_0).app (op ⦋1⦌) kF.{u} = f := by
  let kf : KType.{u} 1 := kF.{u}
  have h0 : kf.down.1 0 = false := rfl
  change X.map (kClassifyFalse kf.down.1 kf.down.2 h0).op τ₁ = f
  have heq : kClassifyFalse kf.down.1 kf.down.2 h0 = SimplexCategory.δ (n := 1) 2 := by
    ext i : 3
    fin_cases i
    · change (if ∃ j : Fin 2, j < 0 ∧ (kf.down.1 j) = true then (2 : Fin 3) else 0) = 0
      rw [if_neg (by rintro ⟨j, hj, _⟩; exact Fin.not_lt_zero j hj)]
    · dsimp [kClassifyFalse, kf, kF]; rfl
  rw [heq]; exact hτ₁_2

end KDesc

lemma sset_δ_σ_gt {Q : SSet.{u}} {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : j.castSucc < i) (x : Q _⦋n + 1⦌) :
    Q.δ i.succ (Q.σ j.castSucc x) = Q.σ j (Q.δ i x) :=
  Q.δ_comp_σ_of_gt_apply h x

lemma sset_δ_σ_le {Q : SSet.{u}} {n : ℕ} (i : Fin (n + 2)) (j : Fin (n + 1))
    (h : i ≤ j.castSucc) (x : Q _⦋n + 1⦌) :
    Q.δ i.castSucc (Q.σ j.succ x) = Q.σ j (Q.δ i x) :=
  Q.δ_comp_σ_of_le_apply h x

lemma yonedaEquiv_delta_comp {Q : SSet.{u}} {m : ℕ} (j : Fin (m + 2))
    (g : (Δ[m + 1] : SSet.{u}) ⟶ Q) :
    SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ g) = Q.δ j (SSet.yonedaEquiv g) := by
  rw [SSet.yonedaEquiv_comp]
  change g.app (op ⦋m⦌) ((SSet.stdSimplex.δ j).app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)))
    =
    Q.map (SimplexCategory.δ j).op (g.app (op ⦋m + 1⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m + 1⦌)))
  have hn := ConcreteCategory.congr_hom (g.naturality (SimplexCategory.δ j).op)
    (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m + 1⦌))
  refine (congr_arg (g.app (op ⦋m⦌)) ?_).trans hn
  apply SSet.stdSimplex.objEquiv.injective
  exact (Category.id_comp (SimplexCategory.δ j)).trans (Category.comp_id _).symm

lemma hornIsCompatible_of_faces {Q : SSet.{u}} {n : ℕ} (i : Fin (n + 3))
    (F : (j : Fin (n + 3)) → j ≠ i → Q _⦋n + 1⦌)
    (hcompat : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      Q.δ (j.castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last k)))) (F k hk) =
        Q.δ (k.pred (Fin.ne_zero_of_lt hjk)) (F j hj)) :
    horn.IsCompatible (i := i) (fun j hj => SSet.yonedaEquiv.symm (F j hj)) := by
  intro j k hj hk hjk
  apply SSet.yonedaEquiv.injective
  rw [yonedaEquiv_delta_comp, yonedaEquiv_delta_comp,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact (hcompat j k hj hk hjk).symm

lemma horn_fill_of_faces {Q : SSet.{u}} [KanComplex Q] {n : ℕ} (i : Fin (n + 3))
    (F : (j : Fin (n + 3)) → j ≠ i → Q _⦋n + 1⦌)
    (hcompat : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      Q.δ (j.castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last k)))) (F k hk) =
        Q.δ (k.pred (Fin.ne_zero_of_lt hjk)) (F j hj)) :
    ∃ ω : Q _⦋n + 2⦌, ∀ (j : Fin (n + 3)) (hj : j ≠ i), Q.δ j ω = F j hj := by
  rcases (hornIsCompatible_of_faces i F hcompat).exists_lift_of_kanComplex with ⟨σ, hσ⟩
  refine ⟨SSet.yonedaEquiv σ, fun j hj => ?_⟩
  have := congr_arg SSet.yonedaEquiv (hσ j hj)
  rwa [yonedaEquiv_delta_comp, Equiv.apply_symm_apply] at this

lemma exists_kMap_of_kanComplex (Q : SSet.{u}) [KanComplex Q] (e : Q _⦋1⦌) :
    ∃ φ : twoSimplexEquiv.{u} ⟶ Q, φ.app (op ⦋1⦌) kF.{u} = e := by
  let a : Q _⦋0⦌ := Q.δ 1 e
  let b : Q _⦋0⦌ := Q.δ 0 e
  have h1 : ∃ τ₁ : Q _⦋2⦌, Q.δ 2 τ₁ = e ∧ Q.δ 1 τ₁ = Q.σ 0 a := by
    let F : (j : Fin 3) → j ≠ 0 → Q _⦋1⦌ := fun j _ => if j = 1 then Q.σ 0 a else e
    rcases horn_fill_of_faces (Q := Q) (n := 0) 0 F (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k
      all_goals try contradiction
      exact (Q.δ_comp_σ_succ_apply (0 : Fin 1) a).symm) with ⟨τ₁, hτ₁⟩
    exact ⟨τ₁, hτ₁ 2 (by simp), hτ₁ 1 (by simp)⟩
  rcases h1 with ⟨τ₁, hτ₁_2, hτ₁_1⟩
  let e' : Q _⦋1⦌ := Q.δ 0 τ₁
  have h2 : ∃ ω : Q _⦋3⦌, Q.δ 3 ω = τ₁ ∧ Q.δ 2 ω = Q.σ 1 e ∧ Q.δ 1 ω = Q.σ 0 e := by
    let F : (j : Fin 4) → j ≠ 0 → Q _⦋2⦌ := fun j _ =>
      if j = 1 then Q.σ 0 e else if j = 2 then Q.σ 1 e else τ₁
    rcases horn_fill_of_faces (Q := Q) (n := 1) 0 F (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k
      all_goals try contradiction
      · exact (Q.δ_comp_σ_self_apply (1 : Fin 2) e).trans
          (Q.δ_comp_σ_succ_apply (0 : Fin 2) e).symm
      · exact hτ₁_1.trans
          (sset_δ_σ_gt (Q := Q) (1 : Fin 2) (0 : Fin 1) (Fin.lt_def.mpr (by simp)) e).symm
      · exact hτ₁_2.trans
          (Q.δ_comp_σ_succ_apply (1 : Fin 2) e).symm) with ⟨ω, hω⟩
    exact ⟨ω, hω 3 (by simp), hω 2 (by simp), hω 1 (by simp)⟩
  rcases h2 with ⟨ω, hω3, hω2, hω1⟩
  let τ₂ : Q _⦋2⦌ := Q.δ 0 ω
  have hτ₂_2 : Q.δ 2 τ₂ = e' :=
    (Q.δ_comp_δ_apply (n := 1) (i := (0 : Fin 3)) (j := (2 : Fin 3)) (by simp) ω).symm.trans
      (congr_arg (Q.δ 0) hω3)
  have hτ₂_1 : Q.δ 1 τ₂ = Q.σ 0 b :=
    (Q.δ_comp_δ_apply (n := 1) (i := (0 : Fin 3)) (j := (1 : Fin 3)) (by simp) ω).symm.trans
      ((congr_arg (Q.δ 0) hω2).trans
        (sset_δ_σ_le (Q := Q) (0 : Fin 2) (0 : Fin 1) (by simp) e))
  have hτ₂_0 : Q.δ 0 τ₂ = e :=
    (Q.δ_comp_δ_apply (n := 1) (i := (0 : Fin 3)) (j := (0 : Fin 3)) (by simp) ω).symm.trans
      ((congr_arg (Q.δ 0) hω1).trans (Q.δ_comp_σ_self_apply (0 : Fin 2) e))
  exact ⟨kDesc a b e e' τ₁ τ₂ hτ₁_2 hτ₁_1 rfl hτ₂_2 hτ₂_1 hτ₂_0,
    kDesc_kF a b e e' τ₁ τ₂ hτ₁_2 hτ₁_1 rfl hτ₂_2 hτ₂_1 hτ₂_0⟩

lemma flatToSharp_kan_mem {W : MorphismProperty MarkedSSet.{u}}
    (hW : IsWeaklySaturated W) (hK : W (flatToSharp twoSimplexEquiv.{u}))
    (Q : SSet.{u}) [KanComplex Q] : W (flatToSharp Q) := by
  have : W.IsStableUnderCobaseChange := hW.2.1
  have : W.IsStableUnderCoproducts.{u} := isWeaklySaturated_coproducts hW
  let I : Type u := Q _⦋1⦌
  let φ : I → (twoSimplexEquiv.{u} ⟶ Q) := fun e => (exists_kMap_of_kanComplex Q e).choose
  have hφ : ∀ e : I, (φ e).app (op ⦋1⦌) kF.{u} = e :=
    fun e => (exists_kMap_of_kanComplex Q e).choose_spec
  let fFam : (e : I) → (flat twoSimplexEquiv.{u} ⟶ sharp twoSimplexEquiv.{u}) :=
    fun _ => flatToSharp twoSimplexEquiv.{u}
  let copMap : (∐ fun _ : I => flat twoSimplexEquiv.{u}) ⟶
      (∐ fun _ : I => sharp twoSimplexEquiv.{u}) := Limits.Sigma.map fFam
  have hcop : W copMap := by
    have : W.IsStableUnderCoproductsOfShape I :=
      IsStableUnderCoproducts.isStableUnderCoproductsOfShape I
    let F₁ : Discrete I ⥤ MarkedSSet.{u} := Discrete.functor (fun _ : I => flat twoSimplexEquiv.{u})
    let F₂ : Discrete I ⥤ MarkedSSet.{u} :=
      Discrete.functor (fun _ : I => sharp twoSimplexEquiv.{u})
    let α : F₁ ⟶ F₂ := Discrete.natTrans (fun _ => flatToSharp twoSimplexEquiv.{u})
    exact W.colimMap α (fun _ => hK)
  let top : (∐ fun _ : I => flat twoSimplexEquiv.{u}) ⟶ flat Q :=
    Sigma.desc (fun e => flatMap (φ e))
  let bot : (∐ fun _ : I => sharp twoSimplexEquiv.{u}) ⟶ sharp Q :=
    Sigma.desc (fun e => sharpMap (φ e))
  have hsq : CommSq top copMap (flatToSharp Q) bot :=
    ⟨Sigma.hom_ext _ _ fun e => by
      dsimp only [top, copMap, bot, fFam]
      rw [Sigma.ι_desc_assoc, Sigma.ι_map_assoc, Sigma.ι_desc]
      exact markedHom_ext ((Category.comp_id _).trans (Category.id_comp _).symm)⟩
  have hpo : IsPushout top copMap (flatToSharp Q) bot := by
    refine IsPushout.of_isColimit' hsq ?_
    refine PushoutCocone.IsColimit.mk _
      (fun s =>
        { hom := s.inl.hom
          map_marked := fun e _ => by
            have hcond : flatMap (φ e) ≫ s.inl =
                flatToSharp twoSimplexEquiv.{u} ≫
                  Sigma.ι (fun _ : I => sharp twoSimplexEquiv.{u}) e ≫ s.inr := by
              have h0 := Sigma.ι (fun _ : I => flat twoSimplexEquiv.{u}) e ≫= s.condition
              dsimp only [top, copMap, fFam] at h0
              have hd : Sigma.ι (fun _ : I => flat twoSimplexEquiv.{u}) e ≫
                Sigma.desc (fun e => flatMap (φ e)) = flatMap (φ e) := Sigma.ι_desc _ e
              have hm : Sigma.ι (fun _ : I => flat twoSimplexEquiv.{u}) e ≫
                Limits.Sigma.map (fun _ : I => flatToSharp twoSimplexEquiv.{u}) =
                  flatToSharp twoSimplexEquiv.{u} ≫
                    Sigma.ι (fun _ : I => sharp twoSimplexEquiv.{u}) e := Sigma.ι_map _ e
              rwa [← Category.assoc, hd, ← Category.assoc, hm, Category.assoc] at h0
            have happ :
                (flatMap (φ e) ≫ s.inl).hom.app (op ⦋1⦌) kF.{u} =
                  (Sigma.ι (fun _ : I => sharp twoSimplexEquiv.{u}) e ≫ s.inr).hom.app
                    (op ⦋1⦌) kF.{u} :=
              ConcreteCategory.congr_hom
                (NatTrans.congr_app (congr_arg MarkedHom.hom hcond) (op ⦋1⦌)) kF.{u}
            have hmem :
                (Sigma.ι (fun _ : I => sharp twoSimplexEquiv.{u}) e ≫ s.inr).hom.app
                  (op ⦋1⦌) kF.{u} ∈ s.pt.marked :=
              (Sigma.ι (fun _ : I => sharp twoSimplexEquiv.{u}) e ≫ s.inr).map_marked
                (Set.mem_univ kF.{u})
            have hL : (flatMap (φ e) ≫ s.inl).hom.app (op ⦋1⦌) kF.{u} =
                s.inl.hom.app (op ⦋1⦌) e :=
              congr_arg (s.inl.hom.app (op ⦋1⦌)) (hφ e)
            exact (hL.symm.trans happ) ▸ hmem })
      (fun s => markedHom_ext (Category.id_comp s.inl.hom))
      (fun s => Sigma.hom_ext _ _ fun e => markedHom_ext (by
        have hcond : flatMap (φ e) ≫ s.inl =
            flatToSharp twoSimplexEquiv.{u} ≫
              Sigma.ι (fun _ : I => sharp twoSimplexEquiv.{u}) e ≫ s.inr := by
          have h0 := Sigma.ι (fun _ : I => flat twoSimplexEquiv.{u}) e ≫= s.condition
          dsimp only [top, copMap, fFam] at h0
          have hd : Sigma.ι (fun _ : I => flat twoSimplexEquiv.{u}) e ≫
            Sigma.desc (fun e => flatMap (φ e)) = flatMap (φ e) := Sigma.ι_desc _ e
          have hm : Sigma.ι (fun _ : I => flat twoSimplexEquiv.{u}) e ≫
            Limits.Sigma.map (fun _ : I => flatToSharp twoSimplexEquiv.{u}) =
              flatToSharp twoSimplexEquiv.{u} ≫
                Sigma.ι (fun _ : I => sharp twoSimplexEquiv.{u}) e := Sigma.ι_map _ e
          rwa [← Category.assoc, hd, ← Category.assoc, hm, Category.assoc] at h0
        have h1 : (φ e) ≫ s.inl.hom =
            (Sigma.ι (fun _ : I => sharp twoSimplexEquiv.{u}) e ≫ s.inr).hom :=
          (congr_arg MarkedHom.hom hcond).trans (Category.id_comp _)
        have hbot_e : Sigma.ι (fun _ : I => sharp twoSimplexEquiv.{u}) e ≫ bot = sharpMap (φ e) :=
          Sigma.ι_desc _ e
        have h2 : (Sigma.ι (fun _ : I => sharp twoSimplexEquiv.{u}) e ≫ bot).hom ≫ s.inl.hom =
            (φ e) ≫ s.inl.hom :=
          congr_arg (fun g : sharp twoSimplexEquiv.{u} ⟶ sharp Q => g.hom ≫ s.inl.hom) hbot_e
        exact h2.trans h1))
      (fun s m hml _ => markedHom_ext
        ((Category.id_comp m.hom).symm.trans
          (show (flatToSharp Q ≫ m).hom = s.inl.hom from congr_arg MarkedHom.hom hml)))
  exact W.of_isPushout hpo hcop

lemma isMarkedAnodyne_le_single : IsMarkedAnodyne.{u} ≤ IsMarkedAnodyneSingle.{u} := by
  refine le_sInf ?_
  rintro W ⟨hW, hgen⟩
  have : W.RespectsIso := isWeaklySaturated_respectsIso hW
  refine sInf_le ⟨hW, ?_⟩
  rintro A B g (hg | hg | hg | ⟨Q, hQ, hmk⟩)
  · exact hgen g (Or.inl hg)
  · exact hgen g (Or.inr (Or.inl hg))
  · exact hgen g (Or.inr (Or.inr (Or.inl hg)))
  · have hK : W (flatToSharp twoSimplexEquiv.{u}) :=
      hgen (flatToSharp twoSimplexEquiv.{u}) (Or.inr (Or.inr (Or.inr rfl)))
    exact (W.arrow_mk_iso_iff (eqToIso hmk)).mpr (flatToSharp_kan_mem hW hK Q)

section SmallObjectMarked

def redIdx : Type :=
  (Σ (n : ℕ), { i : Fin (n + 1) // 0 < i ∧ i < Fin.last n }) ⊕ ℕ ⊕ Unit ⊕ Unit

def redSrc (idx : redIdx) : MarkedSSet.{u} :=
  match idx with
  | .inl p => flat (Λ[p.1, p.2.1] : SSet.{u})
  | .inr (.inl n) => outerHornFinalMarked.{u} n
  | .inr (.inr (.inl _)) => innerHornTwoMarked.{u}
  | .inr (.inr (.inr _)) => flat coherentIso.{u}

def redTgt (idx : redIdx) : MarkedSSet.{u} :=
  match idx with
  | .inl p => flat (Δ[p.1] : SSet.{u})
  | .inr (.inl n) => stdSimplexFinalMarked.{u} n
  | .inr (.inr (.inl _)) => sharp (Δ[2] : SSet.{u})
  | .inr (.inr (.inr _)) => sharp coherentIso.{u}

def redHom (idx : redIdx) : redSrc.{u} idx ⟶ redTgt.{u} idx :=
  match idx with
  | .inl p => flatMap (Λ[p.1, p.2.1].ι : _ ⟶ (Δ[p.1] : SSet.{u}))
  | .inr (.inl n) => outerHornFinalInclusion.{u} n
  | .inr (.inr (.inl _)) => compMarkedInclusion.{u}
  | .inr (.inr (.inr _)) => flatToSharp coherentIso.{u}

def redGen : MorphismProperty MarkedSSet.{u} :=
  MorphismProperty.ofHoms (fun idx : ULift.{u} redIdx => redHom.{u} idx.down)

instance instKanComplexCoherentIso : KanComplex coherentIso.{u} := by
  rw [KanComplex.iff]
  intro n i f hf
  cases n with
  | zero =>
    let j0 : Fin 2 := if i = 0 then 1 else 0
    have hj0 : j0 ≠ i := by fin_cases i <;> simp [j0]
    let x : WalkingIso.{u} := (SSet.yonedaEquiv (f j0 hj0)).obj 0
    let σ : coherentIso.{u} _⦋1⦌ := ComposableArrows.mkOfObjOfMapSucc (fun _ => x) (fun _ => 𝟙 x)
    refine ⟨SSet.yonedaEquiv.symm σ, fun j hj => ?_⟩
    have hjj : j = j0 := by fin_cases i <;> fin_cases j <;> simp_all [j0]
    subst hjj
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply]
    exact ComposableArrows.ext₀ rfl
  | succ m =>
    let v' : Fin (m + 3) → WalkingIso.{u} := fun k =>
      let j : Fin (m + 3) :=
        if k = 0 then (if i = 1 then 2 else 1)
        else if i = 0 then (if k = 1 then 2 else 1)
        else 0
      have h20 : (2 : Fin (m + 3)) ≠ 0 := Fin.ne_of_val_ne (by
        change 2 % (m + 3) ≠ 0; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have h21 : (2 : Fin (m + 3)) ≠ 1 := Fin.ne_of_val_ne (by
        change 2 % (m + 3) ≠ 1 % (m + 3)
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      have h10 : (1 : Fin (m + 3)) ≠ 0 := Fin.ne_of_val_ne (by
        change 1 % (m + 3) ≠ 0; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hji : j ≠ i := by
        dsimp only [j]; split_ifs with c1 c2 c3 c4 <;> intro heq
        · exact h21 (heq.trans c2)
        · exact c2 heq.symm
        · exact h20 (heq.trans c3)
        · exact h10 (heq.trans c3)
        · exact c3 heq.symm
      have hkj : k ≠ j := by
        dsimp only [j]; split_ifs with c1 c2 c3 c4 <;> intro heq
        · exact h20 (heq.symm.trans c1)
        · exact h10 (heq.symm.trans c1)
        · exact h21 (heq.symm.trans c4)
        · exact c4 heq
        · exact c1 heq
      let a : Fin (m + 2) :=
        if hlt : k < j then k.castPred (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last j)))
        else k.pred (fun h0 => hkj (by subst h0; exact (Fin.le_zero_iff.mp (not_lt.mp hlt)).symm))
      (SSet.yonedaEquiv (f j hji)).obj a
    let σ : coherentIso.{u} _⦋m + 2⦌ :=
      ComposableArrows.mkOfObjOfMapSucc v' (fun t => ⟨⟩)
    refine ⟨SSet.yonedaEquiv.symm σ, fun j hj => ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply]
    refine ComposableArrows.ext (fun a => ?_) (fun _ _ => Subsingleton.elim _ _)
    · change v' (j.succAbove a) = (SSet.yonedaEquiv (f j hj)).obj a
      let k : Fin (m + 3) := j.succAbove a
      let j0 : Fin (m + 3) :=
        if k = 0 then (if i = 1 then 2 else 1)
        else if i = 0 then (if k = 1 then 2 else 1)
        else 0
      have h20 : (2 : Fin (m + 3)) ≠ 0 := Fin.ne_of_val_ne (by
        change 2 % (m + 3) ≠ 0; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have h21 : (2 : Fin (m + 3)) ≠ 1 := Fin.ne_of_val_ne (by
        change 2 % (m + 3) ≠ 1 % (m + 3)
        rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]; omega)
      have h10 : (1 : Fin (m + 3)) ≠ 0 := Fin.ne_of_val_ne (by
        change 1 % (m + 3) ≠ 0; rw [Nat.mod_eq_of_lt (by omega)]; omega)
      have hj0i : j0 ≠ i := by
        dsimp only [j0]; split_ifs with c1 c2 c3 c4 <;> intro heq
        · exact h21 (heq.trans c2)
        · exact c2 heq.symm
        · exact h20 (heq.trans c3)
        · exact h10 (heq.trans c3)
        · exact c3 heq.symm
      have hkj0 : k ≠ j0 := by
        dsimp only [j0]; split_ifs with c1 c2 c3 c4 <;> intro heq
        · exact h20 (heq.symm.trans c1)
        · exact h10 (heq.symm.trans c1)
        · exact h21 (heq.symm.trans c4)
        · exact c4 heq
        · exact c1 heq
      let a0 : Fin (m + 2) :=
        if hlt : k < j0 then k.castPred (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last j0)))
        else k.pred (fun h0 => hkj0 (h0.trans (Fin.le_zero_iff.mp (h0 ▸ not_lt.mp hlt)).symm))
      have ha0 : j0.succAbove a0 = k := by
        dsimp only [a0]
        by_cases hlt : k < j0
        · rw [dif_pos hlt]
          exact Fin.succAbove_of_castSucc_lt j0 _ (Fin.lt_def.mpr (Fin.lt_def.mp hlt))
        · rw [dif_neg hlt]
          have hle : j0 ≤ (k.pred (fun h0 =>
              hkj0 (h0.trans (Fin.le_zero_iff.mp (h0 ▸ not_lt.mp hlt)).symm))).castSucc := by
            apply Fin.le_def.mpr
            have h1 : j0.1 ≤ k.1 := not_lt.mp hlt
            have h2 : k.1 ≠ j0.1 := fun h => hkj0 (Fin.ext h)
            change j0.1 ≤ k.1 - 1; omega
          exact (Fin.succAbove_of_le_castSucc j0 _ hle).trans (Fin.succ_pred k _)
      let vtx : Fin (m + 2) → ((⦋0⦌ : SimplexCategory) ⟶ ⦋m + 1⦌) :=
        fun b => SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ b
      have hcomm : vtx a0 ≫ SimplexCategory.δ j0 = vtx a ≫ SimplexCategory.δ j := by
        ext t : 3; exact ha0
      have hhorn :
          SSet.stdSimplex.map (vtx a0) ≫ horn.ι i j0 hj0i =
            SSet.stdSimplex.map (vtx a) ≫ horn.ι i j hj := by
        rw [← cancel_mono Λ[m + 2, i].ι, Category.assoc, Category.assoc,
          horn.ι_ι, horn.ι_ι]
        exact (SSet.stdSimplex.map_comp _ _).symm.trans
          ((congr_arg SSet.stdSimplex.map hcomm).trans (SSet.stdSimplex.map_comp _ _))
      have hfeq : SSet.stdSimplex.map (vtx a0) ≫ f j0 hj0i =
          SSet.stdSimplex.map (vtx a) ≫ f j hj := by
        rw [← hf.ι_desc j0 hj0i, ← hf.ι_desc j hj, ← Category.assoc, ← Category.assoc, hhorn]
      have hvtx : ∀ (b : Fin (m + 2)) (g : (Δ[m + 1] : SSet.{u}) ⟶ coherentIso.{u}),
          (SSet.yonedaEquiv (SSet.stdSimplex.map (vtx b) ≫ g)).obj 0 =
            (SSet.yonedaEquiv g).obj b := fun b g => by
        have h1 := SSet.yonedaEquiv_comp (SSet.stdSimplex.map (vtx b)) g
        have hn := ConcreteCategory.congr_hom (g.naturality (vtx b).op)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m + 1⦌))
        have hid : (SSet.stdSimplex.map (vtx b)).app (op ⦋0⦌)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌)) =
            (Δ[m + 1] : SSet.{u}).map (vtx b).op
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m + 1⦌)) := by
          apply SSet.stdSimplex.objEquiv.injective
          exact (Category.id_comp (vtx b)).trans (Category.comp_id (vtx b)).symm
        have heq : SSet.yonedaEquiv (SSet.stdSimplex.map (vtx b) ≫ g) =
            coherentIso.{u}.map (vtx b).op (SSet.yonedaEquiv g) :=
          h1.trans ((congr_arg (g.app (op ⦋0⦌)) hid).trans hn)
        exact congr_arg (fun c : coherentIso.{u} _⦋0⦌ => c.obj 0) heq
      have hobj := congr_arg
        (fun g : (Δ[0] : SSet.{u}) ⟶ coherentIso.{u} => (SSet.yonedaEquiv g).obj 0) hfeq
      rwa [hvtx, hvtx] at hobj

lemma redGen_le_generators : redGen.{u} ≤ markedAnodyneGenerators.{u} := by
  rintro _ _ _ ⟨⟨idx⟩⟩
  cases idx with
  | inl p => exact Or.inl ⟨p.1, p.2.1, p.2.2.1, p.2.2.2, rfl⟩
  | inr q =>
    cases q with
    | inl n => exact Or.inr (Or.inl ⟨n, rfl⟩)
    | inr r =>
      cases r with
      | inl _ => exact Or.inr (Or.inr (Or.inl gen3_compMarkedInclusion.{u}))
      | inr _ => exact Or.inr (Or.inr (Or.inr ⟨coherentIso.{u}, inferInstance, rfl⟩))

lemma countable_simplices_stdSimplex (n : ℕ) :
    Countable (Σ m : ℕ, (Δ[n] : SSet.{u}) _⦋m⦌) := by
  have hfin : ∀ m : ℕ, Finite ((Δ[n] : SSet.{u}) _⦋m⦌) := fun m =>
    Finite.of_equiv _ SSet.stdSimplex.objEquiv.symm
  exact inferInstance

lemma countable_simplices_subcomplex {X : SSet.{u}}
    (hX : Countable (Σ m : ℕ, X _⦋m⦌)) (A : X.Subcomplex) :
    Countable (Σ m : ℕ, (A : SSet.{u}) _⦋m⦌) := by
  have : ∀ m : ℕ, Countable (X _⦋m⦌) := fun m =>
    Function.Injective.countable (f := fun x : X _⦋m⦌ => (⟨m, x⟩ : Σ k, X _⦋k⦌))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  have : ∀ m : ℕ, Countable ((A : SSet.{u}) _⦋m⦌) := fun m => Subtype.countable
  exact inferInstance

lemma countable_simplices_coherentIso :
    Countable (Σ m : ℕ, coherentIso.{u} _⦋m⦌) := by
  have hfin : ∀ m : ℕ, Finite (coherentIso.{u} _⦋m⦌) := fun m => by
    refine Finite.of_injective
      (fun (c : coherentIso.{u} _⦋m⦌) (i : Fin (m + 1)) => WalkingIso.equivBool (c.obj i)) ?_
    intro c₁ c₂ h
    refine ComposableArrows.ext (fun i => WalkingIso.equivBool.injective (congr_fun h i)) ?_
    intro i _; apply Subsingleton.elim
  exact inferInstance

lemma countable_redSrc (idx : redIdx) :
    Countable (Σ m : ℕ, (redSrc.{u} idx).carrier _⦋m⦌) := by
  cases idx with
  | inl p => exact countable_simplices_subcomplex (countable_simplices_stdSimplex p.1) _
  | inr q =>
    cases q with
    | inl n => exact countable_simplices_subcomplex (countable_simplices_stdSimplex (n + 1)) _
    | inr r =>
      cases r with
      | inl _ => exact countable_simplices_stdSimplex 2
      | inr _ => exact countable_simplices_coherentIso

abbrev Aleph1Ord : Type u := (Cardinal.aleph.{u} 1).ord.ToType

lemma aleph1_ord_pos : (0 : Ordinal.{u}) < (Cardinal.aleph.{u} 1).ord :=
  Cardinal.ord_pos.mpr (lt_trans Cardinal.aleph0_pos Cardinal.aleph0_lt_aleph_one)

lemma aleph1_countable_bddAbove {ι : Type*} [Countable ι] (g : ι → Aleph1Ord.{u}) :
    ∃ B : Aleph1Ord.{u}, ∀ x : ι, g x ≤ B := by
  let e : Aleph1Ord.{u} ≃o Set.Iio (Cardinal.aleph.{u} 1).ord := Ordinal.ToType.mk.symm
  cases isEmpty_or_nonempty ι with
  | inl _ =>
    exact ⟨e.symm ⟨0, aleph1_ord_pos.{u}⟩, fun x => isEmptyElim x⟩
  | inr _ =>
    obtain ⟨f, hf⟩ := exists_surjective_nat ι
    let o : ULift.{u} ℕ → Ordinal.{u} := fun n => (e (g (f n.down))).1
    have hcard : Cardinal.mk (ULift.{u} ℕ) < Cardinal.aleph.{u} 1 := by
      rw [Cardinal.mk_uLift, Cardinal.mk_nat, Cardinal.lift_aleph0]
      exact Cardinal.aleph0_lt_aleph_one
    have hsup : iSup o < (Cardinal.aleph.{u} 1).ord :=
      Ordinal.iSup_lt_of_lt_cof (by
        rw [Cardinal.isRegular_aleph_one.cof_ord]; exact hcard)
        (fun n => (e (g (f n.down))).2)
    refine ⟨e.symm ⟨iSup o, hsup⟩, fun x => ?_⟩
    rcases hf x with ⟨n, rfl⟩
    rw [← e.le_iff_le, OrderIso.apply_symm_apply]
    exact Subtype.mk_le_mk.mpr (le_ciSup (Ordinal.bddAbove_of_small) (ULift.up n))

lemma preservesColimit_aleph1_of_countable (A : MarkedSSet.{u})
    (hA : Countable (Σ m : ℕ, A.carrier _⦋m⦌)) (F : Aleph1Ord.{u} ⥤ MarkedSSet.{u}) :
    PreservesColimit F (coyoneda.obj (op A)) := by
  have : ∀ m : ℕ, Countable (A.carrier _⦋m⦌) := fun m =>
    Function.Injective.countable (f := fun x : A.carrier _⦋m⦌ => (⟨m, x⟩ : Σ k, A.carrier _⦋k⦌))
      (fun _ _ h => eq_of_heq (Sigma.mk.inj h).2)
  have : Nonempty Aleph1Ord.{u} := ⟨Ordinal.ToType.mk ⟨0, aleph1_ord_pos.{u}⟩⟩
  refine preservesColimit_of_preserves_colimit_cocone (markedColimitIsColimit F) ?_
  refine Types.FilteredColimit.isColimitOf' (F ⋙ coyoneda.obj (op A))
      ((coyoneda.obj (op A)).mapCocone (markedColimitCocone F)) ?_ ?_
  · intro (φ : A ⟶ markedColimit F)
    let G := F ⋙ forgetMarking
    have hsurj : ∀ (p : Σ m : ℕ, A.carrier _⦋m⦌),
        ∃ (j : Aleph1Ord.{u}) (y : (F.obj j).carrier _⦋p.1⦌),
          (colimit.ι G j).app (op ⦋p.1⦌) y = φ.hom.app (op ⦋p.1⦌) p.2 := fun p =>
      Types.jointly_surjective (G ⋙ (evaluation _ _).obj (op ⦋p.1⦌))
        (isColimitOfPreserves ((evaluation _ _).obj (op ⦋p.1⦌)) (colimit.isColimit G))
        (φ.hom.app (op ⦋p.1⦌) p.2)
    obtain ⟨B₁, hB₁⟩ := aleph1_countable_bddAbove (fun p => (hsurj p).choose)
    let liftAt : (m : ℕ) → (x : A.carrier _⦋m⦌) → (F.obj B₁).carrier _⦋m⦌ := fun m x =>
      (F.map (homOfLE (hB₁ ⟨m, x⟩))).hom.app (op ⦋m⦌) (hsurj ⟨m, x⟩).choose_spec.choose
    have hliftAt : ∀ (m : ℕ) (x : A.carrier _⦋m⦌),
        (colimit.ι G B₁).app (op ⦋m⦌) (liftAt m x) = φ.hom.app (op ⦋m⦌) x := by
      intro m x
      dsimp only [liftAt]
      change ((G.map (homOfLE (hB₁ ⟨m, x⟩)) ≫ colimit.ι G B₁).app (op ⦋m⦌)) _ = _
      rw [colimit.w]
      exact (hsurj ⟨m, x⟩).choose_spec.choose_spec
    let NatIdx := Σ (m k : ℕ) (θ : (⦋k⦌ : SimplexCategory) ⟶ ⦋m⦌), A.carrier _⦋m⦌
    have _ : Countable NatIdx := by
      have : ∀ m k : ℕ, Finite ((⦋k⦌ : SimplexCategory) ⟶ ⦋m⦌) := fun m k =>
        Finite.of_injective (fun θ : (⦋k⦌ : SimplexCategory) ⟶ ⦋m⦌ => (θ.toOrderHom : _ → _))
          (fun _ _ h => by ext i : 3; exact congr_fun h i)
      exact inferInstance
    have hnatEq : ∀ q : NatIdx,
        ∃ (j : Aleph1Ord.{u}) (hle : B₁ ≤ j),
          (F.map (homOfLE hle)).hom.app (op ⦋q.2.1⦌)
              (liftAt q.2.1 (A.carrier.map q.2.2.1.op q.2.2.2)) =
            (F.map (homOfLE hle)).hom.app (op ⦋q.2.1⦌)
              ((F.obj B₁).carrier.map q.2.2.1.op (liftAt q.1 q.2.2.2)) := by
      intro ⟨m, k, θ, x⟩
      have hcol :
          (colimit.ι G B₁).app (op ⦋k⦌) (liftAt k (A.carrier.map θ.op x)) =
            (colimit.ι G B₁).app (op ⦋k⦌) ((F.obj B₁).carrier.map θ.op (liftAt m x)) := by
        rw [hliftAt]
        have hn1 := ConcreteCategory.congr_hom (φ.hom.naturality θ.op) x
        have hn2 := ConcreteCategory.congr_hom ((colimit.ι G B₁).naturality θ.op) (liftAt m x)
        change φ.hom.app (op ⦋k⦌) (A.carrier.map θ.op x) = _
        exact hn1.trans ((congr_arg _ (hliftAt m x).symm).trans hn2.symm)
      have hfilt := (Types.FilteredColimit.isColimit_eq_iff (G ⋙ (evaluation _ _).obj (op ⦋k⦌))
        (isColimitOfPreserves ((evaluation _ _).obj (op ⦋k⦌)) (colimit.isColimit G))).mp hcol
      rcases hfilt with ⟨j, f₁, f₂, hfj⟩
      have hle : B₁ ≤ j := leOfHom f₁
      have hf1 : f₁ = homOfLE hle := Subsingleton.elim _ _
      have hf2 : f₂ = homOfLE hle := Subsingleton.elim _ _
      subst hf1; subst hf2
      exact ⟨j, hle, hfj⟩
    obtain ⟨B₂, hB₂⟩ := aleph1_countable_bddAbove (fun q : NatIdx => (hnatEq q).choose)
    let B₂' : Aleph1Ord.{u} := max B₁ B₂
    have hB₁₂ : B₁ ≤ B₂' := le_max_left _ _
    have _ : Countable A.marked := Subtype.countable
    have hmarkEq : ∀ e : A.marked,
        ∃ (j : Aleph1Ord.{u}) (hle : B₂' ≤ j),
          (F.map (homOfLE (le_trans hB₁₂ hle))).hom.app (op ⦋1⦌) (liftAt 1 e.1) ∈
            (F.obj j).marked := by
      intro ⟨e, he⟩
      have hm := φ.map_marked he
      rcases hm with ⟨x₀, hx₀⟩ | ⟨j₀, e₀, he₀, hje₀⟩
      · rcases Types.jointly_surjective (G ⋙ (evaluation _ _).obj (op ⦋0⦌))
          (isColimitOfPreserves ((evaluation _ _).obj (op ⦋0⦌)) (colimit.isColimit G)) x₀
          with ⟨j₀, y₀, rfl⟩
        let j₁ := max B₂' j₀
        have hcol :
            (colimit.ι G j₁).app (op ⦋1⦌)
                ((F.map (homOfLE (le_trans hB₁₂ (le_max_left B₂' j₀)))).hom.app (op ⦋1⦌)
                  (liftAt 1 e)) =
              (colimit.ι G j₁).app (op ⦋1⦌)
                ((F.obj j₁).carrier.σ 0
                  ((F.map (homOfLE (le_max_right B₂' j₀))).hom.app (op ⦋0⦌) y₀)) := by
          have hL : (colimit.ι G j₁).app (op ⦋1⦌)
              ((F.map (homOfLE (le_trans hB₁₂ (le_max_left B₂' j₀)))).hom.app (op ⦋1⦌)
                (liftAt 1 e)) = φ.hom.app (op ⦋1⦌) e := by
            change ((G.map _ ≫ colimit.ι G j₁).app (op ⦋1⦌)) (liftAt 1 e) = _
            rw [colimit.w]; exact hliftAt 1 e
          rw [hL, ← hx₀]
          have hn := ConcreteCategory.congr_hom
            ((colimit.ι G j₁).naturality (SimplexCategory.σ (n := 0) 0).op)
            ((F.map (homOfLE (le_max_right B₂' j₀))).hom.app (op ⦋0⦌) y₀)
          refine (congr_arg ((colimit G).σ 0) ?_).trans hn.symm
          change _ = ((G.map (homOfLE (le_max_right B₂' j₀)) ≫ colimit.ι G j₁).app (op ⦋0⦌)) y₀
          rw [colimit.w]; rfl
        rcases (Types.FilteredColimit.isColimit_eq_iff (G ⋙ (evaluation _ _).obj (op ⦋1⦌))
          (isColimitOfPreserves ((evaluation _ _).obj (op ⦋1⦌)) (colimit.isColimit G))).mp hcol
          with ⟨j₂, f₁, f₂, hfj⟩
        have hj₁₂ : j₁ ≤ j₂ := leOfHom f₁
        have hB₂j₂ : B₂' ≤ j₂ := le_trans (le_max_left _ _) hj₁₂
        refine ⟨j₂, hB₂j₂, ?_⟩
        have hcomp :
            (F.map (homOfLE (le_trans hB₁₂ hB₂j₂))).hom.app (op ⦋1⦌) (liftAt 1 e) =
              (F.map f₂).hom.app (op ⦋1⦌)
                ((F.obj j₁).carrier.σ 0
                  ((F.map (homOfLE (le_max_right B₂' j₀))).hom.app (op ⦋0⦌) y₀)) := by
          have : F.map (homOfLE (le_trans hB₁₂ hB₂j₂)) =
              F.map (homOfLE (le_trans hB₁₂ (le_max_left B₂' j₀))) ≫ F.map f₁ := by
            rw [← F.map_comp]; rfl
          rw [this]; exact hfj
        rw [hcomp]
        exact (F.map f₂).map_marked ((F.obj j₁).deg_mem _)
      · let j₁ := max B₂' j₀
        have hcol :
            (colimit.ι G j₁).app (op ⦋1⦌)
                ((F.map (homOfLE (le_trans hB₁₂ (le_max_left B₂' j₀)))).hom.app (op ⦋1⦌)
                  (liftAt 1 e)) =
              (colimit.ι G j₁).app (op ⦋1⦌)
                ((F.map (homOfLE (le_max_right B₂' j₀))).hom.app (op ⦋1⦌) e₀) := by
          change ((G.map _ ≫ colimit.ι G j₁).app (op ⦋1⦌)) (liftAt 1 e) =
            ((G.map _ ≫ colimit.ι G j₁).app (op ⦋1⦌)) e₀
          rw [colimit.w, colimit.w, hliftAt 1 e, hje₀]
        rcases (Types.FilteredColimit.isColimit_eq_iff (G ⋙ (evaluation _ _).obj (op ⦋1⦌))
          (isColimitOfPreserves ((evaluation _ _).obj (op ⦋1⦌)) (colimit.isColimit G))).mp hcol
          with ⟨j₂, f₁, f₂, hfj⟩
        have hB₂j₂ : B₂' ≤ j₂ := le_trans (le_max_left _ _) (leOfHom f₁)
        refine ⟨j₂, hB₂j₂, ?_⟩
        have hcomp :
            (F.map (homOfLE (le_trans hB₁₂ hB₂j₂))).hom.app (op ⦋1⦌) (liftAt 1 e) =
              (F.map f₂).hom.app (op ⦋1⦌)
                ((F.map (homOfLE (le_max_right B₂' j₀))).hom.app (op ⦋1⦌) e₀) := by
          have : F.map (homOfLE (le_trans hB₁₂ hB₂j₂)) =
              F.map (homOfLE (le_trans hB₁₂ (le_max_left B₂' j₀))) ≫ F.map f₁ := by
            rw [← F.map_comp]; rfl
          rw [this]; exact hfj
        rw [hcomp]
        exact (F.map f₂).map_marked ((F.map _).map_marked he₀)
    obtain ⟨B₃, hB₃⟩ := aleph1_countable_bddAbove (fun e : A.marked => (hmarkEq e).choose)
    let B : Aleph1Ord.{u} := max B₂' B₃
    have hB₁B : B₁ ≤ B := le_trans hB₁₂ (le_max_left _ _)
    let ψHom : A.carrier ⟶ (F.obj B).carrier :=
      { app := fun m => TypeCat.ofHom fun x =>
          (F.map (homOfLE hB₁B)).hom.app (op ⦋m.unop.len⦌) (liftAt m.unop.len x)
        naturality := by
          rintro ⟨m⟩ ⟨k⟩ θ
          induction m using SimplexCategory.rec with | _ m =>
          induction k using SimplexCategory.rec with | _ k =>
          ext x
          let q : NatIdx := ⟨m, k, θ.unop, x⟩
          let jq := (hnatEq q).choose
          have hB₁jq : B₁ ≤ jq := (hnatEq q).choose_spec.choose
          have hjqB : jq ≤ B := le_trans (hB₂ q) (le_trans (le_max_right _ _) (le_max_left _ _))
          have heq : (F.map (homOfLE hjqB)).hom.app (op ⦋k⦌)
              ((F.map (homOfLE hB₁jq)).hom.app (op ⦋k⦌) (liftAt k (A.carrier.map θ.unop.op x))) =
              (F.map (homOfLE hjqB)).hom.app (op ⦋k⦌)
                ((F.map (homOfLE hB₁jq)).hom.app (op ⦋k⦌)
                  ((F.obj B₁).carrier.map θ.unop.op (liftAt m x))) :=
            congr_arg ((F.map (homOfLE hjqB)).hom.app (op ⦋k⦌)) (hnatEq q).choose_spec.choose_spec
          have hcomp : F.map (homOfLE hB₁B) = F.map (homOfLE hB₁jq) ≫ F.map (homOfLE hjqB) := by
            rw [← F.map_comp]; rfl
          change (F.map (homOfLE hB₁B)).hom.app (op ⦋k⦌) (liftAt k (A.carrier.map θ.unop.op x)) =
            (F.obj B).carrier.map θ.unop.op ((F.map (homOfLE hB₁B)).hom.app (op ⦋m⦌) (liftAt m x))
          have hnatB : (F.map (homOfLE hB₁B)).hom.app (op ⦋k⦌)
              ((F.obj B₁).carrier.map θ.unop.op (liftAt m x)) =
              (F.obj B).carrier.map θ.unop.op
                ((F.map (homOfLE hB₁B)).hom.app (op ⦋m⦌) (liftAt m x)) :=
            ConcreteCategory.congr_hom
              ((F.map (homOfLE hB₁B)).hom.naturality θ.unop.op) (liftAt m x)
          have hstep1 : (F.map (homOfLE hB₁B)).hom.app (op ⦋k⦌)
              (liftAt k (A.carrier.map θ.unop.op x)) =
              (F.map (homOfLE hB₁B)).hom.app (op ⦋k⦌)
                ((F.obj B₁).carrier.map θ.unop.op (liftAt m x)) := by
            rw [hcomp]; exact heq
          exact hstep1.trans hnatB }
    let ψ : A ⟶ F.obj B :=
      { hom := ψHom
        map_marked := fun e he => by
          let je := (hmarkEq ⟨e, he⟩).choose
          have hB₂je : B₂' ≤ je := (hmarkEq ⟨e, he⟩).choose_spec.choose
          have hjeB : je ≤ B := le_trans (hB₃ ⟨e, he⟩) (le_max_right _ _)
          have hmem := (F.map (homOfLE hjeB)).map_marked (hmarkEq ⟨e, he⟩).choose_spec.choose_spec
          have hcomp : F.map (homOfLE hB₁B) =
              F.map (homOfLE (le_trans hB₁₂ hB₂je)) ≫ F.map (homOfLE hjeB) := by
            rw [← F.map_comp]; rfl
          change (F.map (homOfLE hB₁B)).hom.app (op ⦋1⦌) (liftAt 1 e) ∈ (F.obj B).marked
          rw [hcomp]
          exact hmem }
    refine ⟨B, ψ, (markedHom_ext ?_).symm⟩
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ m =>
    change ((G.map (homOfLE hB₁B) ≫ colimit.ι G B).app (op ⦋m⦌)) (liftAt m x) =
      φ.hom.app (op ⦋m⦌) x
    rw [colimit.w]
    exact hliftAt m x
  · intro j ψ₁ ψ₂ hψ
    let G := F ⋙ forgetMarking
    have hsurj : ∀ (p : Σ m : ℕ, A.carrier _⦋m⦌),
        ∃ (k : Aleph1Ord.{u}) (hle : j ≤ k),
          (F.map (homOfLE hle)).hom.app (op ⦋p.1⦌) (ψ₁.hom.app (op ⦋p.1⦌) p.2) =
            (F.map (homOfLE hle)).hom.app (op ⦋p.1⦌) (ψ₂.hom.app (op ⦋p.1⦌) p.2) := by
      intro ⟨m, x⟩
      have hcol : (colimit.ι G j).app (op ⦋m⦌) (ψ₁.hom.app (op ⦋m⦌) x) =
          (colimit.ι G j).app (op ⦋m⦌) (ψ₂.hom.app (op ⦋m⦌) x) :=
        ConcreteCategory.congr_hom (NatTrans.congr_app (congr_arg MarkedHom.hom hψ) (op ⦋m⦌)) x
      rcases (Types.FilteredColimit.isColimit_eq_iff (G ⋙ (evaluation _ _).obj (op ⦋m⦌))
        (isColimitOfPreserves ((evaluation _ _).obj (op ⦋m⦌)) (colimit.isColimit G))).mp hcol
        with ⟨k, f₁, f₂, hfk⟩
      have hjk : j ≤ k := leOfHom f₁
      have hf1 : f₁ = homOfLE hjk := Subsingleton.elim _ _
      have hf2 : f₂ = homOfLE hjk := Subsingleton.elim _ _
      subst hf1; subst hf2
      exact ⟨k, hjk, hfk⟩
    obtain ⟨B₀, hB₀⟩ := aleph1_countable_bddAbove (fun p => (hsurj p).choose)
    let B := max j B₀
    refine ⟨B, homOfLE (le_max_left j B₀), markedHom_ext ?_⟩
    ext ⟨m⟩ x
    induction m using SimplexCategory.rec with | _ m =>
    let p : Σ n : ℕ, A.carrier _⦋n⦌ := ⟨m, x⟩
    let kp := (hsurj p).choose
    have hjkp : j ≤ kp := (hsurj p).choose_spec.choose
    have hkpB : kp ≤ B := le_trans (hB₀ p) (le_max_right j B₀)
    have hcomp : F.map (homOfLE (le_max_left j B₀)) =
        F.map (homOfLE hjkp) ≫ F.map (homOfLE hkpB) := by
      rw [← F.map_comp]; rfl
    change (ψ₁ ≫ F.map (homOfLE (le_max_left j B₀))).hom.app (op ⦋m⦌) x =
      (ψ₂ ≫ F.map (homOfLE (le_max_left j B₀))).hom.app (op ⦋m⦌) x
    rw [hcomp]
    exact congr_arg ((F.map (homOfLE hkpB)).hom.app (op ⦋m⦌)) (hsurj p).choose_spec.choose_spec

lemma redGen_llp_rlp_le_isMarkedAnodyne : redGen.{u}.rlp.llp ≤ IsMarkedAnodyne.{u} := by
  have _ : Fact (Cardinal.aleph.{u} 1).IsRegular := ⟨Cardinal.isRegular_aleph_one⟩
  let eOrd : Aleph1Ord.{u} ≃o Set.Iio (Cardinal.aleph.{u} 1).ord := Ordinal.ToType.mk.symm
  let _ : OrderBot Aleph1Ord.{u} :=
    { bot := eOrd.symm ⟨0, aleph1_ord_pos.{u}⟩
      bot_le := fun a => by
        rw [← eOrd.le_iff_le, OrderIso.apply_symm_apply]
        exact Subtype.mk_le_mk.mpr bot_le }
  have _ : MorphismProperty.IsSmall.{u} redGen.{u} :=
    MorphismProperty.isSmall_ofHoms.{u} (fun idx : ULift.{u} redIdx => redHom.{u} idx.down)
  have _ : IsCardinalForSmallObjectArgument.{u} redGen.{u} (Cardinal.aleph.{u} 1) :=
    { preservesColimit := fun i hi _ hf => by
        rcases hi with ⟨⟨idx⟩⟩
        exact preservesColimit_aleph1_of_countable (redSrc.{u} idx) (countable_redSrc idx) hf.F }
  rw [SmallObject.llp_rlp_of_isCardinalForSmallObjectArgument redGen.{u} (Cardinal.aleph.{u} 1)]
  refine le_sInf ?_
  rintro W ⟨hW, hgen⟩
  have : W.IsStableUnderCobaseChange := hW.2.1
  have : W.IsStableUnderTransfiniteComposition.{u} := hW.2.2.1
  have : W.IsStableUnderRetracts := hW.2.2.2
  have : W.IsStableUnderCoproducts.{u} := isWeaklySaturated_coproducts hW
  have hI : redGen.{u} ≤ W := redGen_le_generators.trans hgen
  have hcop : coproducts.{u} redGen.{u} ≤ W :=
    (coproducts_monotone hI).trans W.coproducts_le
  have hpo : (coproducts.{u} redGen.{u}).pushouts ≤ W :=
    (pushouts_monotone hcop).trans W.pushouts_le
  have htc : transfiniteCompositions.{u} (coproducts.{u} redGen.{u}).pushouts ≤ W :=
    (transfiniteCompositions_monotone hpo).trans W.transfiniteCompositions_le
  exact (retracts_monotone htc).trans W.retracts_le

end SmallObjectMarked

section JoyalSpecialOuterHorn

lemma scHom_apply {a b : SimplexCategory} {f g : a ⟶ b} (h : f = g) (t : Fin (a.len + 1)) :
    f.toOrderHom t = g.toOrderHom t := by rw [h]

def joinMapHom {a b : ℕ} (φ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) (r : ℕ) :
    (⦋a + 1 + r⦌ : SimplexCategory) ⟶ ⦋b + 1 + r⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun (t : Fin (a + 1 + r + 1)) =>
        if ht : t.1 ≤ a then
          ⟨(φ.toOrderHom ⟨t.1, Nat.lt_succ_of_le ht⟩).1,
            lt_of_lt_of_le (φ.toOrderHom ⟨t.1, Nat.lt_succ_of_le ht⟩).2
              (by change b + 1 ≤ b + 1 + r + 1; omega)⟩
        else
          ⟨b + 1 + (t.1 - (a + 1)),
            by have : t.1 < a + 1 + r + 1 := t.2; change _ < b + 1 + r + 1; omega⟩
      monotone' := by
        intro (x : Fin (a + 1 + r + 1)) (y : Fin (a + 1 + r + 1)) hxy
        have hle : x.1 ≤ y.1 := hxy
        dsimp only
        split_ifs with hx hy hy
        · exact Fin.le_def.mpr (φ.toOrderHom.monotone
            (show (⟨x.1, _⟩ : Fin (a + 1)) ≤ ⟨y.1, _⟩ from hle))
        · have : (φ.toOrderHom ⟨x.1, Nat.lt_succ_of_le hx⟩).1 < b + 1 :=
            (φ.toOrderHom ⟨x.1, Nat.lt_succ_of_le hx⟩).2
          exact Fin.le_def.mpr (by dsimp; omega)
        · omega
        · exact Fin.le_def.mpr (by dsimp; omega) }

lemma scCast_def_aux {a b : ℕ} (h : a = b) (t : Fin (a + 1)) : t.1 < b + 1 :=
  h ▸ t.2

def scCast {a b : ℕ} (h : a = b) : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun (t : Fin (a + 1)) => ⟨t.1, scCast_def_aux h t⟩
      monotone' := fun _ _ hab => hab }

lemma sc_hom_zero_ext {a : ℕ} (f g : (⦋a⦌ : SimplexCategory) ⟶ ⦋0⦌) : f = g :=
  SimplexCategory.Hom.ext_iff.mpr (OrderHom.ext _ _ (funext fun x => Fin.ext (by
    have h1 : (f.toOrderHom x).1 < 1 := (f.toOrderHom x).2
    have h2 : (g.toOrderHom x).1 < 1 := (g.toOrderHom x).2
    omega)))

lemma delta_val_lt {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) (h : a.1 < i.1) :
    ((SimplexCategory.δ i).toOrderHom a).1 = a.1 := by
  change (i.succAbove a).1 = a.1
  rw [Fin.succAbove_of_castSucc_lt i a (Fin.lt_def.mpr h)]; rfl

lemma delta_val_ge {n : ℕ} (i : Fin (n + 2)) (a : Fin (n + 1)) (h : i.1 ≤ a.1) :
    ((SimplexCategory.δ i).toOrderHom a).1 = a.1 + 1 := by
  change (i.succAbove a).1 = a.1 + 1
  rw [Fin.succAbove_of_le_castSucc i a (Fin.le_def.mpr h)]; rfl

lemma nat_δ {E B : SSet.{u}} (p : E ⟶ B) {n : ℕ} (i : Fin (n + 2)) (x : E _⦋n + 1⦌) :
    B.δ i (p.app (op ⦋n + 1⦌) x) = p.app (op ⦋n⦌) (E.δ i x) :=
  (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ i).op) x).symm

lemma joinMapHom_val_le {a b : ℕ} (φ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) (r : ℕ)
    (t : Fin (a + 1 + r + 1)) (ht : t.1 ≤ a) :
    ((joinMapHom φ r).toOrderHom t).1 = (φ.toOrderHom ⟨t.1, Nat.lt_succ_of_le ht⟩).1 := by
  unfold joinMapHom
  change (if h : t.1 ≤ a then (⟨(φ.toOrderHom ⟨t.1, Nat.lt_succ_of_le h⟩).1,
    _⟩ : Fin (b + 1 + r + 1))
    else ⟨b + 1 + (t.1 - (a + 1)), _⟩).1 = _
  rw [dif_pos ht]

lemma joinMapHom_val_gt {a b : ℕ} (φ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) (r : ℕ)
    (t : Fin (a + 1 + r + 1)) (ht : ¬ t.1 ≤ a) :
    ((joinMapHom φ r).toOrderHom t).1 = b + 1 + (t.1 - (a + 1)) := by
  unfold joinMapHom
  change (if h : t.1 ≤ a then (⟨(φ.toOrderHom ⟨t.1, Nat.lt_succ_of_le h⟩).1,
    _⟩ : Fin (b + 1 + r + 1))
    else ⟨b + 1 + (t.1 - (a + 1)), _⟩).1 = _
  rw [dif_neg ht]

lemma joinMapHom_id (a r : ℕ) : joinMapHom (𝟙 ⦋a⦌) r = 𝟙 ⦋a + 1 + r⦌ := by
  ext (t : Fin (a + 1 + r + 1)) : 3
  apply Fin.ext
  change ((joinMapHom (𝟙 ⦋a⦌) r).toOrderHom t).1 = t.1
  by_cases ht : t.1 ≤ a
  · rw [joinMapHom_val_le _ _ _ ht]; rfl
  · rw [joinMapHom_val_gt _ _ _ ht]; omega

lemma joinMapHom_comp {a b c : ℕ} (φ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (ψ : (⦋b⦌ : SimplexCategory) ⟶ ⦋c⦌) (r : ℕ) :
    joinMapHom (φ ≫ ψ) r = joinMapHom φ r ≫ joinMapHom ψ r := by
  ext (t : Fin (a + 1 + r + 1)) : 3
  apply Fin.ext
  change ((joinMapHom (φ ≫ ψ) r).toOrderHom t).1 =
    ((joinMapHom ψ r).toOrderHom ((joinMapHom φ r).toOrderHom t)).1
  by_cases ht : t.1 ≤ a
  · have hφ : ((joinMapHom φ r).toOrderHom t).1 ≤ b := by
      rw [joinMapHom_val_le _ _ _ ht]
      have : (φ.toOrderHom ⟨t.1, Nat.lt_succ_of_le ht⟩).1 < b + 1 :=
        (φ.toOrderHom ⟨t.1, Nat.lt_succ_of_le ht⟩).2
      omega
    rw [joinMapHom_val_le _ _ _ ht, joinMapHom_val_le _ _ _ hφ]
    exact congr_arg (fun u : Fin (b + 1) => (ψ.toOrderHom u).1)
      (Fin.ext (joinMapHom_val_le φ r t ht).symm)
  · have hnb : ¬ ((joinMapHom φ r).toOrderHom t).1 ≤ b := by
      rw [joinMapHom_val_gt _ _ _ ht]; omega
    rw [joinMapHom_val_gt _ _ _ ht, joinMapHom_val_gt _ _ _ hnb, joinMapHom_val_gt _ _ _ ht]
    omega

def rightIncl (k r : ℕ) : (⦋r⦌ : SimplexCategory) ⟶ ⦋k + 1 + r⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun (j : Fin (r + 1)) => ⟨k + 1 + j.1, by
        have : j.1 < r + 1 := j.2
        change _ < k + 1 + r + 1; omega⟩
      monotone' := fun _ _ h => Fin.le_def.mpr (by have : _ ≤ _ := h; dsimp; omega) }

def joinRightHom (k : ℕ) {d r : ℕ} (γ : (⦋d⦌ : SimplexCategory) ⟶ ⦋r⦌) :
    (⦋k + 1 + d⦌ : SimplexCategory) ⟶ ⦋k + 1 + r⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun (t : Fin (k + 1 + d + 1)) =>
        if ht : t.1 ≤ k then ⟨t.1, by change _ < k + 1 + r + 1; omega⟩
        else
          have htd : t.1 - (k + 1) < d + 1 := by have : t.1 < k + 1 + d + 1 := t.2; omega
          ⟨k + 1 + (γ.toOrderHom ⟨t.1 - (k + 1), htd⟩).1, by
            have h2 : (γ.toOrderHom ⟨t.1 - (k + 1), htd⟩).1 < r + 1 :=
              (γ.toOrderHom ⟨t.1 - (k + 1), htd⟩).2
            change _ < k + 1 + r + 1; omega⟩
      monotone' := by
        intro (x : Fin (k + 1 + d + 1)) (y : Fin (k + 1 + d + 1)) hxy
        have hle : x.1 ≤ y.1 := hxy
        dsimp only
        by_cases hx : x.1 ≤ k
        · rw [dif_pos hx]
          by_cases hy : y.1 ≤ k
          · rw [dif_pos hy]; exact Fin.le_def.mpr hle
          · rw [dif_neg hy]; exact Fin.le_def.mpr (by dsimp; omega)
        · have hy : ¬ y.1 ≤ k := by omega
          rw [dif_neg hx, dif_neg hy]
          have hxd : x.1 - (k + 1) < d + 1 := by have : x.1 < k + 1 + d + 1 := x.2; omega
          have hyd : y.1 - (k + 1) < d + 1 := by have : y.1 < k + 1 + d + 1 := y.2; omega
          have hm : (γ.toOrderHom ⟨x.1 - (k + 1), hxd⟩).1 ≤
              (γ.toOrderHom ⟨y.1 - (k + 1), hyd⟩).1 :=
            γ.toOrderHom.monotone (Fin.le_def.mpr (by dsimp; omega))
          exact Fin.le_def.mpr (by dsimp; omega) }

lemma rightIncl_val (k r : ℕ) (j : Fin (r + 1)) :
    ((rightIncl k r).toOrderHom j).1 = k + 1 + j.1 := rfl

lemma joinRightHom_val_le (k : ℕ) {d r : ℕ} (γ : (⦋d⦌ : SimplexCategory) ⟶ ⦋r⦌)
    (t : Fin (k + 1 + d + 1)) (ht : t.1 ≤ k) :
    ((joinRightHom k γ).toOrderHom t).1 = t.1 := by
  unfold joinRightHom
  change (if h : t.1 ≤ k then (⟨t.1, _⟩ : Fin (k + 1 + r + 1)) else ⟨k + 1 + _, _⟩).1 = t.1
  rw [dif_pos ht]

lemma joinRightHom_val_gt (k : ℕ) {d r : ℕ} (γ : (⦋d⦌ : SimplexCategory) ⟶ ⦋r⦌)
    (t : Fin (k + 1 + d + 1)) (ht : ¬ t.1 ≤ k)
    (htd : t.1 - (k + 1) < d + 1 := by have : t.1 < k + 1 + d + 1 := t.2; omega) :
    ((joinRightHom k γ).toOrderHom t).1 = k + 1 + (γ.toOrderHom ⟨t.1 - (k + 1), htd⟩).1 := by
  unfold joinRightHom
  change (if h : t.1 ≤ k then (⟨t.1, _⟩ : Fin (k + 1 + r + 1)) else ⟨k + 1 + _, _⟩).1 = _
  rw [dif_neg ht]

def joinSub (k : ℕ) {r : ℕ} (B : (Δ[r] : SSet.{u}).Subcomplex) :
    (Δ[k + 1 + r] : SSet.{u}).Subcomplex where
  obj m :=
    { x | ∀ (d : ℕ) (ι : (⦋d⦌ : SimplexCategory) ⟶ m.unop)
        (β : (⦋d⦌ : SimplexCategory) ⟶ ⦋r⦌),
        ι ≫ SSet.stdSimplex.objEquiv x = β ≫ rightIncl k r →
          SSet.stdSimplex.objEquiv.symm β ∈ B.obj (op ⦋d⦌) }
  map φ x hx d ι β h :=
    hx d (ι ≫ φ.unop) β (by
      rw [Category.assoc]
      have : SSet.stdSimplex.objEquiv ((Δ[k + 1 + r] : SSet.{u}).map φ x) =
          φ.unop ≫ SSet.stdSimplex.objEquiv x := rfl
      exact this ▸ h)

lemma mem_joinSub_iff {k r m : ℕ} {B : (Δ[r] : SSet.{u}).Subcomplex}
    (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋k + 1 + r⦌) :
    SSet.stdSimplex.objEquiv.symm α ∈ (joinSub k B).obj (op ⦋m⦌) ↔
      ∀ (d : ℕ) (ι : (⦋d⦌ : SimplexCategory) ⟶ ⦋m⦌) (β : (⦋d⦌ : SimplexCategory) ⟶ ⦋r⦌),
        ι ≫ α = β ≫ rightIncl k r → SSet.stdSimplex.objEquiv.symm β ∈ B.obj (op ⦋d⦌) := by
  simp [joinSub]

lemma rightPart_decomp {k r m : ℕ} (α : (⦋m⦌ : SimplexCategory) ⟶ ⦋k + 1 + r⦌)
    (hex : ∃ i : Fin (m + 1), k < (α.toOrderHom i).1) :
    ∃ (d : ℕ) (ι : (⦋d⦌ : SimplexCategory) ⟶ ⦋m⦌) (β : (⦋d⦌ : SimplexCategory) ⟶ ⦋r⦌),
      ι ≫ α = β ≫ rightIncl k r ∧
        ∀ i : Fin (m + 1), k < (α.toOrderHom i).1 → i ∈ Set.range ι.toOrderHom := by
  let P : ℕ → Prop := fun s => ∃ hs : s < m + 1, k < (α.toOrderHom ⟨s, hs⟩).1
  have hP : ∃ s, P s := let ⟨i, hi⟩ := hex; ⟨i.1, i.2, hi⟩
  classical
  let s := Nat.find hP
  have hs : s < m + 1 := (Nat.find_spec hP).1
  have hks : k < (α.toOrderHom ⟨s, hs⟩).1 := (Nat.find_spec hP).2
  let d := m - s
  have hsd : ∀ t : Fin (d + 1), s + t.1 < m + 1 := fun t => by omega
  have hgt : ∀ t : Fin (d + 1), k < (α.toOrderHom ⟨s + t.1, hsd t⟩).1 := fun t =>
    lt_of_lt_of_le hks (α.toOrderHom.monotone (Fin.le_def.mpr (Nat.le_add_right s t.1)))
  let ι : (⦋d⦌ : SimplexCategory) ⟶ ⦋m⦌ :=
    SimplexCategory.Hom.mk
      { toFun := fun t => ⟨s + t.1, hsd t⟩
        monotone' := fun _ _ h => Fin.le_def.mpr (by have : _ ≤ _ := h; dsimp; omega) }
  let β : (⦋d⦌ : SimplexCategory) ⟶ ⦋r⦌ :=
    SimplexCategory.Hom.mk
      { toFun := fun (t : Fin (d + 1)) => ⟨(α.toOrderHom (ι.toOrderHom t)).1 - (k + 1), by
          have h1 : (α.toOrderHom (ι.toOrderHom t)).1 < k + 1 + r + 1 :=
            (α.toOrderHom (ι.toOrderHom t)).2
          have h2 := hgt t; simp only [SimplexCategory.len_mk]; omega⟩
        monotone' := fun a b h => Fin.le_def.mpr (by
          have hm : (α.toOrderHom (ι.toOrderHom a)).1 ≤ (α.toOrderHom (ι.toOrderHom b)).1 :=
            α.toOrderHom.monotone (ι.toOrderHom.monotone h)
          dsimp; omega) }
  refine ⟨d, ι, β, ?_, ?_⟩
  · ext (t : Fin (d + 1)) : 3; apply Fin.ext
    have hgt_t : k < (α.toOrderHom (ι.toOrderHom t)).1 := hgt t
    change (α.toOrderHom (ι.toOrderHom t)).1 = k + 1 + ((α.toOrderHom (ι.toOrderHom t)).1 - (k + 1))
    omega
  · intro i hi
    have hsi : s ≤ i.1 := Nat.find_min' hP ⟨i.2, hi⟩
    have hid : i.1 - s < d + 1 := by have : i.1 < m + 1 := i.2; omega
    refine ⟨(⟨i.1 - s, hid⟩ : Fin (d + 1)), Fin.ext (by change s + (i.1 - s) = i.1; omega)⟩

def joinRightIncl (k : ℕ) {r : ℕ} (B : (Δ[r] : SSet.{u}).Subcomplex) :
    (B : SSet.{u}) ⟶ (joinSub k B : SSet.{u}) where
  app m := TypeCat.ofHom fun y =>
    ⟨(SSet.stdSimplex.map (rightIncl k r)).app m y.1, by
      intro d ι β h
      have heq : β = ι ≫ SSet.stdSimplex.objEquiv y.1 := by
        ext t : 3
        have ht0 := congr_arg Fin.val (scHom_apply h t)
        have ht : k + 1 + ((SSet.stdSimplex.objEquiv y.1).toOrderHom (ι.toOrderHom t)).1 =
            k + 1 + (β.toOrderHom t).1 := ht0
        exact Fin.ext (by
          change (β.toOrderHom t).1 = ((SSet.stdSimplex.objEquiv y.1).toOrderHom (ι.toOrderHom t)).1
          omega)
      rw [heq]
      exact B.map ι.op y.2⟩
  naturality _ _ _ := rfl

def joinSubMap {a b : ℕ} (φ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌) {r : ℕ}
    (B : (Δ[r] : SSet.{u}).Subcomplex) :
    (joinSub a B : SSet.{u}) ⟶ (joinSub b B : SSet.{u}) where
  app m := TypeCat.ofHom fun x =>
    ⟨(SSet.stdSimplex.map (joinMapHom φ r)).app m x.1, by
      intro d ι β h
      refine x.2 d ι β ?_
      ext (t : Fin (d + 1)) : 3; apply Fin.ext
      let u := (SSet.stdSimplex.objEquiv x.1).toOrderHom (ι.toOrderHom t)
      have ht : ((joinMapHom φ r).toOrderHom u).1 = b + 1 + (β.toOrderHom t).1 :=
        congr_arg Fin.val (scHom_apply h t)
      change u.1 = a + 1 + (β.toOrderHom t).1
      by_cases hle : u.1 ≤ a
      · rw [joinMapHom_val_le _ _ _ hle] at ht
        have : (φ.toOrderHom ⟨u.1, Nat.lt_succ_of_le hle⟩).1 < b + 1 :=
          (φ.toOrderHom ⟨u.1, Nat.lt_succ_of_le hle⟩).2
        omega
      · rw [joinMapHom_val_gt _ _ _ hle] at ht; omega⟩
  naturality _ _ _ := rfl

lemma joinRightIncl_comp_joinSubMap {a b r : ℕ} (φ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌)
    (B : (Δ[r] : SSet.{u}).Subcomplex) :
    joinRightIncl a B ≫ joinSubMap φ B = joinRightIncl b B := by
  ext m y; apply Subtype.ext
  apply SSet.stdSimplex.objEquiv.injective
  ext t : 3
  have h1 : SSet.stdSimplex.objEquiv (((joinRightIncl a B ≫ joinSubMap φ B).app m y).1) =
      SSet.stdSimplex.objEquiv y.1 ≫ rightIncl a r ≫ joinMapHom φ r :=
    Category.assoc (SSet.stdSimplex.objEquiv y.1) (rightIncl a r) (joinMapHom φ r)
  have h2 : SSet.stdSimplex.objEquiv (((joinRightIncl b B).app m y).1) =
      SSet.stdSimplex.objEquiv y.1 ≫ rightIncl b r := rfl
  apply Fin.ext
  change ((joinMapHom φ r).toOrderHom ((rightIncl a r).toOrderHom
    ((SSet.stdSimplex.objEquiv y.1).toOrderHom t))).1 =
    b + 1 + ((SSet.stdSimplex.objEquiv y.1).toOrderHom t).1
  have hna : ¬ ((rightIncl a r).toOrderHom ((SSet.stdSimplex.objEquiv y.1).toOrderHom t)).1 ≤ a :=
    by
    rw [rightIncl_val]; omega
  rw [joinMapHom_val_gt _ _ _ hna, rightIncl_val]; omega

def joinSubMono (k : ℕ) {r : ℕ} {B₁ B₂ : (Δ[r] : SSet.{u}).Subcomplex} (h : B₁ ≤ B₂) :
    (joinSub k B₁ : SSet.{u}) ⟶ (joinSub k B₂ : SSet.{u}) :=
  Subcomplex.homOfLE fun _ _ hx d ι β heq => h _ (hx d ι β heq)

def sliceSSet (X : SSet.{u}) {r : ℕ} (B : (Δ[r] : SSet.{u}).Subcomplex)
    (τ : (B : SSet.{u}) ⟶ X) : SSet.{u} where
  obj m := { f : (joinSub m.unop.len B : SSet.{u}) ⟶ X // joinRightIncl m.unop.len B ≫ f = τ }
  map φ := TypeCat.ofHom fun f =>
    ⟨joinSubMap φ.unop B ≫ f.1, by
      rw [← Category.assoc, joinRightIncl_comp_joinSubMap, f.2]⟩
  map_id m := by
    apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext
    have hid : joinSubMap (𝟙 ⦋m.unop.len⦌) B = 𝟙 _ := by
      ext l x; apply Subtype.ext
      change (SSet.stdSimplex.map (joinMapHom (𝟙 ⦋m.unop.len⦌) r)).app l x.1 = x.1
      rw [joinMapHom_id];
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (SSet.stdSimplex.map_id _) l) x.1
    change joinSubMap (𝟙 ⦋m.unop.len⦌) B ≫ f.1 = f.1
    rw [hid, Category.id_comp]
  map_comp φ ψ := by
    apply ConcreteCategory.hom_ext; intro f; apply Subtype.ext
    have hcomp : joinSubMap (ψ.unop ≫ φ.unop) B = joinSubMap ψ.unop B ≫ joinSubMap φ.unop B := by
      ext l x; apply Subtype.ext
      change (SSet.stdSimplex.map (joinMapHom (ψ.unop ≫ φ.unop) r)).app l x.1 = _
      rw [joinMapHom_comp, SSet.stdSimplex.map_comp]; rfl
    change joinSubMap (ψ.unop ≫ φ.unop) B ≫ f.1 =
      joinSubMap ψ.unop B ≫ joinSubMap φ.unop B ≫ f.1
    rw [hcomp, Category.assoc]

def sliceRes (X : SSet.{u}) {r : ℕ} {B₁ B₂ : (Δ[r] : SSet.{u}).Subcomplex} (h : B₁ ≤ B₂)
    (τ : (B₂ : SSet.{u}) ⟶ X) :
    sliceSSet X B₂ τ ⟶ sliceSSet X B₁ (Subcomplex.homOfLE h ≫ τ) where
  app m := TypeCat.ofHom fun f =>
    ⟨joinSubMono m.unop.len h ≫ f.1, by
      have : joinRightIncl m.unop.len B₁ ≫ joinSubMono m.unop.len h =
          Subcomplex.homOfLE h ≫ joinRightIncl m.unop.len B₂ := by
        ext ⟨l⟩ y; apply Subtype.ext; rfl
      rw [← Category.assoc, this, Category.assoc, f.2]⟩
  naturality _ _ _ := rfl

def IsRightFib {E B : SSet.{u}} (p : E ⟶ B) : Prop :=
  ∀ (n : ℕ) (i : Fin (n + 1)), 0 < i →
    HasLiftingProperty (Λ[n, i].ι : _ ⟶ (Δ[n] : SSet.{u})) p

lemma isRightFib_comp {A B C : SSet.{u}} {p : A ⟶ B} {q : B ⟶ C}
    (hp : IsRightFib p) (hq : IsRightFib q) : IsRightFib (p ≫ q) := fun n i hi => by
  have := hp n i hi; have := hq n i hi; infer_instance

lemma isRightFib_of_isPullback {P A B C : SSet.{u}} {fst : P ⟶ A} {snd : P ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (hpb : IsPullback fst snd f g) (hg : IsRightFib g) :
    IsRightFib fst := fun n i hi =>
  ⟨fun {t b} hsq =>
    have := hg n i hi
    have hsq' : CommSq (t ≫ snd) Λ[n, i].ι g (b ≫ f) :=
      ⟨by rw [Category.assoc, ← hpb.w, ← Category.assoc, hsq.w, Category.assoc]⟩
    ⟨⟨{ l := hpb.lift b hsq'.lift hsq'.fac_right.symm
        fac_left := hpb.hom_ext (by simp [hsq.w]) (by simp [hsq'.fac_left])
        fac_right := hpb.lift_fst _ _ _ }⟩⟩⟩

lemma joinSub_top (k r : ℕ) :
    joinSub.{u} k (⊤ : (Δ[r] : SSet.{u}).Subcomplex) = ⊤ :=
  top_unique fun _ _ _ _ _ _ _ => trivial

lemma sliceRes_boundary_top_sig (X : SSet.{u}) [Quasicategory X] (m d : ℕ)
    (i : Fin (m + 2)) (hi : 0 < i)
    (τ : ((⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X)
    (topM : (Λ[m + 1, i] : SSet.{u}) ⟶ sliceSSet X ⊤ τ)
    (botM : (Δ[m + 1] : SSet.{u}) ⟶ sliceSSet X (boundary d) (Subcomplex.homOfLE le_top ≫ τ))
    (hsq : CommSq topM Λ[m + 1, i].ι (sliceRes X (le_top : boundary d ≤ ⊤) τ) botM) :
    let topToJ : (Δ[m + 1 + d] : SSet.{u}) ⟶
        (joinSub m (⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) :=
      (Subcomplex.topIso (Δ[m + 1 + d] : SSet.{u})).inv ≫
        Subcomplex.homOfLE (le_of_eq (joinSub_top.{u} m d).symm)
    let cM0 : (⦋m + 1 + d + 1⦌ : SimplexCategory) ⟶ ⦋m + 1 + 1 + d⦌ := scCast (by omega)
    ∃ sigF : (Δ[m + 1 + d + 1] : SSet.{u}) ⟶ X,
      (∀ (j : Fin (m + 2)) (hj : j ≠ i),
        SSet.stdSimplex.δ (⟨j.1, by have := j.2; omega⟩ : Fin (m + 1 + d + 2)) ≫ sigF =
          topToJ ≫ (topM.app (op ⦋m⦌) (horn.face i j hj)).1) ∧
      (∀ (t : Fin (m + 1 + d + 2)), t.1 ≠ i.1 → ¬ t.1 ≤ m + 1 →
        ∃ inc : (Δ[m + 1 + d] : SSet.{u}) ⟶ (joinSub (m + 1) (boundary.{u} d) : SSet.{u}),
          inc ≫ (joinSub (m + 1) (boundary.{u} d)).ι =
            SSet.stdSimplex.map (SimplexCategory.δ t ≫ cM0) ∧
          SSet.stdSimplex.δ t ≫ sigF = inc ≫ (SSet.yonedaEquiv botM).1) := by
  intro topToJ cM0
  let iBig : Fin (m + 1 + d + 2) := ⟨i.1, by have := i.2; omega⟩
  have hi0 : 0 < iBig := Fin.lt_def.mpr (show 0 < i.1 from hi)
  have hilast : iBig < Fin.last (m + 1 + d + 1) :=
    Fin.lt_def.mpr (by have := i.2; change i.1 < m + 1 + d + 1; omega)
  let bnd : (joinSub (m + 1) (boundary.{u} d) : SSet.{u}) ⟶ X := (SSet.yonedaEquiv botM).1
  cases (0 : Fin 1) with
  | mk _ _ =>
    let jToTop : (joinSub m (⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
        (Δ[m + 1 + d] : SSet.{u}) := (joinSub m ⊤).ι
    have hjid : jToTop ≫ topToJ = 𝟙 _ := by ext l x; rfl
    let faceMap : (j : Fin (m + 2)) → (j ≠ i) → ((Δ[m + 1 + d] : SSet.{u}) ⟶ X) := fun j hj =>
      topToJ ≫ (topM.app (op ⦋m⦌) (horn.face i j hj)).1
    have hface_bnd : ∀ (j : Fin (m + 2)) (hj : j ≠ i),
        joinSubMono m (le_top : boundary.{u} d ≤ ⊤) ≫ jToTop ≫ faceMap j hj =
          joinSubMap (SimplexCategory.δ j) (boundary.{u} d) ≫ bnd := by
      intro j hj
      dsimp only [faceMap]
      rw [← Category.assoc jToTop, hjid, Category.id_comp]
      have hcomm :=
        ConcreteCategory.congr_hom (NatTrans.congr_app hsq.w (op ⦋m⦌)) (horn.face i j hj)
      have hbot : (Λ[m + 1, i].ι ≫ botM).app (op ⦋m⦌) (horn.face i j hj) =
          (sliceSSet X (boundary.{u} d) _).δ j (SSet.yonedaEquiv botM) := by
        rw [← yonedaEquiv_delta_comp, ← horn.ι_ι]
        have hfid : (horn.ι i j hj).app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) =
            horn.face i j hj := by
          apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
          exact Category.id_comp (SimplexCategory.δ j)
        exact (congr_arg ((Λ[m + 1, i].ι ≫ botM).app (op ⦋m⦌)) hfid).symm
      exact congr_arg Subtype.val (hcomm.trans hbot)
    have hincF : ∀ (t : Fin (m + 1 + d + 2)), ¬ t.1 ≤ m + 1 →
        ∃ inc : (Δ[m + 1 + d] : SSet.{u}) ⟶ (joinSub (m + 1) (boundary.{u} d) : SSet.{u}),
          inc ≫ (joinSub (m + 1) (boundary.{u} d)).ι =
            SSet.stdSimplex.map (SimplexCategory.δ t ≫ cM0) := by
      intro t _
      let s : Fin (d + 1) := ⟨t.1 - (m + 2), by have : t.1 < m + 1 + d + 2 := t.2; omega⟩
      refine ⟨{ app := fun l => TypeCat.ofHom fun x =>
                  ⟨(SSet.stdSimplex.map (SimplexCategory.δ t ≫ cM0)).app l x, by
                    intro d' ι β heq
                    simp only [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
                    refine ⟨s, ?_⟩
                    rw [SSet.stdSimplex.mem_face_iff]
                    intro a
                    simp only [Finset.mem_compl, Finset.mem_singleton]
                    intro ha
                    have hval : ((SimplexCategory.δ t).toOrderHom
                        ((SSet.stdSimplex.objEquiv x).toOrderHom (ι.toOrderHom a))).1 =
                        m + 1 + 1 + (β.toOrderHom a).1 :=
                      congr_arg Fin.val (scHom_apply heq a)
                    have hR : m + 1 + 1 + (β.toOrderHom a).1 = t.1 := by
                      have : (β.toOrderHom a).1 = t.1 - (m + 2) := congr_arg Fin.val ha
                      omega
                    have hne : ((SimplexCategory.δ t).toOrderHom
                        ((SSet.stdSimplex.objEquiv x).toOrderHom (ι.toOrderHom a))).1 ≠ t.1 :=
                      Fin.val_ne_of_ne (Fin.succAbove_ne t _)
                    exact hne (hval.trans hR)⟩
                naturality := fun _ _ _ => rfl }, rfl⟩
    let F : (t : Fin (m + 1 + d + 2)) → (t ≠ iBig) → ((Δ[m + 1 + d] : SSet.{u}) ⟶ X) :=
      fun t ht =>
        if hle : t.1 ≤ m + 1 then
          let j : Fin (m + 2) := ⟨t.1, Nat.lt_succ_of_le hle⟩
          have hji : j ≠ i := fun h => ht (Fin.ext (show t.1 = i.1 from congr_arg Fin.val h))
          faceMap j hji
        else
          (hincF t hle).choose ≫ bnd
    let cMd : (⦋m + d + 1⦌ : SimplexCategory) ⟶ ⦋m + 1 + d⦌ :=
      scCast (Nat.add_right_comm m 1 d).symm
    have hcompat_eq : ∀ (t₁ t₂ : Fin (m + 1 + d + 2)) (ht₁ : t₁ ≠ iBig) (ht₂ : t₂ ≠ iBig)
        (hlt : t₁ < t₂),
        SSet.stdSimplex.map (SimplexCategory.δ (n := m + d)
            ⟨t₁.1, by have : t₁.1 < t₂.1 := hlt; have : t₂.1 < m + 1 + d + 2 := t₂.2; omega⟩ ≫
            cMd) ≫ F t₂ ht₂ =
        SSet.stdSimplex.map (SimplexCategory.δ (n := m + d)
            ⟨t₂.1 - 1, by have : t₁.1 < t₂.1 := hlt; have : t₂.1 < m + 1 + d + 2 := t₂.2; omega⟩ ≫
            cMd) ≫ F t₁ ht₁ := by
          intro t₁ t₂ ht₁ ht₂ hlt
          let p₁ : Fin (m + d + 2) :=
            ⟨t₁.1, by have : t₁.1 < t₂.1 := hlt; have : t₂.1 < m + 1 + d + 2 := t₂.2; omega⟩
          let p₂ : Fin (m + d + 2) :=
            ⟨t₂.1 - 1, by have : t₁.1 < t₂.1 := hlt; have : t₂.1 < m + 1 + d + 2 := t₂.2; omega⟩
          have hδδ : (SimplexCategory.δ p₁ ≫ cMd) ≫ SimplexCategory.δ t₂ =
              (SimplexCategory.δ p₂ ≫ cMd) ≫ SimplexCategory.δ t₁ := by
            ext (a : Fin (m + d + 1)) : 3; apply Fin.ext
            have htlt : t₁.1 < t₂.1 := hlt
            change ((SimplexCategory.δ t₂).toOrderHom
                ⟨((SimplexCategory.δ p₁).toOrderHom a).1, _⟩).1 =
              ((SimplexCategory.δ t₁).toOrderHom
                ⟨((SimplexCategory.δ p₂).toOrderHom a).1, _⟩).1
            by_cases ha1 : a.1 < t₁.1
            · have v1 : ((SimplexCategory.δ p₁).toOrderHom a).1 = a.1 := delta_val_lt p₁ a ha1
              have v2 : ((SimplexCategory.δ p₂).toOrderHom a).1 = a.1 :=
                delta_val_lt p₂ a (by change a.1 < t₂.1 - 1; omega)
              rw [delta_val_lt t₂ _ (show ((SimplexCategory.δ p₁).toOrderHom a).1 < t₂.1 by omega),
                delta_val_lt t₁ _ (show ((SimplexCategory.δ p₂).toOrderHom a).1 < t₁.1 by omega)]
              exact v1.trans v2.symm
            · by_cases ha2 : a.1 < t₂.1 - 1
              · have v1 : ((SimplexCategory.δ p₁).toOrderHom a).1 = a.1 + 1 :=
                  delta_val_ge p₁ a (by change t₁.1 ≤ a.1; omega)
                have v2 : ((SimplexCategory.δ p₂).toOrderHom a).1 = a.1 := delta_val_lt p₂ a ha2
                rw [delta_val_lt t₂ _ (show ((SimplexCategory.δ p₁).toOrderHom a).1 < t₂.1 by
                  omega),
                  delta_val_ge t₁ _ (show t₁.1 ≤ ((SimplexCategory.δ p₂).toOrderHom a).1 by omega)]
                change ((SimplexCategory.δ p₁).toOrderHom a).1 =
                  ((SimplexCategory.δ p₂).toOrderHom a).1 + 1; omega
              · have v1 : ((SimplexCategory.δ p₁).toOrderHom a).1 = a.1 + 1 :=
                  delta_val_ge p₁ a (by change t₁.1 ≤ a.1; omega)
                have v2 : ((SimplexCategory.δ p₂).toOrderHom a).1 = a.1 + 1 :=
                  delta_val_ge p₂ a (by change t₂.1 - 1 ≤ a.1; omega)
                rw [delta_val_ge t₂ _ (show t₂.1 ≤ ((SimplexCategory.δ p₁).toOrderHom a).1 by
                  omega),
                  delta_val_ge t₁ _ (show t₁.1 ≤ ((SimplexCategory.δ p₂).toOrderHom a).1 by omega)]
                exact congr_arg (· + 1) (v1.trans v2.symm)
          by_cases h1 : t₁.1 ≤ m + 1 <;> by_cases h2 : t₂.1 ≤ m + 1
          · simp only [F, dif_pos h1, dif_pos h2]
            let j₁ : Fin (m + 2) := ⟨t₁.1, Nat.lt_succ_of_le h1⟩
            let j₂ : Fin (m + 2) := ⟨t₂.1, Nat.lt_succ_of_le h2⟩
            have hj1 : j₁ ≠ i := fun h => ht₁ (Fin.ext (show t₁.1 = i.1 from congr_arg Fin.val h))
            have hj2 : j₂ ≠ i := fun h => ht₂ (Fin.ext (show t₂.1 = i.1 from congr_arg Fin.val h))
            have hjlt : j₁ < j₂ := hlt
            cases m with
            | zero =>
              exfalso
              have : j₁.1 < j₂.1 := hjlt
              have : j₂.1 < 2 := j₂.2
              have : i.1 < 2 := i.2
              have : j₁.1 ≠ i.1 := fun h => hj1 (Fin.ext h)
              have : j₂.1 ≠ i.1 := fun h => hj2 (Fin.ext h)
              omega
            | succ m' =>
            let q₁ : Fin (m' + 2) := j₁.castPred (ne_of_lt (lt_of_lt_of_le hjlt (Fin.le_last j₂)))
            let q₂ : Fin (m' + 2) := j₂.pred (Fin.ne_zero_of_lt hjlt)
            let cPre : (⦋m' + 1 + d⦌ : SimplexCategory) ⟶ ⦋m' + 1 + d⦌ :=
              scCast (by omega)
            have hjoin1 : cPre ≫ joinMapHom (SimplexCategory.δ q₁) d =
                SimplexCategory.δ p₁ ≫ cMd := by
              ext (u : Fin (m' + 1 + d + 1)) : 3; apply Fin.ext
              have hqp : q₁.1 = p₁.1 := rfl
              let u' : Fin (m' + 1 + d + 1) := ⟨u.1, u.2⟩
              change ((joinMapHom (SimplexCategory.δ q₁) d).toOrderHom u').1 =
                ((SimplexCategory.δ p₁).toOrderHom u).1
              by_cases hu : u'.1 ≤ m'
              · rw [joinMapHom_val_le _ _ _ hu]
                have huu : u'.1 = u.1 := rfl
                by_cases hltq : u'.1 < q₁.1
                · rw [delta_val_lt q₁ _ hltq, delta_val_lt p₁ u (by omega)]
                · rw [delta_val_ge q₁ _ (by change q₁.1 ≤ u'.1; omega),
                    delta_val_ge p₁ u (by omega)]
              · have huu : u'.1 = u.1 := rfl
                have hp1u : p₁.1 ≤ u.1 := by have : q₁.1 < m' + 2 := q₁.2; omega
                rw [joinMapHom_val_gt _ _ _ hu, delta_val_ge p₁ u hp1u]; omega
            have hjoin2 : cPre ≫ joinMapHom (SimplexCategory.δ q₂) d =
                SimplexCategory.δ p₂ ≫ cMd := by
              ext (u : Fin (m' + 1 + d + 1)) : 3; apply Fin.ext
              have hqp : q₂.1 = p₂.1 := rfl
              let u' : Fin (m' + 1 + d + 1) := ⟨u.1, u.2⟩
              change ((joinMapHom (SimplexCategory.δ q₂) d).toOrderHom u').1 =
                ((SimplexCategory.δ p₂).toOrderHom u).1
              by_cases hu : u'.1 ≤ m'
              · rw [joinMapHom_val_le _ _ _ hu]
                have huu : u'.1 = u.1 := rfl
                by_cases hltq : u'.1 < q₂.1
                · rw [delta_val_lt q₂ _ hltq, delta_val_lt p₂ u (by omega)]
                · rw [delta_val_ge q₂ _ (by change q₂.1 ≤ u'.1; omega),
                    delta_val_ge p₂ u (by omega)]
              · have huu : u'.1 = u.1 := rfl
                have hp2u : p₂.1 ≤ u.1 := by have : q₂.1 < m' + 2 := q₂.2; omega
                rw [joinMapHom_val_gt _ _ _ hu, delta_val_ge p₂ u hp2u]; omega
            have hhorn : (Λ[m' + 1 + 1, i] : SSet.{u}).δ q₁ (horn.face i j₂ hj2) =
                (Λ[m' + 1 + 1, i] : SSet.{u}).δ q₂ (horn.face i j₁ hj1) := by
              apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
              have h0 := SimplexCategory.δ_comp_δ (i := q₁) (j := q₂) (Fin.le_def.mpr (by
                have : j₁.1 < j₂.1 := hjlt; change j₁.1 ≤ j₂.1 - 1; omega))
              change SimplexCategory.δ q₁ ≫ SimplexCategory.δ j₂ =
                SimplexCategory.δ q₂ ≫ SimplexCategory.δ j₁
              simpa only [q₁, q₂, Fin.succ_pred, Fin.castSucc_castPred] using h0
            have htopeq : (sliceSSet X ⊤ τ).δ q₁ (topM.app (op ⦋m' + 1⦌) (horn.face i j₂ hj2)) =
                (sliceSSet X ⊤ τ).δ q₂ (topM.app (op ⦋m' + 1⦌) (horn.face i j₁ hj1)) := by
              have hn1 := ConcreteCategory.congr_hom (topM.naturality (SimplexCategory.δ q₁).op)
                (horn.face i j₂ hj2)
              have hn2 := ConcreteCategory.congr_hom (topM.naturality (SimplexCategory.δ q₂).op)
                (horn.face i j₁ hj1)
              exact hn1.symm.trans ((congr_arg (topM.app _) hhorn).trans hn2)
            have hval := congr_arg Subtype.val htopeq
            let topToJ0 : (Δ[m' + 1 + d] : SSet.{u}) ⟶
                (joinSub m' (⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) :=
              (Subcomplex.topIso (Δ[m' + 1 + d] : SSet.{u})).inv ≫
                Subcomplex.homOfLE (le_of_eq (joinSub_top.{u} m' d).symm)
            have htcomm : ∀ (q : Fin (m' + 2)),
                SSet.stdSimplex.map (joinMapHom (SimplexCategory.δ q) d) ≫ topToJ =
                  topToJ0 ≫ joinSubMap (SimplexCategory.δ q) ⊤ := fun _ => by
              ext l y; rfl
            have hL : SSet.stdSimplex.map (SimplexCategory.δ p₁ ≫ cMd) ≫ faceMap j₂ hj2 =
                SSet.stdSimplex.map cPre ≫ topToJ0 ≫
                  joinSubMap (SimplexCategory.δ q₁) ⊤ ≫
                    (topM.app (op ⦋m' + 1⦌) (horn.face i j₂ hj2)).1 := by
              dsimp only [faceMap]
              rw [← hjoin1, SSet.stdSimplex.map_comp, Category.assoc, ← Category.assoc _ topToJ,
                htcomm q₁, Category.assoc]
            have hR : SSet.stdSimplex.map (SimplexCategory.δ p₂ ≫ cMd) ≫ faceMap j₁ hj1 =
                SSet.stdSimplex.map cPre ≫ topToJ0 ≫
                  joinSubMap (SimplexCategory.δ q₂) ⊤ ≫
                    (topM.app (op ⦋m' + 1⦌) (horn.face i j₁ hj1)).1 := by
              dsimp only [faceMap]
              rw [← hjoin2, SSet.stdSimplex.map_comp, Category.assoc, ← Category.assoc _ topToJ,
                htcomm q₂, Category.assoc]
            exact hL.trans ((congr_arg (fun k => SSet.stdSimplex.map cPre ≫
              topToJ0 ≫ k) hval).trans hR.symm)
          · simp only [F, dif_pos h1, dif_neg h2]
            let j₁ : Fin (m + 2) := ⟨t₁.1, Nat.lt_succ_of_le h1⟩
            have hj1 : j₁ ≠ i := fun h => ht₁ (Fin.ext (show t₁.1 = i.1 from congr_arg Fin.val h))
            have hfb := hface_bnd j₁ hj1
            let cM : (⦋m + 1 + d + 1⦌ : SimplexCategory) ⟶ ⦋m + 1 + 1 + d⦌ := scCast (by omega)
            have hinc : ∃ g : (Δ[m + d] : SSet.{u}) ⟶ (joinSub m (boundary.{u} d) : SSet.{u}),
                g ≫ joinSubMono m (le_top : boundary.{u} d ≤ ⊤) ≫
                  (joinSub m (⊤ : (Δ[d] : SSet.{u}).Subcomplex)).ι =
                  SSet.stdSimplex.map (SimplexCategory.δ p₂ ≫ cMd) ∧
                (g ≫ joinSubMap (SimplexCategory.δ j₁) (boundary.{u} d)) ≫
                  (joinSub (m + 1) (boundary.{u} d)).ι =
                  SSet.stdSimplex.map (SimplexCategory.δ p₁ ≫ cMd) ≫
                    SSet.stdSimplex.map (SimplexCategory.δ t₂ ≫ cM) := by
              have hmem : ∀ (l : SimplexCategoryᵒᵖ) (x : (Δ[m + d] : SSet.{u}).obj l),
                  (SSet.stdSimplex.map (SimplexCategory.δ p₂ ≫ cMd)).app l x ∈
                    (joinSub m (boundary.{u} d)).obj l := by
                intro l x d' ι β heq
                simp only [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
                have ht2b : t₂.1 < m + 1 + d + 2 := t₂.2
                let s : Fin (d + 1) := ⟨t₂.1 - (m + 2), by omega⟩
                refine ⟨s, ?_⟩
                rw [SSet.stdSimplex.mem_face_iff]
                intro a
                simp only [Finset.mem_compl, Finset.mem_singleton]
                intro hsa
                have hv : ((SimplexCategory.δ p₂).toOrderHom
                    ((SSet.stdSimplex.objEquiv x).toOrderHom (ι.toOrderHom a))).1 =
                    m + 1 + (β.toOrderHom a).1 := congr_arg Fin.val (scHom_apply heq a)
                have hsval : (β.toOrderHom a).1 = t₂.1 - (m + 2) := congr_arg Fin.val hsa
                have hne : ((SimplexCategory.δ p₂).toOrderHom
                    ((SSet.stdSimplex.objEquiv x).toOrderHom (ι.toOrderHom a))).1 ≠ t₂.1 - 1 :=
                  Fin.val_ne_of_ne (Fin.succAbove_ne p₂ _)
                exact hne (by omega)
              refine ⟨{ app := fun l => TypeCat.ofHom fun x =>
                          ⟨(SSet.stdSimplex.map (SimplexCategory.δ p₂ ≫ cMd)).app l x, hmem l x⟩
                        naturality := fun _ _ _ => rfl }, rfl, ?_⟩
              have hj : joinMapHom (SimplexCategory.δ j₁) d = SimplexCategory.δ t₁ ≫ cM := by
                ext (u : Fin (m + 1 + d + 1)) : 3; apply Fin.ext
                change ((joinMapHom (SimplexCategory.δ j₁) d).toOrderHom u).1 =
                  ((SimplexCategory.δ t₁).toOrderHom u).1
                by_cases hu : u.1 ≤ m
                · rw [joinMapHom_val_le _ _ _ hu]
                  by_cases hltj : u.1 < t₁.1
                  · rw [delta_val_lt j₁ _ hltj, delta_val_lt t₁ u hltj]
                  · rw [delta_val_ge j₁ _ (by change t₁.1 ≤ u.1; omega),
                      delta_val_ge t₁ u (by omega)]
                · rw [joinMapHom_val_gt _ _ _ hu,
                    delta_val_ge t₁ u (by omega)]; omega
              change SSet.stdSimplex.map (SimplexCategory.δ p₂ ≫ cMd) ≫
                  SSet.stdSimplex.map (joinMapHom (SimplexCategory.δ j₁) d) = _
              have hδδ' : (SimplexCategory.δ p₂ ≫ cMd) ≫ (SimplexCategory.δ t₁ ≫ cM) =
                  (SimplexCategory.δ p₁ ≫ cMd) ≫ (SimplexCategory.δ t₂ ≫ cM) := by
                rw [← Category.assoc, ← Category.assoc, hδδ]
              rw [hj, ← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp, hδδ']
            rcases hinc with ⟨g, hg1, hg2⟩
            have hR : SSet.stdSimplex.map (SimplexCategory.δ p₂ ≫ cMd) ≫ faceMap j₁ hj1 =
                (g ≫ joinSubMap (SimplexCategory.δ j₁) (boundary.{u} d)) ≫ bnd := by
              have hg1' : g ≫ joinSubMono m (le_top : boundary.{u} d ≤ ⊤) ≫ jToTop =
                  SSet.stdSimplex.map (SimplexCategory.δ p₂ ≫ cMd) := hg1
              have h2f : (g ≫ joinSubMono m (le_top : boundary.{u} d ≤ ⊤) ≫ jToTop) ≫
                  faceMap j₁ hj1 =
                  g ≫ (joinSubMono m (le_top : boundary.{u} d ≤ ⊤) ≫ jToTop) ≫ faceMap j₁ hj1 := by
                simp only [Category.assoc]
              have hfb' : (joinSubMono m (le_top : boundary.{u} d ≤ ⊤) ≫ jToTop) ≫ faceMap j₁ hj1 =
                  joinSubMap (SimplexCategory.δ j₁) (boundary.{u} d) ≫ bnd := by
                simpa only [Category.assoc] using hfb
              exact ((congr_arg (· ≫ faceMap j₁ hj1) hg1'.symm).trans h2f).trans
                ((g ≫= hfb').trans (Category.assoc _ _ _).symm)
            rw [hR, ← Category.assoc]
            refine congr_arg (· ≫ bnd) ?_
            have hcMeq : cM0 = cM := rfl
            rw [← cancel_mono (joinSub (m + 1) (boundary.{u} d)).ι]
            exact ((Category.assoc _ _ _).trans
              (congr_arg _ (hcMeq ▸ (hincF t₂ h2).choose_spec))).trans hg2.symm
          · exfalso; have : t₁.1 < t₂.1 := hlt; omega
          · simp only [F, dif_neg h1, dif_neg h2]
            rw [← Category.assoc, ← Category.assoc]
            refine congr_arg (· ≫ bnd) ?_
            rw [← cancel_mono (joinSub (m + 1) (boundary.{u} d)).ι]
            simp only [Category.assoc, (hincF t₂ h2).choose_spec, (hincF t₁ h1).choose_spec]
            rw [← SSet.stdSimplex.map_comp, ← SSet.stdSimplex.map_comp,
              ← Category.assoc, ← Category.assoc, hδδ]
    have hcompat : horn.IsCompatible (i := iBig) F := by
      cases d with
      | zero =>
        have hf' := hornIsCompatible_of_faces iBig (fun t ht => SSet.yonedaEquiv (F t ht))
          (fun t₁ t₂ ht₁ ht₂ hlt => by
            rw [← yonedaEquiv_delta_comp, ← yonedaEquiv_delta_comp]
            have h0 := hcompat_eq t₁ t₂ ht₁ ht₂ hlt
            have hcid : cMd = 𝟙 ⦋m + 1⦌ := rfl
            rw [hcid, Category.comp_id, Category.comp_id] at h0
            exact congr_arg SSet.yonedaEquiv h0)
        have heq : (fun t ht => SSet.yonedaEquiv.symm (SSet.yonedaEquiv (F t ht))) = F := by
          funext t ht; exact Equiv.symm_apply_apply SSet.yonedaEquiv _
        exact heq ▸ hf'
      | succ d' =>
        have hf' := hornIsCompatible_of_faces iBig (fun t ht => SSet.yonedaEquiv (F t ht))
          (fun t₁ t₂ ht₁ ht₂ hlt => by
            rw [← yonedaEquiv_delta_comp, ← yonedaEquiv_delta_comp]
            have h0 := hcompat_eq t₁ t₂ ht₁ ht₂ hlt
            have htlt : t₁.1 < t₂.1 := hlt
            let c0 : (⦋m + 1 + d'⦌ : SimplexCategory) ⟶ ⦋m + (d' + 1)⦌ := scCast (by omega)
            have hL : SSet.stdSimplex.δ
                (t₁.castPred (ne_of_lt (lt_of_lt_of_le hlt (Fin.le_last t₂)))) =
                SSet.stdSimplex.map c0 ≫ SSet.stdSimplex.map (SimplexCategory.δ (n := m + (d' + 1))
                  ⟨t₁.1, by have : t₂.1 < m + 1 + (d' + 1) + 2 := t₂.2; omega⟩ ≫ cMd) := by
              rw [← SSet.stdSimplex.map_comp]
              refine congr_arg SSet.stdSimplex.map ?_
              ext (a : Fin (m + 1 + d' + 1)) : 3; apply Fin.ext
              have ha' : a.1 < m + (d' + 1) + 1 := by have : a.1 < m + 1 + d' + 1 := a.2; omega
              by_cases ha : a.1 < t₁.1
              · exact (delta_val_lt _ a ha).trans
                  (delta_val_lt _ ⟨a.1, ha'⟩ (by change a.1 < t₁.1; exact ha)).symm
              · exact (delta_val_ge _ a (by change t₁.1 ≤ a.1; omega)).trans
                  (delta_val_ge _ ⟨a.1, ha'⟩ (by change t₁.1 ≤ a.1; omega)).symm
            have hR : SSet.stdSimplex.δ (t₂.pred (Fin.ne_zero_of_lt hlt)) =
                SSet.stdSimplex.map c0 ≫ SSet.stdSimplex.map (SimplexCategory.δ (n := m + (d' + 1))
                  ⟨t₂.1 - 1, by have : t₂.1 < m + 1 + (d' + 1) + 2 := t₂.2; omega⟩ ≫ cMd) := by
              rw [← SSet.stdSimplex.map_comp]
              refine congr_arg SSet.stdSimplex.map ?_
              ext (a : Fin (m + 1 + d' + 1)) : 3; apply Fin.ext
              have ha' : a.1 < m + (d' + 1) + 1 := by have : a.1 < m + 1 + d' + 1 := a.2; omega
              by_cases ha : a.1 < t₂.1 - 1
              · exact (delta_val_lt _ a (by change a.1 < t₂.1 - 1; exact ha)).trans
                  (delta_val_lt _ ⟨a.1, ha'⟩ (by change a.1 < t₂.1 - 1; exact ha)).symm
              · exact (delta_val_ge _ a (by change t₂.1 - 1 ≤ a.1; omega)).trans
                  (delta_val_ge _ ⟨a.1, ha'⟩ (by change t₂.1 - 1 ≤ a.1; omega)).symm
            rw [hL, hR, Category.assoc, Category.assoc, h0])
        have heq : (fun t ht => SSet.yonedaEquiv.symm (SSet.yonedaEquiv (F t ht))) = F := by
          funext t ht; exact Equiv.symm_apply_apply SSet.yonedaEquiv _
        exact heq ▸ hf'
    rcases Quasicategory.hornFilling hi0 hilast hcompat.desc with ⟨sigF, hsigF⟩
    have hsigFace : ∀ (t : Fin (m + 1 + d + 2)) (ht : t ≠ iBig),
        SSet.stdSimplex.δ t ≫ sigF = F t ht := by
      intro t ht
      have := hcompat.ι_desc t ht
      rw [hsigF, ← Category.assoc, horn.ι_ι] at this
      exact this
    refine ⟨sigF, fun j hj => ?_, fun t hti hle => ?_⟩
    · have ht : (⟨j.1, by have := j.2; omega⟩ : Fin (m + 1 + d + 2)) ≠ iBig :=
        fun h => hj (Fin.ext (by
          have hv : (⟨j.1, by have := j.2; omega⟩ : Fin (m + 1 + d + 2)).1 = iBig.1 :=
            congr_arg Fin.val h
          exact hv))
      have hjle : j.1 ≤ m + 1 := Nat.le_of_lt_succ j.2
      simpa only [F, dif_pos hjle] using hsigFace _ ht
    · have ht : t ≠ iBig := fun h => hti (congr_arg Fin.val h)
      refine ⟨(hincF t hle).choose, (hincF t hle).choose_spec, ?_⟩
      simpa only [F, dif_neg hle] using hsigFace t ht

lemma sliceRes_boundary_top_isRightFib (X : SSet.{u}) [Quasicategory X] (d : ℕ)
    (τ : ((⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X) :
    IsRightFib (sliceRes X (le_top : boundary d ≤ ⊤) τ) := by
  intro n i hi
  refine ⟨fun {topM botM} hsq => ?_⟩
  cases n with
  | zero => exact (lt_irrefl (0 : Fin 1) (lt_of_lt_of_le hi (le_of_eq (Fin.eq_zero i)))).elim
  | succ m =>
    let topToJ : (Δ[m + 1 + d] : SSet.{u}) ⟶
        (joinSub m (⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) :=
      (Subcomplex.topIso (Δ[m + 1 + d] : SSet.{u})).inv ≫
        Subcomplex.homOfLE (le_of_eq (joinSub_top.{u} m d).symm)
    let jToTop : (joinSub m (⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
        (Δ[m + 1 + d] : SSet.{u}) := (joinSub m ⊤).ι
    have hjid : jToTop ≫ topToJ = 𝟙 _ := by ext l x; rfl
    let faceMap : (j : Fin (m + 2)) → (j ≠ i) → ((Δ[m + 1 + d] : SSet.{u}) ⟶ X) := fun j hj =>
      topToJ ≫ (topM.app (op ⦋m⦌) (horn.face i j hj)).1
    let bnd : (joinSub (m + 1) (boundary.{u} d) : SSet.{u}) ⟶ X := (SSet.yonedaEquiv botM).1
    let cM0 : (⦋m + 1 + d + 1⦌ : SimplexCategory) ⟶ ⦋m + 1 + 1 + d⦌ := scCast (by omega)
    rcases sliceRes_boundary_top_sig X m d i hi τ topM botM hsq with ⟨sigF, hsigPos, hsigNeg⟩
    have hface_tau : ∀ (j : Fin (m + 2)) (hj : j ≠ i),
        SSet.stdSimplex.map (rightIncl m d) ≫ faceMap j hj =
          (Subcomplex.topIso (Δ[d] : SSet.{u})).inv ≫ τ := by
      intro j hj
      have h2 := (topM.app (op ⦋m⦌) (horn.face i j hj)).2
      have hcomm : (Subcomplex.topIso (Δ[d] : SSet.{u})).inv ≫ joinRightIncl m ⊤ =
          SSet.stdSimplex.map (rightIncl m d) ≫ topToJ := by
        ext l x; rfl
      dsimp only [faceMap]
      rw [← Category.assoc, ← hcomm, Category.assoc, h2]
    let cMInv : (⦋m + 1 + 1 + d⦌ : SimplexCategory) ⟶ ⦋m + 1 + d + 1⦌ := scCast (by omega)
    let liftTop : (joinSub (m + 1) (⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X :=
      (joinSub (m + 1) ⊤).ι ≫ SSet.stdSimplex.map cMInv ≫ sigF
    have hlift_tau : joinRightIncl (m + 1) ⊤ ≫ liftTop = τ := by
      have hf0 : SSet.stdSimplex.δ (0 : Fin (m + 1 + d + 2)) ≫ sigF =
          faceMap 0 (ne_of_lt hi) := hsigPos 0 (ne_of_lt hi)
      have hri : rightIncl m d ≫ SimplexCategory.δ (0 : Fin (m + 1 + d + 2)) =
          rightIncl (m + 1) d ≫ cMInv := by
        ext (u : Fin (d + 1)) : 3; apply Fin.ext
        exact (delta_val_ge 0 _ (Nat.zero_le _)).trans (by
          change m + 1 + u.1 + 1 = m + 1 + 1 + u.1; omega)
      have h1 : SSet.stdSimplex.map (rightIncl (m + 1) d) ≫ SSet.stdSimplex.map cMInv ≫ sigF =
          (Subcomplex.topIso (Δ[d] : SSet.{u})).inv ≫ τ := by
        have hstep : SSet.stdSimplex.map (rightIncl (m + 1) d) ≫ SSet.stdSimplex.map cMInv =
            SSet.stdSimplex.map (rightIncl m d) ≫
              SSet.stdSimplex.δ (0 : Fin (m + 1 + d + 2)) := by
          rw [← SSet.stdSimplex.map_comp, ← hri, SSet.stdSimplex.map_comp]; rfl
        rw [← Category.assoc, hstep, Category.assoc, hf0]
        exact hface_tau 0 (ne_of_lt hi)
      have h2 : joinRightIncl (m + 1) ⊤ ≫ (joinSub (m + 1) (⊤ : (Δ[d] : SSet.{u}).Subcomplex)).ι =
          (Subcomplex.topIso (Δ[d] : SSet.{u})).hom ≫ SSet.stdSimplex.map (rightIncl (m + 1) d) :=
            by
        ext l y; rfl
      dsimp only [liftTop]
      rw [← Category.assoc, h2, Category.assoc, h1, Iso.hom_inv_id_assoc]
    have hliftEx : ∃ liftHom : (Δ[m + 1] : SSet.{u}) ⟶ sliceSSet X ⊤ τ,
        SSet.yonedaEquiv liftHom = (⟨liftTop, hlift_tau⟩ : (sliceSSet X ⊤ τ) _⦋m + 1⦌) :=
      ⟨SSet.yonedaEquiv.symm ⟨liftTop, hlift_tau⟩,
        Equiv.apply_symm_apply SSet.yonedaEquiv _⟩
    rcases hliftEx with ⟨liftHom, hyl⟩
    refine ⟨⟨{ l := liftHom, fac_left := ?_, fac_right := ?_ }⟩⟩
    · apply horn.hom_ext
      intro j hj
      apply Subtype.ext
      let tj : Fin (m + 1 + d + 2) := ⟨j.1, by have : j.1 < m + 2 := j.2; omega⟩
      have hfj : SSet.stdSimplex.δ tj ≫ sigF = faceMap j hj := hsigPos j hj
      have hjmap : joinMapHom (SimplexCategory.δ j) d ≫ cMInv = SimplexCategory.δ tj := by
        ext (u : Fin (m + 1 + d + 1)) : 3; apply Fin.ext
        change ((joinMapHom (SimplexCategory.δ j) d).toOrderHom u).1 =
          ((SimplexCategory.δ tj).toOrderHom u).1
        by_cases hu : u.1 ≤ m
        · rw [joinMapHom_val_le _ _ _ hu]
          by_cases hltj : u.1 < j.1
          · rw [delta_val_lt j _ hltj, delta_val_lt tj u hltj]
          · rw [delta_val_ge j _ (by change j.1 ≤ u.1; omega),
              delta_val_ge tj u (by change j.1 ≤ u.1; omega)]
        · rw [joinMapHom_val_gt _ _ _ hu,
            delta_val_ge tj u (by have : j.1 < m + 2 := j.2; change j.1 ≤ u.1; omega)]; omega
      have hL : ((Λ[m + 1, i].ι ≫ liftHom).app (op ⦋m⦌) (horn.face i j hj)).1 =
          joinSubMap (SimplexCategory.δ j) ⊤ ≫ liftTop := by
        have h1 := (yonedaEquiv_delta_comp j liftHom).trans
          (congr_arg ((sliceSSet X ⊤ τ).δ j) hyl)
        have hfid : (horn.ι i j hj).app (op ⦋m⦌) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m⦌)) =
            horn.face i j hj := by
          apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
          exact Category.id_comp (SimplexCategory.δ j)
        have h2 : (Λ[m + 1, i].ι ≫ liftHom).app (op ⦋m⦌) (horn.face i j hj) =
            SSet.yonedaEquiv (SSet.stdSimplex.δ j ≫ liftHom) := by
          rw [← horn.ι_ι (hij := hj)]
          exact congr_arg ((Λ[m + 1, i].ι ≫ liftHom).app (op ⦋m⦌)) hfid.symm
        exact congr_arg Subtype.val (h2.trans h1)
      rw [hL]
      have hjm : (joinSubMap (SimplexCategory.δ j) (⊤ : (Δ[d] : SSet.{u}).Subcomplex) ≫
            (joinSub (m + 1) ⊤).ι) ≫ SSet.stdSimplex.map cMInv =
          (joinSub m (⊤ : (Δ[d] : SSet.{u}).Subcomplex)).ι ≫ SSet.stdSimplex.δ tj := by
        have hstep : joinSubMap (SimplexCategory.δ j) (⊤ : (Δ[d] : SSet.{u}).Subcomplex) ≫
            (joinSub (m + 1) ⊤).ι =
            (joinSub m (⊤ : (Δ[d] : SSet.{u}).Subcomplex)).ι ≫
              SSet.stdSimplex.map (joinMapHom (SimplexCategory.δ j) d) := by
          ext l y; rfl
        rw [hstep, Category.assoc, ← SSet.stdSimplex.map_comp, hjmap]; rfl
      dsimp only [liftTop]
      rw [← Category.assoc, ← Category.assoc, hjm, Category.assoc, hfj]
      dsimp only [faceMap]
      have hcancel : (joinSub m (⊤ : (Δ[d] : SSet.{u}).Subcomplex)).ι ≫ topToJ = 𝟙 _ := hjid
      rw [← Category.assoc, hcancel, Category.id_comp]
    · apply SSet.yonedaEquiv.injective
      apply Subtype.ext
      have hL : (SSet.yonedaEquiv (liftHom ≫ sliceRes X (le_top : boundary.{u} d ≤ ⊤) τ)).1 =
          joinSubMono (m + 1) (le_top : boundary.{u} d ≤ ⊤) ≫ liftTop :=
        congr_arg Subtype.val
          ((SSet.yonedaEquiv_comp liftHom (sliceRes X (le_top : boundary.{u} d ≤ ⊤) τ)).trans
            (congr_arg ((sliceRes X (le_top : boundary.{u} d ≤ ⊤) τ).app (op ⦋m + 1⦌)) hyl))
      rw [hL]
      ext ⟨l⟩ x
      induction l using SimplexCategory.rec with | _ l =>
      let α : (⦋l⦌ : SimplexCategory) ⟶ ⦋m + 1 + 1 + d⦌ := SSet.stdSimplex.objEquiv x.1
      have hmiss : ∃ s : Fin (d + 1), ∀ a : Fin (l + 1), (α.toOrderHom a).1 ≠ m + 2 + s.1 := by
        by_cases hex : ∃ a : Fin (l + 1), m + 1 < (α.toOrderHom a).1
        · rcases rightPart_decomp α hex with ⟨d', ι, β, heq, hcov⟩
          have hβ : SSet.stdSimplex.objEquiv.symm β ∈ (boundary.{u} d).obj (op ⦋d'⦌) :=
            x.2 d' ι β heq
          simp only [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hβ
          rcases hβ with ⟨s, hs⟩
          rw [SSet.stdSimplex.mem_face_iff] at hs
          refine ⟨s, fun a ha => ?_⟩
          rcases hcov a (by omega) with ⟨b, rfl⟩
          have hv : (α.toOrderHom (ι.toOrderHom b)).1 = m + 1 + 1 + (β.toOrderHom b).1 :=
            congr_arg Fin.val (scHom_apply heq b)
          have hbs : β.toOrderHom b = s := Fin.ext (show (β.toOrderHom b).1 = s.1 by omega)
          exact Finset.mem_singleton.not.mp (Finset.mem_compl.mp (hs b)) hbs
        · exact ⟨0, fun a ha => hex ⟨a, by omega⟩⟩
      rcases hmiss with ⟨s, hs⟩
      have hsb : s.1 < d + 1 := s.2
      let ts : Fin (m + 1 + d + 2) := ⟨m + 2 + s.1, by omega⟩
      have hts_val : ts.1 = m + 2 + s.1 := rfl
      have hts_nle : ¬ ts.1 ≤ m + 1 := by omega
      have hts_ne : ts.1 ≠ i.1 := by
        have hi2 : i.1 < m + 2 := i.2; omega
      have hfacα : ∃ γ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m + 1 + d⦌,
          α ≫ cMInv = γ ≫ SimplexCategory.δ ts := by
        let γ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m + 1 + d⦌ :=
          SimplexCategory.Hom.mk
            { toFun := fun a =>
                if h : (α.toOrderHom a).1 < ts.1 then
                  ⟨(α.toOrderHom a).1, by change (α.toOrderHom a).1 < m + 1 + d + 1; omega⟩
                else
                  ⟨(α.toOrderHom a).1 - 1, by
                    have ha2 : (α.toOrderHom a).1 < m + 1 + 1 + d + 1 := (α.toOrderHom a).2
                    have hna := hs a
                    change (α.toOrderHom a).1 - 1 < m + 1 + d + 1; omega⟩
              monotone' := fun a b hab => Fin.le_def.mpr (by
                have hm : (α.toOrderHom a).1 ≤ (α.toOrderHom b).1 := α.toOrderHom.monotone hab
                have hna := hs a; have hnb := hs b
                by_cases h1 : (α.toOrderHom a).1 < ts.1 <;>
                  by_cases h2 : (α.toOrderHom b).1 < ts.1 <;>
                  simp only [h1, h2, ↓reduceDIte] <;> omega) }
        refine ⟨γ, ?_⟩
        ext (a : Fin (l + 1)) : 3; apply Fin.ext
        have hna := hs a
        change (α.toOrderHom a).1 = ((SimplexCategory.δ ts).toOrderHom (γ.toOrderHom a)).1
        by_cases h : (α.toOrderHom a).1 < ts.1
        · have hγa : (γ.toOrderHom a).1 = (α.toOrderHom a).1 := by
            change (if h' : (α.toOrderHom a).1 < ts.1 then _ else (_ : Fin _)).1 = _
            rw [dif_pos h]
          have hlt' : (γ.toOrderHom a).1 < ts.1 := hγa.symm ▸ h
          rw [delta_val_lt ts (γ.toOrderHom a) hlt', hγa]
        · have hγa : (γ.toOrderHom a).1 = (α.toOrderHom a).1 - 1 := by
            change (if h' : (α.toOrderHom a).1 < ts.1 then _ else (_ : Fin _)).1 = _
            rw [dif_neg h]
          have hge' : ts.1 ≤ (γ.toOrderHom a).1 := by rw [hγa]; omega
          rw [delta_val_ge ts (γ.toOrderHom a) hge', hγa]; omega
      rcases hfacα with ⟨γ, hγ⟩
      rcases hsigNeg ts hts_ne hts_nle with ⟨incS, hincS, hfs⟩
      have hx1 : (SSet.stdSimplex.map cMInv).app (op ⦋l⦌) x.1 =
          (SSet.stdSimplex.δ ts).app (op ⦋l⦌) (SSet.stdSimplex.objEquiv.symm γ) :=
        SSet.stdSimplex.objEquiv.injective hγ
      have hx2 : (SSet.stdSimplex.map (SimplexCategory.δ ts ≫ cM0)).app (op ⦋l⦌)
          (SSet.stdSimplex.objEquiv.symm γ) = x.1 := by
        apply SSet.stdSimplex.objEquiv.injective
        ext (a : Fin (l + 1)) : 3; apply Fin.ext
        exact (congr_arg Fin.val (scHom_apply hγ a)).symm
      have hincVal : (incS.app (op ⦋l⦌) (SSet.stdSimplex.objEquiv.symm γ)).1 =
          (SSet.stdSimplex.map (SimplexCategory.δ ts ≫ cM0)).app (op ⦋l⦌)
            (SSet.stdSimplex.objEquiv.symm γ) := by
        exact ConcreteCategory.congr_hom (NatTrans.congr_app hincS (op ⦋l⦌))
          (SSet.stdSimplex.objEquiv.symm γ)
      have happ := ConcreteCategory.congr_hom (NatTrans.congr_app hfs (op ⦋l⦌))
        (SSet.stdSimplex.objEquiv.symm γ)
      change sigF.app (op ⦋l⦌) ((SSet.stdSimplex.map cMInv).app (op ⦋l⦌) x.1) =
        bnd.app (op ⦋l⦌) x
      rw [hx1]
      exact happ.trans (congr_arg (bnd.app (op ⦋l⦌)) (Subtype.ext (hincVal.trans hx2)))

end JoyalSpecialOuterHorn

section SliceCellInduction

def downSub {r : ℕ} (A : Finset (Finset (Fin (r + 1)))) :
    (Δ[r] : SSet.{u}).Subcomplex :=
  ⨆ S ∈ A, SSet.stdSimplex.face S

def IsDownClosed {r : ℕ} (A : Finset (Finset (Fin (r + 1)))) : Prop :=
  ∀ ⦃S : Finset (Fin (r + 1))⦄, S ∈ A →
    S.Nonempty ∧ ∀ ⦃T : Finset (Fin (r + 1))⦄, T ⊆ S → T.Nonempty → T ∈ A

lemma mem_downSub_iff {r m : ℕ} {A : Finset (Finset (Fin (r + 1)))}
    (hA : IsDownClosed A) (β : (⦋m⦌ : SimplexCategory) ⟶ ⦋r⦌) :
    SSet.stdSimplex.objEquiv.symm β ∈ (downSub.{u} A).obj (op ⦋m⦌) ↔
      Finset.univ.image β.toOrderHom ∈ A := by
  simp only [downSub, Subfunctor.iSup_obj, Set.mem_iUnion, exists_prop,
    SSet.stdSimplex.mem_face_iff]
  constructor
  · rintro ⟨S, hSA, hsub⟩
    refine (hA hSA).2 ?_ ⟨β.toOrderHom 0, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨i, _, rfl⟩
    exact hsub i
  · intro hmem
    exact ⟨Finset.univ.image β.toOrderHom, hmem,
      fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

def cellEmbHom {r m : ℕ} (S : Finset (Fin (r + 1))) (hcard : S.card = m + 1) :
    (⦋m⦌ : SimplexCategory) ⟶ ⦋r⦌ :=
  SimplexCategory.Hom.mk (S.orderEmbOfFin hcard).toOrderHom

lemma cellEmbHom_strictMono {r m : ℕ} (S : Finset (Fin (r + 1))) (hcard : S.card = m + 1) :
    StrictMono (cellEmbHom S hcard).toOrderHom :=
  (S.orderEmbOfFin hcard).strictMono

lemma cellEmbHom_range {r m : ℕ} (S : Finset (Fin (r + 1))) (hcard : S.card = m + 1) :
    Set.range (cellEmbHom S hcard).toOrderHom = (S : Set (Fin (r + 1))) :=
  Finset.range_orderEmbOfFin S hcard

def cellTopMap {r m : ℕ} {A : Finset (Finset (Fin (r + 1)))} (S : Finset (Fin (r + 1)))
    (hSA : S ∈ A) (hcard : S.card = m + 1) :
    ((⊤ : (Δ[m] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ (downSub.{u} A : SSet.{u}) where
  app l := TypeCat.ofHom fun x =>
    ⟨(SSet.stdSimplex.map (cellEmbHom S hcard)).app l x.1, by
      simp only [downSub, Subfunctor.iSup_obj, Set.mem_iUnion, exists_prop]
      refine ⟨S, hSA, ?_⟩
      rw [SSet.stdSimplex.mem_face_iff]
      intro i
      have : (cellEmbHom S hcard).toOrderHom ((SSet.stdSimplex.objEquiv x.1).toOrderHom i) ∈
          (S : Set (Fin (r + 1))) := by
        rw [← cellEmbHom_range S hcard]; exact ⟨_, rfl⟩
      exact this⟩
  naturality _ _ _ := rfl

def cellBndMap {r m : ℕ} {A : Finset (Finset (Fin (r + 1)))} (hA : IsDownClosed A)
    (S : Finset (Fin (r + 1))) (hSA : S ∈ A) (hcard : S.card = m + 1) :
    (boundary.{u} m : SSet.{u}) ⟶ (downSub.{u} (A.erase S) : SSet.{u}) where
  app l := TypeCat.ofHom fun x =>
    ⟨(SSet.stdSimplex.map (cellEmbHom S hcard)).app l x.1, by
      rcases l with ⟨l⟩
      induction l using SimplexCategory.rec with | _ l =>
      have hx := x.2
      simp only [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hx
      rcases hx with ⟨v, hv⟩
      rw [SSet.stdSimplex.mem_face_iff] at hv
      let γ := cellEmbHom S hcard
      let T : Finset (Fin (r + 1)) :=
        Finset.univ.image ((SSet.stdSimplex.objEquiv x.1 ≫ γ).toOrderHom)
      have hTS : T ⊆ S := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨i, _, rfl⟩
        have : γ.toOrderHom ((SSet.stdSimplex.objEquiv x.1).toOrderHom i) ∈
            (S : Set (Fin (r + 1))) := by
          rw [← cellEmbHom_range S hcard]; exact ⟨_, rfl⟩
        exact this
      have hTne : T.Nonempty := ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
      have hTneS : T ≠ S := by
        intro heq
        have hmem : γ.toOrderHom v ∈ T := by
          rw [heq]
          have : γ.toOrderHom v ∈ (S : Set (Fin (r + 1))) := by
            rw [← cellEmbHom_range S hcard]; exact ⟨v, rfl⟩
          exact this
        rcases Finset.mem_image.mp hmem with ⟨i, _, hi⟩
        have hiv : (SSet.stdSimplex.objEquiv x.1).toOrderHom i = v :=
          (cellEmbHom_strictMono S hcard).injective hi
        have hne : (SSet.stdSimplex.objEquiv x.1).toOrderHom i ≠ v := by simpa using hv i
        exact hne hiv
      have hTA : T ∈ A.erase S := Finset.mem_erase.mpr ⟨hTneS, (hA hSA).2 hTS hTne⟩
      simp only [downSub, Subfunctor.iSup_obj, Set.mem_iUnion, exists_prop]
      refine ⟨T, hTA, ?_⟩
      rw [SSet.stdSimplex.mem_face_iff]
      exact fun i => Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩
  naturality _ _ _ := rfl

def joinCellTop (k : ℕ) {r m : ℕ} {A : Finset (Finset (Fin (r + 1)))}
    (S : Finset (Fin (r + 1))) (hSA : S ∈ A) (hcard : S.card = m + 1) :
    (joinSub k (⊤ : (Δ[m] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶
      (joinSub k (downSub.{u} A) : SSet.{u}) where
  app l := TypeCat.ofHom fun x =>
    ⟨(SSet.stdSimplex.map (joinRightHom k (cellEmbHom S hcard))).app l x.1, by
      intro d ι β heq
      simp only [downSub, Subfunctor.iSup_obj, Set.mem_iUnion, exists_prop]
      refine ⟨S, hSA, ?_⟩
      rw [SSet.stdSimplex.mem_face_iff]
      intro a
      have hv := congr_arg Fin.val (scHom_apply heq a)
      let t := (SSet.stdSimplex.objEquiv x.1).toOrderHom (ι.toOrderHom a)
      have htk : ¬ t.1 ≤ k := by
        intro hle
        change ((joinRightHom k (cellEmbHom S hcard)).toOrderHom t).1 =
          k + 1 + (β.toOrderHom a).1 at hv
        rw [joinRightHom_val_le _ _ _ hle] at hv; omega
      have htd : t.1 - (k + 1) < m + 1 := by
        have : t.1 < k + 1 + m + 1 := t.2; omega
      change ((joinRightHom k (cellEmbHom S hcard)).toOrderHom t).1 =
        k + 1 + (β.toOrderHom a).1 at hv
      rw [joinRightHom_val_gt _ _ _ htk htd] at hv
      have hba : β.toOrderHom a = (cellEmbHom S hcard).toOrderHom ⟨t.1 - (k + 1), htd⟩ :=
        Fin.ext (by omega)
      change β.toOrderHom a ∈ (S : Set (Fin (r + 1)))
      rw [hba]
      have : (cellEmbHom S hcard).toOrderHom ⟨t.1 - (k + 1), htd⟩ ∈
          (S : Set (Fin (r + 1))) := by
        rw [← cellEmbHom_range S hcard]; exact ⟨_, rfl⟩
      exact this⟩
  naturality _ _ _ := rfl

def joinCellBnd (k : ℕ) {r m : ℕ} {A : Finset (Finset (Fin (r + 1)))}
    (hA : IsDownClosed A) (S : Finset (Fin (r + 1))) (hSA : S ∈ A) (hcard : S.card = m + 1) :
    (joinSub k (boundary.{u} m) : SSet.{u}) ⟶
      (joinSub k (downSub.{u} (A.erase S)) : SSet.{u}) where
  app l := TypeCat.ofHom fun x =>
    ⟨(SSet.stdSimplex.map (joinRightHom k (cellEmbHom S hcard))).app l x.1, by
      intro d ι β heq
      let α := SSet.stdSimplex.objEquiv x.1
      have hgt : ∀ a : Fin (d + 1), ¬ ((α.toOrderHom (ι.toOrderHom a)).1 ≤ k) := by
        intro a hle
        have hv := congr_arg Fin.val (scHom_apply heq a)
        change ((joinRightHom k (cellEmbHom S hcard)).toOrderHom
          (α.toOrderHom (ι.toOrderHom a))).1 = k + 1 + (β.toOrderHom a).1 at hv
        rw [joinRightHom_val_le _ _ _ hle] at hv; omega
      have htd : ∀ a : Fin (d + 1),
          (α.toOrderHom (ι.toOrderHom a)).1 - (k + 1) < m + 1 := fun a => by
        have : (α.toOrderHom (ι.toOrderHom a)).1 < k + 1 + m + 1 :=
          (α.toOrderHom (ι.toOrderHom a)).2
        omega
      let β₀ : (⦋d⦌ : SimplexCategory) ⟶ ⦋m⦌ :=
        SimplexCategory.Hom.mk
          { toFun := fun (a : Fin (d + 1)) =>
              ⟨(α.toOrderHom (ι.toOrderHom a)).1 - (k + 1), htd a⟩
            monotone' := fun a b hab => Fin.le_def.mpr (by
              have : (α.toOrderHom (ι.toOrderHom a)).1 ≤ (α.toOrderHom (ι.toOrderHom b)).1 :=
                α.toOrderHom.monotone (ι.toOrderHom.monotone hab)
              dsimp; omega) }
      have heq₀ : ι ≫ α = β₀ ≫ rightIncl k m := by
        ext (a : Fin (d + 1)) : 3; apply Fin.ext
        have := hgt a
        change (α.toOrderHom (ι.toOrderHom a)).1 =
          k + 1 + ((α.toOrderHom (ι.toOrderHom a)).1 - (k + 1))
        omega
      have hβ₀ : SSet.stdSimplex.objEquiv.symm β₀ ∈ (boundary.{u} m).obj (op ⦋d⦌) :=
        x.2 d ι β₀ heq₀
      have hβeq : β = β₀ ≫ cellEmbHom S hcard := by
        ext (a : Fin (d + 1)) : 3; apply Fin.ext
        have hv := congr_arg Fin.val (scHom_apply heq a)
        change ((joinRightHom k (cellEmbHom S hcard)).toOrderHom
          (α.toOrderHom (ι.toOrderHom a))).1 = k + 1 + (β.toOrderHom a).1 at hv
        rw [joinRightHom_val_gt _ _ _ (hgt a) (htd a)] at hv
        have hβ0eq : (⟨(α.toOrderHom (ι.toOrderHom a)).1 - (k + 1), htd a⟩ : Fin (m + 1)) =
            β₀.toOrderHom a := rfl
        rw [hβ0eq] at hv
        change (β.toOrderHom a).1 = ((cellEmbHom S hcard).toOrderHom (β₀.toOrderHom a)).1
        omega
      rw [hβeq]
      exact ((cellBndMap.{u} hA S hSA hcard).app (op ⦋d⦌)
        ⟨SSet.stdSimplex.objEquiv.symm β₀, hβ₀⟩).2⟩
  naturality _ _ _ := rfl

lemma sliceRes_erase_isRightFib (X : SSet.{u}) [Quasicategory X] {r m : ℕ}
    {A : Finset (Finset (Fin (r + 1)))} (hA : IsDownClosed A)
    (S : Finset (Fin (r + 1))) (hSA : S ∈ A)
    (hmax : ∀ ⦃U : Finset (Fin (r + 1))⦄, U ∈ A → S ⊆ U → U = S)
    (hcard : S.card = m + 1)
    (τ : (downSub.{u} A : SSet.{u}) ⟶ X) :
    IsRightFib (sliceRes X
      (show downSub.{u} (A.erase S) ≤ downSub.{u} A from
        biSup_mono fun _ h => Finset.mem_of_mem_erase h) τ) := by
  have hle : downSub.{u} (A.erase S) ≤ downSub.{u} A :=
    biSup_mono fun _ h => Finset.mem_of_mem_erase h
  have hA' : IsDownClosed (A.erase S) := by
    intro U hU
    rcases Finset.mem_erase.mp hU with ⟨hUS, hUA⟩
    refine ⟨(hA hUA).1, fun T hTU hTne => Finset.mem_erase.mpr ⟨?_, (hA hUA).2 hTU hTne⟩⟩
    rintro rfl
    exact hUS (hmax hUA hTU)
  let γ := cellEmbHom S hcard
  have hγ_inj : Function.Injective γ.toOrderHom := (cellEmbHom_strictMono S hcard).injective
  have hjr_inj : ∀ k : ℕ, Function.Injective (joinRightHom k γ).toOrderHom := by
    intro k a b hab
    have hv := congr_arg Fin.val hab
    by_cases ha : a.1 ≤ k <;> by_cases hb : b.1 ≤ k
    · rw [joinRightHom_val_le _ _ _ ha, joinRightHom_val_le _ _ _ hb] at hv; exact Fin.ext hv
    · have h2 : b.1 - (k + 1) < m + 1 := by have : b.1 < k + 1 + m + 1 := b.2; omega
      rw [joinRightHom_val_le _ _ _ ha, joinRightHom_val_gt _ _ _ hb h2] at hv; omega
    · have h1 : a.1 - (k + 1) < m + 1 := by have : a.1 < k + 1 + m + 1 := a.2; omega
      rw [joinRightHom_val_gt _ _ _ ha h1, joinRightHom_val_le _ _ _ hb] at hv; omega
    · have h1 : a.1 - (k + 1) < m + 1 := by have : a.1 < k + 1 + m + 1 := a.2; omega
      have h2 : b.1 - (k + 1) < m + 1 := by have : b.1 < k + 1 + m + 1 := b.2; omega
      rw [joinRightHom_val_gt _ _ _ ha h1, joinRightHom_val_gt _ _ _ hb h2] at hv
      have hfeq : (⟨a.1 - (k + 1), h1⟩ : Fin (m + 1)) = ⟨b.1 - (k + 1), h2⟩ :=
        hγ_inj (Fin.ext (by omega))
      have := congr_arg Fin.val hfeq; dsimp at this
      exact Fin.ext (by omega)
  have hjr_nat : ∀ {a b : ℕ} (φ : (⦋a⦌ : SimplexCategory) ⟶ ⦋b⦌),
      joinMapHom φ m ≫ joinRightHom b γ = joinRightHom a γ ≫ joinMapHom φ r := by
    intro a b φ
    ext (t : Fin (a + 1 + m + 1)) : 3; apply Fin.ext
    change ((joinRightHom b γ).toOrderHom ((joinMapHom φ m).toOrderHom t)).1 =
      ((joinMapHom φ r).toOrderHom ((joinRightHom a γ).toOrderHom t)).1
    by_cases ht : t.1 ≤ a
    · have hφ : ((joinMapHom φ m).toOrderHom t).1 ≤ b := by
        rw [joinMapHom_val_le _ _ _ ht]
        have : (φ.toOrderHom ⟨t.1, Nat.lt_succ_of_le ht⟩).1 < b + 1 :=
          (φ.toOrderHom ⟨t.1, Nat.lt_succ_of_le ht⟩).2
        omega
      have ha' : ((joinRightHom a γ).toOrderHom t).1 ≤ a := by
        rw [joinRightHom_val_le _ _ _ ht]; exact ht
      rw [joinRightHom_val_le _ _ _ hφ, joinMapHom_val_le _ _ _ ht, joinMapHom_val_le _ _ _ ha']
      exact congr_arg (fun u : Fin (a + 1) => (φ.toOrderHom u).1)
        (Fin.ext (joinRightHom_val_le a γ t ht).symm)
    · have hnb : ¬ ((joinMapHom φ m).toOrderHom t).1 ≤ b := by
        rw [joinMapHom_val_gt _ _ _ ht]; omega
      have htd : t.1 - (a + 1) < m + 1 := by have : t.1 < a + 1 + m + 1 := t.2; omega
      have hna : ¬ ((joinRightHom a γ).toOrderHom t).1 ≤ a := by
        rw [joinRightHom_val_gt _ _ _ ht htd]; omega
      have htd' : ((joinMapHom φ m).toOrderHom t).1 - (b + 1) < m + 1 := by
        rw [joinMapHom_val_gt _ _ _ ht]; omega
      rw [joinRightHom_val_gt _ _ _ hnb htd', joinMapHom_val_gt _ _ _ hna,
        joinRightHom_val_gt _ _ _ ht htd]
      have hfeq : (⟨((joinMapHom φ m).toOrderHom t).1 - (b + 1), htd'⟩ : Fin (m + 1)) =
          ⟨t.1 - (a + 1), htd⟩ := Fin.ext (by
        change ((joinMapHom φ m).toOrderHom t).1 - (b + 1) = t.1 - (a + 1)
        rw [joinMapHom_val_gt _ _ _ ht]; omega)
      rw [hfeq]; omega
  let τTop : ((⊤ : (Δ[m] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X :=
    cellTopMap S hSA hcard ≫ τ
  have hτBnd : Subcomplex.homOfLE (le_top : boundary.{u} m ≤ ⊤) ≫ τTop =
      cellBndMap hA S hSA hcard ≫ Subcomplex.homOfLE hle ≫ τ := rfl
  let topR : sliceSSet X (downSub.{u} A) τ ⟶ sliceSSet X ⊤ τTop :=
    { app := fun k => TypeCat.ofHom fun f =>
        ⟨joinCellTop k.unop.len S hSA hcard ≫ f.1, by
          have : joinRightIncl k.unop.len ⊤ ≫ joinCellTop k.unop.len S hSA hcard =
              cellTopMap S hSA hcard ≫ joinRightIncl k.unop.len (downSub.{u} A) := by
            ext l y; apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
            ext t : 3; apply Fin.ext
            change ((joinRightHom k.unop.len γ).toOrderHom
              ((rightIncl k.unop.len m).toOrderHom ((SSet.stdSimplex.objEquiv y.1).toOrderHom t))).1
                =
              ((rightIncl k.unop.len r).toOrderHom
                (γ.toOrderHom ((SSet.stdSimplex.objEquiv y.1).toOrderHom t))).1
            let yt := (SSet.stdSimplex.objEquiv y.1).toOrderHom t
            have hnk : ¬ ((rightIncl k.unop.len m).toOrderHom yt).1 ≤ k.unop.len := by
              rw [rightIncl_val]; omega
            have htd : ((rightIncl k.unop.len m).toOrderHom yt).1 - (k.unop.len + 1) < m + 1 := by
              rw [rightIncl_val]; have : yt.1 < m + 1 := yt.2; omega
            rw [joinRightHom_val_gt _ _ _ hnk htd]
            have hfeq : (⟨((rightIncl k.unop.len m).toOrderHom yt).1 - (k.unop.len + 1), htd⟩ :
                Fin (m + 1)) = yt := Fin.ext (by
              change ((rightIncl k.unop.len m).toOrderHom yt).1 - (k.unop.len + 1) = yt.1
              rw [rightIncl_val]; omega)
            exact congr_arg (fun u : Fin (m + 1) => k.unop.len + 1 + (γ.toOrderHom u).1) hfeq
          rw [← Category.assoc, this, Category.assoc, f.2]⟩
      naturality := by
        intro k₁ k₂ φ; ext f; apply Subtype.ext
        have : joinSubMap φ.unop ⊤ ≫ joinCellTop k₁.unop.len S hSA hcard =
            joinCellTop k₂.unop.len S hSA hcard ≫ joinSubMap φ.unop (downSub.{u} A) := by
          ext l y; apply Subtype.ext
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app
              ((SSet.stdSimplex.map_comp _ _).symm.trans
                ((congr_arg SSet.stdSimplex.map (hjr_nat φ.unop)).trans
                  (SSet.stdSimplex.map_comp _ _))) l) y.1
        exact (Category.assoc _ _ _).symm.trans
          ((congr_arg (· ≫ f.1) this.symm).trans (Category.assoc _ _ _)) }
  let botR : sliceSSet X (downSub.{u} (A.erase S)) (Subcomplex.homOfLE hle ≫ τ) ⟶
      sliceSSet X (boundary.{u} m) (Subcomplex.homOfLE le_top ≫ τTop) :=
    { app := fun k => TypeCat.ofHom fun f =>
        ⟨joinCellBnd k.unop.len hA S hSA hcard ≫ f.1, by
          have : joinRightIncl k.unop.len (boundary.{u} m) ≫
              joinCellBnd k.unop.len hA S hSA hcard =
              cellBndMap hA S hSA hcard ≫
                joinRightIncl k.unop.len (downSub.{u} (A.erase S)) := by
            ext l y; apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
            ext t : 3; apply Fin.ext
            change ((joinRightHom k.unop.len γ).toOrderHom
              ((rightIncl k.unop.len m).toOrderHom ((SSet.stdSimplex.objEquiv y.1).toOrderHom t))).1
                =
              ((rightIncl k.unop.len r).toOrderHom
                (γ.toOrderHom ((SSet.stdSimplex.objEquiv y.1).toOrderHom t))).1
            let yt := (SSet.stdSimplex.objEquiv y.1).toOrderHom t
            have hnk : ¬ ((rightIncl k.unop.len m).toOrderHom yt).1 ≤ k.unop.len := by
              rw [rightIncl_val]; omega
            have htd : ((rightIncl k.unop.len m).toOrderHom yt).1 - (k.unop.len + 1) < m + 1 := by
              rw [rightIncl_val]; have : yt.1 < m + 1 := yt.2; omega
            rw [joinRightHom_val_gt _ _ _ hnk htd]
            have hfeq : (⟨((rightIncl k.unop.len m).toOrderHom yt).1 - (k.unop.len + 1), htd⟩ :
                Fin (m + 1)) = yt := Fin.ext (by
              change ((rightIncl k.unop.len m).toOrderHom yt).1 - (k.unop.len + 1) = yt.1
              rw [rightIncl_val]; omega)
            exact congr_arg (fun u : Fin (m + 1) => k.unop.len + 1 + (γ.toOrderHom u).1) hfeq
          rw [← Category.assoc, this, Category.assoc, f.2, hτBnd]⟩
      naturality := by
        intro k₁ k₂ φ; ext f; apply Subtype.ext
        have : joinSubMap φ.unop (boundary.{u} m) ≫ joinCellBnd k₁.unop.len hA S hSA hcard =
            joinCellBnd k₂.unop.len hA S hSA hcard ≫
              joinSubMap φ.unop (downSub.{u} (A.erase S)) := by
          ext l y; apply Subtype.ext
          exact ConcreteCategory.congr_hom
            (NatTrans.congr_app
              ((SSet.stdSimplex.map_comp _ _).symm.trans
                ((congr_arg SSet.stdSimplex.map (hjr_nat φ.unop)).trans
                  (SSet.stdSimplex.map_comp _ _))) l) y.1
        exact (Category.assoc _ _ _).symm.trans
          ((congr_arg (· ≫ f.1) this.symm).trans (Category.assoc _ _ _)) }
  have hcover : ∀ (k l : ℕ) (x : (joinSub k (downSub.{u} A)).obj (op ⦋l⦌)),
      x.1 ∉ (joinSub k (downSub.{u} (A.erase S))).obj (op ⦋l⦌) →
        ∃ y : (joinSub k (⊤ : (Δ[m] : SSet.{u}).Subcomplex)).obj (op ⦋l⦌),
          (joinCellTop k S hSA hcard).app (op ⦋l⦌) y = x := by
    intro k l x hnot
    let α := SSet.stdSimplex.objEquiv x.1
    have hex : ∃ i : Fin (l + 1), k < (α.toOrderHom i).1 := by
      by_contra hno
      apply hnot
      intro d ι β heq
      exfalso
      have hv := congr_arg Fin.val (scHom_apply heq 0)
      have hle : (α.toOrderHom (ι.toOrderHom 0)).1 ≤ k :=
        not_lt.mp fun h => hno ⟨ι.toOrderHom 0, h⟩
      change (α.toOrderHom (ι.toOrderHom 0)).1 = k + 1 + (β.toOrderHom 0).1 at hv
      omega
    rcases rightPart_decomp α hex with ⟨d, ι, β, heq, hcov⟩
    have hβA : Finset.univ.image β.toOrderHom ∈ A :=
      (mem_downSub_iff hA β).mp (x.2 d ι β heq)
    have hβS : Finset.univ.image β.toOrderHom = S := by
      by_contra hne
      apply hnot
      intro d' ι' β' heq'
      rw [mem_downSub_iff hA']
      have hsub : Finset.univ.image β'.toOrderHom ⊆ Finset.univ.image β.toOrderHom := by
        intro z hz
        rcases Finset.mem_image.mp hz with ⟨a, _, rfl⟩
        have hv := congr_arg Fin.val (scHom_apply heq' a)
        change (α.toOrderHom (ι'.toOrderHom a)).1 = k + 1 + (β'.toOrderHom a).1 at hv
        rcases hcov (ι'.toOrderHom a) (by omega) with ⟨b, hb⟩
        have hv2 := congr_arg Fin.val (scHom_apply heq b)
        change (α.toOrderHom (ι.toOrderHom b)).1 = k + 1 + (β.toOrderHom b).1 at hv2
        rw [hb] at hv2
        have : β'.toOrderHom a = β.toOrderHom b := Fin.ext (by omega)
        rw [this]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
      exact (hA' (Finset.mem_erase.mpr ⟨hne, hβA⟩)).2 hsub
        ⟨_, Finset.mem_image_of_mem _ (Finset.mem_univ 0)⟩
    have hinS : ∀ i : Fin (l + 1), ¬ (α.toOrderHom i).1 ≤ k →
        ∃ u : Fin (m + 1), (α.toOrderHom i).1 = k + 1 + (γ.toOrderHom u).1 := by
      intro i hnk
      rcases hcov i (by omega) with ⟨b, rfl⟩
      have hv := congr_arg Fin.val (scHom_apply heq b)
      change (α.toOrderHom (ι.toOrderHom b)).1 = k + 1 + (β.toOrderHom b).1 at hv
      have hmemS : β.toOrderHom b ∈ (S : Set (Fin (r + 1))) := by
        rw [← hβS]; exact Finset.mem_image_of_mem _ (Finset.mem_univ b)
      rw [← cellEmbHom_range S hcard] at hmemS
      rcases hmemS with ⟨u, hu⟩
      exact ⟨u, by rw [hv, ← hu]⟩
    classical
    let α₀ : (⦋l⦌ : SimplexCategory) ⟶ ⦋k + 1 + m⦌ :=
      SimplexCategory.Hom.mk
        { toFun := fun (i : Fin (l + 1)) =>
            if hle : (α.toOrderHom i).1 ≤ k then
              ⟨(α.toOrderHom i).1, by change _ < k + 1 + m + 1; omega⟩
            else
              let u := (hinS i hle).choose
              ⟨k + 1 + u.1, by have : u.1 < m + 1 := u.2; change _ < k + 1 + m + 1; omega⟩
          monotone' := by
            intro i₁ i₂ h12
            have hm : (α.toOrderHom i₁).1 ≤ (α.toOrderHom i₂).1 := α.toOrderHom.monotone h12
            dsimp only
            by_cases h1 : (α.toOrderHom i₁).1 ≤ k
            · rw [dif_pos h1]
              by_cases h2 : (α.toOrderHom i₂).1 ≤ k
              · rw [dif_pos h2]; exact Fin.le_def.mpr hm
              · rw [dif_neg h2]; exact Fin.le_def.mpr (by dsimp; omega)
            · have h2 : ¬ (α.toOrderHom i₂).1 ≤ k := by omega
              rw [dif_neg h1, dif_neg h2]
              have hu1 := (hinS i₁ h1).choose_spec
              have hu2 := (hinS i₂ h2).choose_spec
              have hγle : γ.toOrderHom (hinS i₁ h1).choose ≤
                  γ.toOrderHom (hinS i₂ h2).choose := Fin.le_def.mpr (by omega)
              have hule : (hinS i₁ h1).choose ≤ (hinS i₂ h2).choose :=
                (cellEmbHom_strictMono S hcard).le_iff_le.mp hγle
              exact Fin.le_def.mpr (by have : _ ≤ _ := hule; dsimp; omega) }
    refine ⟨⟨SSet.stdSimplex.objEquiv.symm α₀, fun _ _ _ _ => trivial⟩, ?_⟩
    apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
    ext (i : Fin (l + 1)) : 3; apply Fin.ext
    change ((joinRightHom k γ).toOrderHom (α₀.toOrderHom i)).1 = (α.toOrderHom i).1
    have hα₀ : (α₀.toOrderHom i).1 =
        if hle : (α.toOrderHom i).1 ≤ k then (α.toOrderHom i).1
        else k + 1 + ((hinS i hle).choose).1 := by
      change (if hle : (α.toOrderHom i).1 ≤ k then (⟨(α.toOrderHom i).1, _⟩ : Fin _)
        else ⟨k + 1 + ((hinS i hle).choose).1, _⟩).1 = _
      split_ifs <;> rfl
    by_cases hle : (α.toOrderHom i).1 ≤ k
    · have h1 : (α₀.toOrderHom i).1 = (α.toOrderHom i).1 := by rw [hα₀, dif_pos hle]
      rw [joinRightHom_val_le _ _ _ (by omega), h1]
    · have h1 : (α₀.toOrderHom i).1 = k + 1 + ((hinS i hle).choose).1 := by rw [hα₀, dif_neg hle]
      have hnk : ¬ (α₀.toOrderHom i).1 ≤ k := by omega
      have htd : (α₀.toOrderHom i).1 - (k + 1) < m + 1 := by
        rw [h1]; have : ((hinS i hle).choose).1 < m + 1 := ((hinS i hle).choose).2; omega
      rw [joinRightHom_val_gt _ _ _ hnk htd]
      have hfeq : (⟨(α₀.toOrderHom i).1 - (k + 1), htd⟩ : Fin (m + 1)) = (hinS i hle).choose :=
        Fin.ext (by change (α₀.toOrderHom i).1 - (k + 1) = _; omega)
      have hγu : (γ.toOrderHom (hinS i hle).choose).1 = (α.toOrderHom i).1 - (k + 1) := by
        have := (hinS i hle).choose_spec; omega
      exact (congr_arg (fun u : Fin (m + 1) => k + 1 + (γ.toOrderHom u).1) hfeq).trans (by omega)
  have hoverlap : ∀ (k l : ℕ) (y : (joinSub k (⊤ : (Δ[m] : SSet.{u}).Subcomplex)).obj (op ⦋l⦌)),
      ((joinCellTop k S hSA hcard).app (op ⦋l⦌) y).1 ∈
        (joinSub k (downSub.{u} (A.erase S))).obj (op ⦋l⦌) →
      y.1 ∈ (joinSub k (boundary.{u} m)).obj (op ⦋l⦌) := by
    intro k l y hmem d ι β₀ heq₀
    have heq : ι ≫ (SSet.stdSimplex.objEquiv y.1 ≫ joinRightHom k γ) =
        (β₀ ≫ γ) ≫ rightIncl k r := by
      rw [← Category.assoc, heq₀]
      ext (a : Fin (d + 1)) : 3; apply Fin.ext
      change ((joinRightHom k γ).toOrderHom ((rightIncl k m).toOrderHom (β₀.toOrderHom a))).1 =
        k + 1 + (γ.toOrderHom (β₀.toOrderHom a)).1
      have hnk : ¬ ((rightIncl k m).toOrderHom (β₀.toOrderHom a)).1 ≤ k := by
        rw [rightIncl_val]; omega
      have htd : ((rightIncl k m).toOrderHom (β₀.toOrderHom a)).1 - (k + 1) < m + 1 := by
        rw [rightIncl_val]; have : (β₀.toOrderHom a).1 < m + 1 := (β₀.toOrderHom a).2; omega
      rw [joinRightHom_val_gt _ _ _ hnk htd]
      have hfeq : (⟨((rightIncl k m).toOrderHom (β₀.toOrderHom a)).1 - (k + 1), htd⟩ :
          Fin (m + 1)) = β₀.toOrderHom a := Fin.ext (by
        change ((rightIncl k m).toOrderHom (β₀.toOrderHom a)).1 - (k + 1) = (β₀.toOrderHom a).1
        rw [rightIncl_val]; omega)
      exact congr_arg (fun u : Fin (m + 1) => k + 1 + (γ.toOrderHom u).1) hfeq
    have hβA' : Finset.univ.image (β₀ ≫ γ).toOrderHom ∈ A.erase S :=
      (mem_downSub_iff hA' (β₀ ≫ γ)).mp (hmem d ι (β₀ ≫ γ) heq)
    have hneS : Finset.univ.image (β₀ ≫ γ).toOrderHom ≠ S := (Finset.mem_erase.mp hβA').1
    have hmiss : ∃ v : Fin (m + 1), v ∉ Set.range β₀.toOrderHom := by
      by_contra hall
      push Not at hall
      apply hneS
      ext z
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨a, rfl⟩
        have : γ.toOrderHom (β₀.toOrderHom a) ∈ (S : Set (Fin (r + 1))) := by
          rw [← cellEmbHom_range S hcard]; exact ⟨_, rfl⟩
        exact this
      · intro hz
        have hz' : z ∈ Set.range γ.toOrderHom := by rwa [cellEmbHom_range S hcard]
        rcases hz' with ⟨v, rfl⟩
        rcases hall v with ⟨a, rfl⟩
        exact ⟨a, rfl⟩
    rcases hmiss with ⟨v, hv⟩
    simp only [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
    refine ⟨v, ?_⟩
    rw [SSet.stdSimplex.mem_face_iff]
    intro a
    simp only [Finset.mem_compl, Finset.mem_singleton]
    rintro rfl
    exact hv ⟨a, rfl⟩
  have hsq : CommSq (sliceRes X hle τ) topR botR
      (sliceRes X (le_top : boundary.{u} m ≤ ⊤) τTop) :=
    ⟨by
      apply NatTrans.ext; funext k; apply ConcreteCategory.hom_ext; intro f
      exact Subtype.ext rfl⟩
  have hpb : IsPullback (sliceRes X hle τ) topR botR
      (sliceRes X (le_top : boundary.{u} m ≤ ⊤) τTop) := by
    classical
    let glue : ∀ (k : ℕ)
        (f₁ : (sliceSSet X (downSub.{u} (A.erase S)) (Subcomplex.homOfLE hle ≫ τ)).obj (op ⦋k⦌))
        (f₂ : (sliceSSet X ⊤ τTop).obj (op ⦋k⦌)),
        joinSubMono k (le_top : boundary.{u} m ≤ ⊤) ≫ f₂.1 =
          joinCellBnd k hA S hSA hcard ≫ f₁.1 →
        (sliceSSet X (downSub.{u} A) τ).obj (op ⦋k⦌) := fun k f₁ f₂ hfg => by
      let gApp : ∀ (l : ℕ), (joinSub k (downSub.{u} A)).obj (op ⦋l⦌) → X _⦋l⦌ := fun l x =>
        if hx : x.1 ∈ (joinSub k (downSub.{u} (A.erase S))).obj (op ⦋l⦌) then
          f₁.1.app (op ⦋l⦌) ⟨x.1, hx⟩
        else
          f₂.1.app (op ⦋l⦌) (hcover k l x hx).choose
      have hg_f1 : ∀ (l : ℕ) (x : (joinSub k (downSub.{u} (A.erase S))).obj (op ⦋l⦌)),
          gApp l ⟨x.1, (joinSubMono k hle).app (op ⦋l⦌) x |>.2⟩ = f₁.1.app (op ⦋l⦌) x :=
        fun l x => dif_pos x.2
      have hg_f2 : ∀ (l : ℕ) (y : (joinSub k (⊤ : (Δ[m] : SSet.{u}).Subcomplex)).obj (op ⦋l⦌)),
          gApp l ((joinCellTop k S hSA hcard).app (op ⦋l⦌) y) = f₂.1.app (op ⦋l⦌) y := by
        intro l y
        dsimp only [gApp]
        by_cases hx : ((joinCellTop k S hSA hcard).app (op ⦋l⦌) y).1 ∈
            (joinSub k (downSub.{u} (A.erase S))).obj (op ⦋l⦌)
        · rw [dif_pos hx]
          have hyb : y.1 ∈ (joinSub k (boundary.{u} m)).obj (op ⦋l⦌) := hoverlap k l y hx
          have heq := ConcreteCategory.congr_hom (NatTrans.congr_app hfg (op ⦋l⦌)) ⟨y.1, hyb⟩
          exact heq.symm
        · rw [dif_neg hx]
          have hy_eq : (hcover k l _ hx).choose = y := by
            apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
            ext (a : Fin (l + 1)) : 3
            apply hjr_inj k
            exact scHom_apply
              (congr_arg (fun z => SSet.stdSimplex.objEquiv z.1)
                (hcover k l _ hx).choose_spec) a
          rw [hy_eq]
      let gHom : (joinSub k (downSub.{u} A) : SSet.{u}) ⟶ X :=
        { app := fun l => TypeCat.ofHom fun x =>
            gApp l.unop.len (show (joinSub k (downSub.{u} A)).obj (op ⦋l.unop.len⦌) from x)
          naturality := by
            rintro ⟨l₁⟩ ⟨l₂⟩ θ
            induction l₁ using SimplexCategory.rec with | _ l₁ =>
            induction l₂ using SimplexCategory.rec with | _ l₂ =>
            ext x
            by_cases hx : x.1 ∈ (joinSub k (downSub.{u} (A.erase S))).obj (op ⦋l₁⦌)
            · have hx2 : (((joinSub k (downSub.{u} A)) : SSet.{u}).map θ x).1 ∈
                  (joinSub k (downSub.{u} (A.erase S))).obj (op ⦋l₂⦌) :=
                (((joinSub k (downSub.{u} (A.erase S))) : SSet.{u}).map θ ⟨x.1, hx⟩).2
              change gApp l₂ (((joinSub k (downSub.{u} A)) : SSet.{u}).map θ x) =
                X.map θ (gApp l₁ x)
              dsimp only [gApp]; rw [dif_pos hx2, dif_pos hx]
              exact ConcreteCategory.congr_hom (f₁.1.naturality θ) ⟨x.1, hx⟩
            · let y := (hcover k l₁ x hx).choose
              have hy : (joinCellTop k S hSA hcard).app (op ⦋l₁⦌) y = x :=
                (hcover k l₁ x hx).choose_spec
              have hy2 : (joinCellTop k S hSA hcard).app (op ⦋l₂⦌)
                  (((joinSub k (⊤ : (Δ[m] : SSet.{u}).Subcomplex)) : SSet.{u}).map θ y) =
                  ((joinSub k (downSub.{u} A)) : SSet.{u}).map θ x := by
                rw [← hy]
                exact (ConcreteCategory.congr_hom
                  ((joinCellTop k S hSA hcard).naturality θ) y).symm
              change gApp l₂ (((joinSub k (downSub.{u} A)) : SSet.{u}).map θ x) =
                X.map θ (gApp l₁ x)
              exact (congr_arg (gApp l₂) hy2.symm).trans
                ((hg_f2 l₂ _).trans
                  ((ConcreteCategory.congr_hom (f₂.1.naturality θ) y).trans
                    (congr_arg (X.map θ)
                      ((hg_f2 l₁ y).symm.trans (congr_arg (gApp l₁) hy))))) }
      refine ⟨gHom, ?_⟩
      ext ⟨l⟩ z
      induction l using SimplexCategory.rec with | _ l =>
      by_cases hz : z.1 ∈ (downSub.{u} (A.erase S)).obj (op ⦋l⦌)
      · have hxz : ((joinRightIncl k (downSub.{u} A)).app (op ⦋l⦌) z).1 ∈
            (joinSub k (downSub.{u} (A.erase S))).obj (op ⦋l⦌) :=
          ((joinRightIncl k (downSub.{u} (A.erase S))).app (op ⦋l⦌) ⟨z.1, hz⟩).2
        change gApp l ((joinRightIncl k (downSub.{u} A)).app (op ⦋l⦌) z) = τ.app (op ⦋l⦌) z
        dsimp only [gApp]; rw [dif_pos hxz]
        exact ConcreteCategory.congr_hom (NatTrans.congr_app f₁.2 (op ⦋l⦌)) ⟨z.1, hz⟩
      · let β := SSet.stdSimplex.objEquiv z.1
        have hβS : Finset.univ.image β.toOrderHom = S := by
          have hβA : Finset.univ.image β.toOrderHom ∈ A :=
            (mem_downSub_iff hA β).mp z.2
          by_contra hne
          exact hz ((mem_downSub_iff hA' β).mpr (Finset.mem_erase.mpr ⟨hne, hβA⟩))
        have hin : ∀ a : Fin (l + 1), ∃ u : Fin (m + 1), β.toOrderHom a = γ.toOrderHom u := by
          intro a
          have : β.toOrderHom a ∈ Set.range γ.toOrderHom := by
            rw [cellEmbHom_range S hcard, ← hβS]
            exact Finset.mem_image_of_mem _ (Finset.mem_univ a)
          rcases this with ⟨u, hu⟩; exact ⟨u, hu.symm⟩
        let β₀ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌ :=
          SimplexCategory.Hom.mk
            { toFun := fun a => (hin a).choose
              monotone' := fun a b hab =>
                (cellEmbHom_strictMono S hcard).le_iff_le.mp
                  (by rw [← (hin a).choose_spec, ← (hin b).choose_spec]
                      exact β.toOrderHom.monotone hab) }
        let z₀ : ((⊤ : (Δ[m] : SSet.{u}).Subcomplex) : SSet.{u}).obj (op ⦋l⦌) :=
          ⟨SSet.stdSimplex.objEquiv.symm β₀, trivial⟩
        have hzz : (cellTopMap S hSA hcard).app (op ⦋l⦌) z₀ = z := by
          apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
          ext a : 3; exact (hin a).choose_spec.symm
        have hjz : (joinCellTop k S hSA hcard).app (op ⦋l⦌)
            ((joinRightIncl k ⊤).app (op ⦋l⦌) z₀) =
            (joinRightIncl k (downSub.{u} A)).app (op ⦋l⦌) z := by
          rw [← hzz]
          apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
          ext a : 3; apply Fin.ext
          change ((joinRightHom k γ).toOrderHom ((rightIncl k m).toOrderHom (β₀.toOrderHom a))).1 =
            k + 1 + (γ.toOrderHom (β₀.toOrderHom a)).1
          have hnk : ¬ ((rightIncl k m).toOrderHom (β₀.toOrderHom a)).1 ≤ k := by
            change ¬ k + 1 + (β₀.toOrderHom a).1 ≤ k; omega
          have htd : ((rightIncl k m).toOrderHom (β₀.toOrderHom a)).1 - (k + 1) < m + 1 := by
            change k + 1 + (β₀.toOrderHom a).1 - (k + 1) < m + 1
            have : (β₀.toOrderHom a).1 < m + 1 := (β₀.toOrderHom a).2; omega
          rw [joinRightHom_val_gt _ _ _ hnk htd]
          have hfeq : (⟨((rightIncl k m).toOrderHom (β₀.toOrderHom a)).1 - (k + 1), htd⟩ :
              Fin (m + 1)) = β₀.toOrderHom a := Fin.ext (by
            change k + 1 + (β₀.toOrderHom a).1 - (k + 1) = (β₀.toOrderHom a).1; omega)
          rw [hfeq]
        change gApp l ((joinRightIncl k (downSub.{u} A)).app (op ⦋l⦌) z) = τ.app (op ⦋l⦌) z
        have hf2z : f₂.1.app (op ⦋l⦌) ((joinRightIncl k ⊤).app (op ⦋l⦌) z₀) =
            τ.app (op ⦋l⦌) ((cellTopMap S hSA hcard).app (op ⦋l⦌) z₀) :=
          ConcreteCategory.congr_hom (NatTrans.congr_app f₂.2 (op ⦋l⦌)) z₀
        exact (congr_arg (gApp l) hjz.symm).trans
          ((hg_f2 l ((joinRightIncl k ⊤).app (op ⦋l⦌) z₀)).trans
            (hf2z.trans (congr_arg (τ.app (op ⦋l⦌)) hzz)))
    have glue_ext : ∀ (k : ℕ) (g₁ g₂ : (sliceSSet X (downSub.{u} A) τ).obj (op ⦋k⦌)),
        (sliceRes X hle τ).app (op ⦋k⦌) g₁ = (sliceRes X hle τ).app (op ⦋k⦌) g₂ →
        topR.app (op ⦋k⦌) g₁ = topR.app (op ⦋k⦌) g₂ → g₁ = g₂ := by
      intro k g₁ g₂ h1 h2
      apply Subtype.ext
      ext ⟨l⟩ x
      induction l using SimplexCategory.rec with | _ l =>
      by_cases hx : x.1 ∈ (joinSub k (downSub.{u} (A.erase S))).obj (op ⦋l⦌)
      · exact ConcreteCategory.congr_hom (NatTrans.congr_app (congr_arg Subtype.val h1) (op ⦋l⦌))
          ⟨x.1, hx⟩
      · rcases hcover k l x hx with ⟨y, rfl⟩
        exact ConcreteCategory.congr_hom (NatTrans.congr_app (congr_arg Subtype.val h2) (op ⦋l⦌)) y
    have glue_fst : ∀ k f₁ f₂ hfg,
        (sliceRes X hle τ).app (op ⦋k⦌) (glue k f₁ f₂ hfg) = f₁ := by
      intro k f₁ f₂ hfg; apply Subtype.ext; ext ⟨l⟩ x
      induction l using SimplexCategory.rec with | _ l =>
      exact dif_pos x.2
    have glue_snd : ∀ k f₁ f₂ hfg,
        topR.app (op ⦋k⦌) (glue k f₁ f₂ hfg) = f₂ := by
      intro k f₁ f₂ hfg; apply Subtype.ext; ext ⟨l⟩ y
      induction l using SimplexCategory.rec with | _ l =>
      by_cases hx : ((joinCellTop k S hSA hcard).app (op ⦋l⦌) y).1 ∈
          (joinSub k (downSub.{u} (A.erase S))).obj (op ⦋l⦌)
      · refine (dif_pos hx).trans ?_
        have hyb := hoverlap k l y hx
        exact (ConcreteCategory.congr_hom (NatTrans.congr_app hfg (op ⦋l⦌)) ⟨y.1, hyb⟩).symm
      · refine (dif_neg hx).trans ?_
        refine congr_arg (f₂.1.app (op ⦋l⦌)) ?_
        apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
        ext (a : Fin (l + 1)) : 3; apply hjr_inj k
        exact scHom_apply
          (congr_arg (fun z => SSet.stdSimplex.objEquiv z.1)
            (hcover k l _ hx).choose_spec) a
    have hcond : ∀ (s : PullbackCone botR (sliceRes X (le_top : boundary.{u} m ≤ ⊤) τTop))
        (k : ℕ) (z : s.pt _⦋k⦌),
        joinSubMono k (le_top : boundary.{u} m ≤ ⊤) ≫ (s.snd.app (op ⦋k⦌) z).1 =
          joinCellBnd k hA S hSA hcard ≫ (s.fst.app (op ⦋k⦌) z).1 := by
      intro s k z
      exact (congr_arg Subtype.val
        (ConcreteCategory.congr_hom (NatTrans.congr_app s.condition (op ⦋k⦌)) z)).symm
    refine IsPullback.of_isLimit' hsq ?_
    refine PullbackCone.IsLimit.mk _
      (fun s =>
        { app := fun k => TypeCat.ofHom fun z =>
            glue k.unop.len (s.fst.app (op ⦋k.unop.len⦌) z) (s.snd.app (op ⦋k.unop.len⦌) z)
              (hcond s k.unop.len z)
          naturality := by
            rintro ⟨k₁⟩ ⟨k₂⟩ φ
            induction k₁ using SimplexCategory.rec with | _ k₁ =>
            induction k₂ using SimplexCategory.rec with | _ k₂ =>
            ext z
            let g1 : (sliceSSet X (downSub A) τ) _⦋k₁⦌ :=
              glue k₁ (s.fst.app (op ⦋k₁⦌) z) (s.snd.app (op ⦋k₁⦌) z) (hcond s k₁ z)
            apply glue_ext k₂
            · have hn1 : s.fst.app (op ⦋k₂⦌) (s.pt.map φ z) =
                  (sliceSSet X (downSub (A.erase S)) (Subcomplex.homOfLE hle ≫ τ)).map φ
                    (s.fst.app (op ⦋k₁⦌) z) :=
                ConcreteCategory.congr_hom (s.fst.naturality φ) z
              have hn2 : (sliceRes X hle τ).app (op ⦋k₂⦌)
                    ((sliceSSet X (downSub A) τ).map φ g1) =
                  (sliceSSet X (downSub (A.erase S)) (Subcomplex.homOfLE hle ≫ τ)).map φ
                    ((sliceRes X hle τ).app (op ⦋k₁⦌) g1) :=
                (ConcreteCategory.congr_hom ((sliceRes X hle τ).naturality φ) g1).symm
              have hg1 : (sliceRes X hle τ).app (op ⦋k₁⦌) g1 = s.fst.app (op ⦋k₁⦌) z :=
                glue_fst k₁ _ _ (hcond s k₁ z)
              have hg2 : (sliceRes X hle τ).app (op ⦋k₂⦌)
                    (glue k₂ (s.fst.app (op ⦋k₂⦌) (s.pt.map φ z))
                      (s.snd.app (op ⦋k₂⦌) (s.pt.map φ z)) (hcond s k₂ (s.pt.map φ z))) =
                  s.fst.app (op ⦋k₂⦌) (s.pt.map φ z) :=
                glue_fst k₂ _ _ (hcond s k₂ (s.pt.map φ z))
              exact hg2.trans (hn1.trans ((congr_arg _ hg1.symm).trans hn2.symm))
            · have hn1 : s.snd.app (op ⦋k₂⦌) (s.pt.map φ z) =
                  (sliceSSet X ⊤ τTop).map φ (s.snd.app (op ⦋k₁⦌) z) :=
                ConcreteCategory.congr_hom (s.snd.naturality φ) z
              have hn2 : topR.app (op ⦋k₂⦌) ((sliceSSet X (downSub A) τ).map φ g1) =
                  (sliceSSet X ⊤ τTop).map φ (topR.app (op ⦋k₁⦌) g1) :=
                ConcreteCategory.congr_hom (topR.naturality φ) g1
              have hg1 : topR.app (op ⦋k₁⦌) g1 = s.snd.app (op ⦋k₁⦌) z :=
                glue_snd k₁ _ _ (hcond s k₁ z)
              have hg2 : topR.app (op ⦋k₂⦌)
                    (glue k₂ (s.fst.app (op ⦋k₂⦌) (s.pt.map φ z))
                      (s.snd.app (op ⦋k₂⦌) (s.pt.map φ z)) (hcond s k₂ (s.pt.map φ z))) =
                  s.snd.app (op ⦋k₂⦌) (s.pt.map φ z) :=
                glue_snd k₂ _ _ (hcond s k₂ (s.pt.map φ z))
              exact hg2.trans (hn1.trans ((congr_arg _ hg1.symm).trans hn2.symm)) })
      (fun s => by
        ext ⟨k⟩ z; induction k using SimplexCategory.rec with | _ k =>
        exact glue_fst k _ _ (hcond s k z))
      (fun s => by
        ext ⟨k⟩ z; induction k using SimplexCategory.rec with | _ k =>
        exact glue_snd k _ _ (hcond s k z))
      (fun s g hg1 hg2 => by
        ext ⟨k⟩ z; induction k using SimplexCategory.rec with | _ k =>
        apply glue_ext k
        · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg1 (op ⦋k⦌)) z).trans
            (glue_fst k _ _ (hcond s k z)).symm
        · exact (ConcreteCategory.congr_hom (NatTrans.congr_app hg2 (op ⦋k⦌)) z).trans
            (glue_snd k _ _ (hcond s k z)).symm)
  exact isRightFib_of_isPullback hpb (sliceRes_boundary_top_isRightFib X m τTop)

lemma sliceRes_downSub_bot_isRightFib (X : SSet.{u}) [Quasicategory X] {r : ℕ}
    (N : ℕ) : ∀ (A : Finset (Finset (Fin (r + 1)))),
      A.card = N → IsDownClosed A →
      ∀ (τ : (downSub.{u} A : SSet.{u}) ⟶ X),
        IsRightFib (sliceRes X (bot_le : ⊥ ≤ downSub.{u} A) τ) := by
  induction N with
  | zero =>
    intro A hN _ τ
    have hA0 : A = ∅ := Finset.card_eq_zero.mp hN
    have hbot : downSub.{u} A = ⊥ := by simp [downSub, hA0]
    have hle_bot : downSub.{u} A ≤ ⊥ := le_of_eq hbot
    intro n i _
    let isoE : sliceSSet X (downSub.{u} A) τ ≅
        sliceSSet X ⊥ (Subcomplex.homOfLE (bot_le : ⊥ ≤ downSub.{u} A) ≫ τ) :=
      { hom := sliceRes X bot_le τ
        inv :=
          { app := fun k => TypeCat.ofHom fun f =>
              ⟨joinSubMono k.unop.len hle_bot ≫ f.1, by
                ext l y
                have hy : y.1 ∈ (⊥ : (Δ[r] : SSet.{u}).Subcomplex).obj l := hle_bot l y.2
                exact False.elim hy⟩
            naturality := fun _ _ _ => rfl }
        hom_inv_id := by
          ext k f; apply Subtype.ext
          have h1 : joinSubMono k.unop.len hle_bot ≫
              joinSubMono k.unop.len (bot_le : ⊥ ≤ downSub.{u} A) = 𝟙 _ := by ext l y; rfl
          change joinSubMono k.unop.len hle_bot ≫ joinSubMono k.unop.len bot_le ≫ f.1 = f.1
          rw [← Category.assoc, h1, Category.id_comp]
        inv_hom_id := by
          ext k f; apply Subtype.ext
          have h1 : joinSubMono k.unop.len (bot_le : ⊥ ≤ downSub.{u} A) ≫
              joinSubMono k.unop.len hle_bot = 𝟙 _ := by ext l y; rfl
          change joinSubMono k.unop.len bot_le ≫ joinSubMono k.unop.len hle_bot ≫ f.1 = f.1
          rw [← Category.assoc, h1, Category.id_comp] }
    exact ⟨fun {t b} sq =>
      ⟨⟨{ l := b ≫ isoE.inv
          fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, isoE.hom_inv_id,
            Category.comp_id]
          fac_right := by rw [Category.assoc, isoE.inv_hom_id, Category.comp_id] }⟩⟩⟩
  | succ N ihN =>
    intro A hN hA τ
    have hAne : A.Nonempty := Finset.card_pos.mp (by omega)
    obtain ⟨S, hSA, hSmax⟩ := A.exists_max_image Finset.card hAne
    have hmax : ∀ ⦃U : Finset (Fin (r + 1))⦄, U ∈ A → S ⊆ U → U = S := fun U hU hSU =>
      (Finset.eq_of_subset_of_card_le hSU (hSmax U hU)).symm
    have hScard_pos : 0 < S.card := Finset.Nonempty.card_pos (hA hSA).1
    let m : ℕ := S.card - 1
    have hcard : S.card = m + 1 := by omega
    have hle : downSub.{u} (A.erase S) ≤ downSub.{u} A :=
      biSup_mono fun _ h => Finset.mem_of_mem_erase h
    have hA' : IsDownClosed (A.erase S) := by
      intro U hU
      rcases Finset.mem_erase.mp hU with ⟨hUS, hUA⟩
      refine ⟨(hA hUA).1, fun T hTU hTne => Finset.mem_erase.mpr ⟨?_, (hA hUA).2 hTU hTne⟩⟩
      rintro rfl; exact hUS (hmax hUA hTU)
    have h1 := sliceRes_erase_isRightFib X hA S hSA hmax hcard τ
    have h2 := ihN (A.erase S)
      (by rw [Finset.card_erase_of_mem hSA, hN]; rfl) hA' (Subcomplex.homOfLE hle ≫ τ)
    have hcomp : sliceRes X hle τ ≫ sliceRes X (bot_le : ⊥ ≤ downSub.{u} (A.erase S)) _ =
        sliceRes X (bot_le : ⊥ ≤ downSub.{u} A) τ := by
      ext k f; apply Subtype.ext
      have hjm : joinSubMono k.unop.len (bot_le : ⊥ ≤ downSub.{u} (A.erase S)) ≫
          joinSubMono k.unop.len hle = joinSubMono k.unop.len bot_le := by ext l y; rfl
      change joinSubMono k.unop.len bot_le ≫ joinSubMono k.unop.len hle ≫ f.1 =
        joinSubMono k.unop.len bot_le ≫ f.1
      rw [← Category.assoc, hjm]
    rw [← hcomp]
    exact isRightFib_comp h1 h2

def leftIncl (k d : ℕ) : (⦋k⦌ : SimplexCategory) ⟶ ⦋k + 1 + d⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun (i : Fin (k + 1)) =>
        ⟨i.1, by have : i.1 < k + 1 := i.2; change _ < k + 1 + d + 1; omega⟩
      monotone' := fun _ _ h => h }

def joinSubBotToStd (k d : ℕ) :
    (joinSub k (⊥ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ (Δ[k] : SSet.{u}) where
  app l := TypeCat.ofHom fun x =>
    let α := SSet.stdSimplex.objEquiv x.1
    have hle : ∀ i : Fin (l.unop.len + 1), (α.toOrderHom i).1 < k + 1 := by
      intro i
      by_contra hnot
      have hgt : k < (α.toOrderHom i).1 := by omega
      let ι : (⦋0⦌ : SimplexCategory) ⟶ ⦋l.unop.len⦌ :=
        SimplexCategory.const ⦋0⦌ ⦋l.unop.len⦌ i
      let β : (⦋0⦌ : SimplexCategory) ⟶ ⦋d⦌ :=
        SimplexCategory.const ⦋0⦌ ⦋d⦌ ⟨(α.toOrderHom i).1 - (k + 1), by
          have : (α.toOrderHom i).1 < k + 1 + d + 1 := (α.toOrderHom i).2
          change _ < d + 1; omega⟩
      have heq : ι ≫ (show (⦋l.unop.len⦌ : SimplexCategory) ⟶ ⦋k + 1 + d⦌ from α) =
          β ≫ rightIncl k d := by
        ext t : 3; apply Fin.ext
        change (α.toOrderHom i).1 = k + 1 + ((α.toOrderHom i).1 - (k + 1))
        omega
      exact x.2 0 ι β heq
    SSet.stdSimplex.objEquiv.symm
      (SimplexCategory.Hom.mk
        { toFun := fun i => ⟨(α.toOrderHom i).1, hle i⟩
          monotone' := fun a b hab => Fin.le_def.mpr (α.toOrderHom.monotone hab) })
  naturality _ _ _ := rfl

def stdToJoinSubBot (k d : ℕ) :
    (Δ[k] : SSet.{u}) ⟶ (joinSub k (⊥ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) where
  app l := TypeCat.ofHom fun x =>
    ⟨(SSet.stdSimplex.map (leftIncl k d)).app l x, by
      intro d' ι β heq
      have hv := congr_arg Fin.val (scHom_apply heq 0)
      have hlt : ((SSet.stdSimplex.objEquiv x).toOrderHom (ι.toOrderHom 0)).1 < k + 1 :=
        ((SSet.stdSimplex.objEquiv x).toOrderHom (ι.toOrderHom 0)).2
      change ((SSet.stdSimplex.objEquiv x).toOrderHom (ι.toOrderHom 0)).1 =
        k + 1 + (β.toOrderHom 0).1 at hv
      omega⟩
  naturality _ _ _ := rfl

def sliceBotIso (X : SSet.{u}) (d : ℕ)
    (τ₀ : ((⊥ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X) :
    sliceSSet X ⊥ τ₀ ≅ X where
  hom :=
    { app := fun k => TypeCat.ofHom fun f =>
        SSet.yonedaEquiv (stdToJoinSubBot k.unop.len d ≫ f.1)
      naturality := by
        rintro ⟨k₁⟩ ⟨k₂⟩ φ
        induction k₁ using SimplexCategory.rec with | _ k₁ =>
        induction k₂ using SimplexCategory.rec with | _ k₂ =>
        ext f
        have hcomm : stdToJoinSubBot k₂ d ≫ joinSubMap φ.unop ⊥ =
            SSet.stdSimplex.map φ.unop ≫ stdToJoinSubBot k₁ d := by
          ext l x; apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
          ext t : 3; apply Fin.ext
          let idx := (SSet.stdSimplex.objEquiv x).toOrderHom t
          have hle : idx.1 ≤ k₂ := by
            have : idx.1 < k₂ + 1 := idx.2; omega
          change ((joinMapHom φ.unop d).toOrderHom ⟨idx.1, _⟩).1 = (φ.unop.toOrderHom idx).1
          rw [joinMapHom_val_le _ _ _ hle]
        change SSet.yonedaEquiv (stdToJoinSubBot k₂ d ≫ joinSubMap φ.unop ⊥ ≫ f.1) =
          X.map φ (SSet.yonedaEquiv (stdToJoinSubBot k₁ d ≫ f.1))
        rw [← Category.assoc, hcomm, Category.assoc, SSet.yonedaEquiv_comp]
        let g := stdToJoinSubBot k₁ d ≫ f.1
        have hn := ConcreteCategory.congr_hom (g.naturality φ)
          (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k₁⦌))
        refine (congr_arg (g.app (op ⦋k₂⦌)) ?_).trans hn
        apply SSet.stdSimplex.objEquiv.injective
        exact (Category.id_comp φ.unop).trans (Category.comp_id φ.unop).symm }
  inv :=
    { app := fun k => TypeCat.ofHom fun x =>
        ⟨joinSubBotToStd k.unop.len d ≫ SSet.yonedaEquiv.symm x, by
          ext l y; exact y.2.elim⟩
      naturality := by
        rintro ⟨k₁⟩ ⟨k₂⟩ φ
        induction k₁ using SimplexCategory.rec with | _ k₁ =>
        induction k₂ using SimplexCategory.rec with | _ k₂ =>
        ext x; apply Subtype.ext
        have hcomm : joinSubMap φ.unop ⊥ ≫ joinSubBotToStd k₁ d =
            joinSubBotToStd k₂ d ≫ SSet.stdSimplex.map φ.unop := by
          ext l y; apply SSet.stdSimplex.objEquiv.injective
          ext t : 3; apply Fin.ext
          have hle : ((SSet.stdSimplex.objEquiv y.1).toOrderHom t).1 ≤ k₂ := by
            have : ((SSet.stdSimplex.objEquiv ((joinSubBotToStd k₂ d).app l y)).toOrderHom t).1 < k₂
              + 1 :=
              ((SSet.stdSimplex.objEquiv ((joinSubBotToStd k₂ d).app l y)).toOrderHom t).2
            exact Nat.le_of_lt_succ this
          change ((joinMapHom φ.unop d).toOrderHom
            ((SSet.stdSimplex.objEquiv y.1).toOrderHom t)).1 =
            (φ.unop.toOrderHom ⟨((SSet.stdSimplex.objEquiv y.1).toOrderHom t).1, _⟩).1
          rw [joinMapHom_val_le _ _ _ hle]
        have hyon : SSet.stdSimplex.map φ.unop ≫ SSet.yonedaEquiv.symm x =
            SSet.yonedaEquiv.symm (X.map φ x) := by
          apply SSet.yonedaEquiv.injective
          rw [Equiv.apply_symm_apply, SSet.yonedaEquiv_comp]
          have hn := ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm x).naturality φ)
            (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋k₁⦌))
          refine ((congr_arg ((SSet.yonedaEquiv.symm x).app (op ⦋k₂⦌)) ?_).trans hn).trans
            (congr_arg (X.map φ) (Equiv.apply_symm_apply SSet.yonedaEquiv x))
          apply SSet.stdSimplex.objEquiv.injective
          exact (Category.id_comp φ.unop).trans (Category.comp_id φ.unop).symm
        have hgoal : joinSubMap φ.unop ⊥ ≫ joinSubBotToStd k₁ d ≫ SSet.yonedaEquiv.symm x =
            joinSubBotToStd k₂ d ≫ SSet.yonedaEquiv.symm (X.map φ x) := by
          rw [← Category.assoc, hcomm, Category.assoc, hyon]
        exact hgoal.symm }
  hom_inv_id := by
    ext ⟨k⟩ f; induction k using SimplexCategory.rec with | _ k =>
    apply Subtype.ext
    have hid : joinSubBotToStd k d ≫ stdToJoinSubBot k d = 𝟙 _ := by
      ext l y; apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective; ext t : 3; rfl
    change joinSubBotToStd k d ≫
        SSet.yonedaEquiv.symm (SSet.yonedaEquiv (stdToJoinSubBot k d ≫ f.1)) = f.1
    rw [Equiv.symm_apply_apply, ← Category.assoc, hid, Category.id_comp]
  inv_hom_id := by
    ext ⟨k⟩ x; induction k using SimplexCategory.rec with | _ k =>
    have hid : stdToJoinSubBot k d ≫ joinSubBotToStd k d = 𝟙 _ := by
      ext l y; apply SSet.stdSimplex.objEquiv.injective; ext t : 3; rfl
    change SSet.yonedaEquiv (stdToJoinSubBot k d ≫ joinSubBotToStd k d ≫ SSet.yonedaEquiv.symm x) =
      x
    rw [← Category.assoc, hid, Category.id_comp, Equiv.apply_symm_apply]

lemma sliceBoundaryToBase_isRightFib (X : SSet.{u}) [Quasicategory X] (d : ℕ)
    (τ : (boundary.{u} d : SSet.{u}) ⟶ X) :
    IsRightFib (sliceRes X (bot_le : ⊥ ≤ boundary.{u} d) τ ≫ (sliceBotIso X d _).hom) := by
  let A : Finset (Finset (Fin (d + 1))) :=
    Finset.univ.filter fun S : Finset (Fin (d + 1)) => S.Nonempty ∧ S ≠ Finset.univ
  have hA : IsDownClosed A := by
    intro S hS
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
    refine ⟨hS.1, fun T hTS hTne => ?_⟩
    simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
    refine ⟨hTne, fun hTu => hS.2 (Finset.eq_univ_of_forall fun i => hTS (hTu ▸ Finset.mem_univ i))⟩
  have hEq : downSub.{u} A = boundary.{u} d := by
    apply le_antisymm
    · simp only [downSub, iSup_le_iff]
      intro S hS
      simp only [A, Finset.mem_filter, Finset.mem_univ, true_and] at hS
      have hex : ∃ v : Fin (d + 1), v ∉ S := by
        by_contra hall; push Not at hall
        exact hS.2 (Finset.eq_univ_of_forall hall)
      rcases hex with ⟨v, hv⟩
      rw [SSet.boundary_eq_iSup]
      refine le_iSup_of_le v ((SSet.stdSimplex.face_le_face_iff _ _).mpr fun x hx => ?_)
      simp only [Finset.mem_compl, Finset.mem_singleton]
      rintro rfl; exact hv hx
    · rw [SSet.boundary_eq_iSup, iSup_le_iff]
      intro v
      by_cases hne : ({v}ᶜ : Finset (Fin (d + 1))).Nonempty
      · have hmem : ({v}ᶜ : Finset (Fin (d + 1))) ∈ A := by
          simp only [A, Finset.mem_filter, Finset.mem_univ, true_and]
          refine ⟨hne, fun h => ?_⟩
          have : v ∈ ({v}ᶜ : Finset (Fin (d + 1))) := h ▸ Finset.mem_univ v
          simp at this
        exact le_biSup (fun S => SSet.stdSimplex.face S) hmem
      · have hempty : ({v}ᶜ : Finset (Fin (d + 1))) = ∅ := Finset.not_nonempty_iff_eq_empty.mp hne
        rw [hempty, SSet.stdSimplex.face_empty]; exact bot_le
  have h1 : IsRightFib (sliceRes X (bot_le : ⊥ ≤ downSub.{u} A)
      (Subcomplex.homOfLE (le_of_eq hEq) ≫ τ)) :=
    sliceRes_downSub_bot_isRightFib X A.card A rfl hA _
  have h2 : IsRightFib (sliceRes X (bot_le : ⊥ ≤ boundary.{u} d) τ) := by
    let isoB : sliceSSet X (boundary.{u} d) τ ≅
        sliceSSet X (downSub.{u} A) (Subcomplex.homOfLE (le_of_eq hEq) ≫ τ) :=
      { hom := sliceRes X (le_of_eq hEq) τ
        inv :=
          { app := fun k => TypeCat.ofHom fun f =>
              ⟨joinSubMono k.unop.len (le_of_eq hEq.symm) ≫ f.1, by
                have : joinRightIncl k.unop.len (boundary.{u} d) ≫
                    joinSubMono k.unop.len (le_of_eq hEq.symm) =
                    Subcomplex.homOfLE (le_of_eq hEq.symm) ≫
                      joinRightIncl k.unop.len (downSub.{u} A) := rfl
                rw [← Category.assoc, this, Category.assoc, f.2]; rfl⟩
            naturality := fun _ _ _ => rfl }
        hom_inv_id := by ext k f; apply Subtype.ext; rfl
        inv_hom_id := by ext k f; apply Subtype.ext; rfl }
    have hfac : sliceRes X (bot_le : ⊥ ≤ boundary.{u} d) τ =
        isoB.hom ≫ sliceRes X (bot_le : ⊥ ≤ downSub.{u} A) _ := rfl
    rw [hfac]
    exact isRightFib_comp (fun _ _ _ => ⟨fun {t b} sq =>
      ⟨⟨{ l := b ≫ isoB.inv
          fac_left := by rw [← Category.assoc, ← sq.w, Category.assoc, isoB.hom_inv_id,
            Category.comp_id]
          fac_right := by rw [Category.assoc, isoB.inv_hom_id, Category.comp_id] }⟩⟩⟩) h1
  exact isRightFib_comp h2 (fun _ _ _ => inferInstance)

end SliceCellInduction

section QCatHoAndRightFib

lemma qcat_fill_faces {X : SSet.{u}} [Quasicategory X] {n : ℕ} (i : Fin (n + 3))
    (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (F : (j : Fin (n + 3)) → j ≠ i → X _⦋n + 1⦌)
    (hcompat : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      X.δ (j.castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last k)))) (F k hk) =
        X.δ (k.pred (Fin.ne_zero_of_lt hjk)) (F j hj)) :
    ∃ ω : X _⦋n + 2⦌, ∀ (j : Fin (n + 3)) (hj : j ≠ i), X.δ j ω = F j hj := by
  let hf := hornIsCompatible_of_faces i F hcompat
  rcases Quasicategory.hornFilling h0 hn hf.desc with ⟨σ, hσ⟩
  refine ⟨SSet.yonedaEquiv σ, fun j hj => ?_⟩
  have hface := hf.ι_desc j hj
  rw [hσ, ← Category.assoc, horn.ι_ι] at hface
  have := congr_arg SSet.yonedaEquiv hface
  rwa [yonedaEquiv_delta_comp, Equiv.apply_symm_apply] at this

lemma qcat_fill21 {X : SSet.{u}} [Quasicategory X] (e₀₁ e₁₂ : X _⦋1⦌)
    (h : X.δ 0 e₀₁ = X.δ 1 e₁₂) :
    ∃ τ : X _⦋2⦌, X.δ 2 τ = e₀₁ ∧ X.δ 0 τ = e₁₂ := by
  let F : (j : Fin 3) → j ≠ 1 → X _⦋1⦌ := fun j _ => if j = 0 then e₁₂ else e₀₁
  rcases qcat_fill_faces (X := X) (n :=
    0) 1 (Fin.lt_def.mpr (by simp)) (Fin.lt_def.mpr (by simp [Fin.last]))
    F (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k
      all_goals try contradiction
      exact h) with ⟨τ, hτ⟩
  exact ⟨τ, hτ 2 (by simp), hτ 0 (by simp)⟩

lemma qcat_fill31 {X : SSet.{u}} [Quasicategory X] (f₀ f₂ f₃ : X _⦋2⦌)
    (h02 : X.δ 0 f₂ = X.δ 1 f₀) (h03 : X.δ 0 f₃ = X.δ 2 f₀) (h23 : X.δ 2 f₃ = X.δ 2 f₂) :
    ∃ τ : X _⦋2⦌, X.δ 2 τ = X.δ 1 f₃ ∧ X.δ 0 τ = X.δ 0 f₀ ∧ X.δ 1 τ = X.δ 1 f₂ := by
  let F : (j : Fin 4) → j ≠ 1 → X _⦋2⦌ := fun j _ =>
    if j = 0 then f₀ else if j = 2 then f₂ else f₃
  rcases qcat_fill_faces (X := X) (n := 1) 1 (Fin.lt_def.mpr (by simp))
    (Fin.lt_def.mpr (by simp [Fin.last])) F (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k
      all_goals try contradiction
      · simpa [F] using h02
      · simpa [F] using h03
      · exact h23) with ⟨ω, hω⟩
  refine ⟨X.δ 1 ω, ?_, ?_, ?_⟩
  · exact (X.δ_comp_δ_apply (n := 1) (i := 1) (j := 2) (by simp) ω).symm.trans
      (congr_arg (X.δ 1) (hω 3 (by simp)))
  · exact (X.δ_comp_δ_apply (n := 1) (i := 0) (j := 0) (by simp) ω).trans
      (congr_arg (X.δ 0) (hω 0 (by simp)))
  · exact (X.δ_comp_δ_apply (n := 1) (i := 1) (j := 1) (by simp) ω).symm.trans
      (congr_arg (X.δ 1) (hω 2 (by simp)))

lemma qcat_fill32 {X : SSet.{u}} [Quasicategory X] (f₀ f₁ f₃ : X _⦋2⦌)
    (h01 : X.δ 0 f₁ = X.δ 0 f₀) (h03 : X.δ 0 f₃ = X.δ 2 f₀) (h13 : X.δ 1 f₃ = X.δ 2 f₁) :
    ∃ τ : X _⦋2⦌, X.δ 2 τ = X.δ 2 f₃ ∧ X.δ 0 τ = X.δ 1 f₀ ∧ X.δ 1 τ = X.δ 1 f₁ := by
  let F : (j : Fin 4) → j ≠ 2 → X _⦋2⦌ := fun j _ =>
    if j = 0 then f₀ else if j = 1 then f₁ else f₃
  rcases qcat_fill_faces (X := X) (n := 1) 2 (Fin.lt_def.mpr (by simp))
    (Fin.lt_def.mpr (by simp [Fin.last])) F (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k
      all_goals try contradiction
      · simpa [F] using h01
      · simpa [F] using h03
      · simpa [F] using h13) with ⟨ω, hω⟩
  refine ⟨X.δ 2 ω, ?_, ?_, ?_⟩
  · exact (X.δ_comp_δ_apply (n := 1) (i := 2) (j := 2) (by simp) ω).symm.trans
      (congr_arg (X.δ 2) (hω 3 (by simp)))
  · exact (X.δ_comp_δ_apply (n := 1) (i := 0) (j := 1) (by simp) ω).trans
      (congr_arg (X.δ 1) (hω 0 (by simp)))
  · exact (X.δ_comp_δ_apply (n := 1) (i := 1) (j := 1) (by simp) ω).trans
      (congr_arg (X.δ 1) (hω 1 (by simp)))

instance instQuasicategory₂OfQCat (X : SSet.{u}) [Quasicategory X] :
    Truncated.Quasicategory₂ ((SSet.truncation 2).obj X) where
  fill21 {x₀ x₁ x₂} e₀₁ e₁₂ := by
    let a1 : X _⦋1⦌ := e₀₁.edge
    let a2 : X _⦋1⦌ := e₁₂.edge
    have h01s : X.δ 1 a1 = x₀ := e₀₁.src_eq
    have h01t : X.δ 0 a1 = x₁ := e₀₁.tgt_eq
    have h12s : X.δ 1 a2 = x₁ := e₁₂.src_eq
    have h12t : X.δ 0 a2 = x₂ := e₁₂.tgt_eq
    rcases qcat_fill21 (X := X) a1 a2 (h01t.trans h12s.symm) with ⟨τ, h2, h0⟩
    have hs : X.δ 1 (X.δ 1 τ) = x₀ :=
      ((X.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) τ).symm.trans
        (congr_arg (X.δ (1 : Fin 2)) h2)).trans h01s
    have ht : X.δ 0 (X.δ 1 τ) = x₂ :=
      ((X.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by simp) τ).trans
        (congr_arg (X.δ (0 : Fin 2)) h0)).trans h12t
    exact ⟨⟨X.δ 1 τ, hs, ht⟩, ⟨τ, h2, h0, rfl⟩⟩
  fill31 f₃ f₀ f₂ := by
    let s₀ : X _⦋2⦌ := f₀.simplex; let s₂ : X _⦋2⦌ := f₂.simplex; let s₃ : X _⦋2⦌ := f₃.simplex
    rcases qcat_fill31 (X := X) s₀ s₂ s₃
      (show X.δ 0 s₂ = X.δ 1 s₀ from f₂.d₀.trans f₀.d₁.symm)
      (show X.δ 0 s₃ = X.δ 2 s₀ from f₃.d₀.trans f₀.d₂.symm)
      (show X.δ 2 s₃ = X.δ 2 s₂ from f₃.d₂.trans f₂.d₂.symm)
      with ⟨τ, h2, h0, h1⟩
    exact ⟨⟨τ, h2.trans f₃.d₁, h0.trans f₀.d₀, h1.trans f₂.d₁⟩⟩
  fill32 f₃ f₀ f₁ := by
    let s₀ : X _⦋2⦌ := f₀.simplex; let s₁ : X _⦋2⦌ := f₁.simplex; let s₃ : X _⦋2⦌ := f₃.simplex
    rcases qcat_fill32 (X := X) s₀ s₁ s₃
      (show X.δ 0 s₁ = X.δ 0 s₀ from f₁.d₀.trans f₀.d₀.symm)
      (show X.δ 0 s₃ = X.δ 2 s₀ from f₃.d₀.trans f₀.d₂.symm)
      (show X.δ 1 s₃ = X.δ 2 s₁ from f₃.d₁.trans f₁.d₂.symm)
      with ⟨τ, h2, h0, h1⟩
    exact ⟨⟨τ, h2.trans f₃.d₂, h0.trans f₀.d₁, h1.trans f₁.d₁⟩⟩

abbrev QHo (X : SSet.{u}) : Type u :=
  Truncated.HomotopyCategory₂ ((SSet.truncation 2).obj X)

def qObj {X : SSet.{u}} (x : X _⦋0⦌) : QHo X :=
  Truncated.HomotopyCategory₂.mk x

def qEdge {X : SSet.{u}} {x y : X _⦋0⦌} (e : X _⦋1⦌) (hs : X.δ 1 e = x) (ht : X.δ 0 e = y) :
    Truncated.Edge (X := (SSet.truncation 2).obj X) x y where
  edge := e
  src_eq := hs
  tgt_eq := ht

def qHom {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌} (e : X _⦋1⦌)
    (hs : X.δ 1 e = x) (ht : X.δ 0 e = y) : qObj x ⟶ qObj y :=
  Truncated.HomotopyCategory₂.homMk (qEdge e hs ht)

lemma qHom_id {X : SSet.{u}} [Quasicategory X] (x : X _⦋0⦌) :
    qHom (X.σ 0 x) (X.δ_comp_σ_succ_apply (0 : Fin 1) x)
      (X.δ_comp_σ_self_apply (0 : Fin 1) x) = 𝟙 (qObj x) := rfl

lemma qHom_comp_of_simplex {X : SSet.{u}} [Quasicategory X] {x y z : X _⦋0⦌}
    {e₀₁ e₁₂ e₀₂ : X _⦋1⦌}
    (hs01 : X.δ 1 e₀₁ = x) (ht01 : X.δ 0 e₀₁ = y)
    (hs12 : X.δ 1 e₁₂ = y) (ht12 : X.δ 0 e₁₂ = z)
    (hs02 : X.δ 1 e₀₂ = x) (ht02 : X.δ 0 e₀₂ = z)
    (τ : X _⦋2⦌) (h2 : X.δ 2 τ = e₀₁) (h0 : X.δ 0 τ = e₁₂) (h1 : X.δ 1 τ = e₀₂) :
    qHom e₀₁ hs01 ht01 ≫ qHom e₁₂ hs12 ht12 = qHom e₀₂ hs02 ht02 :=
  (Truncated.Edge.CompStruct.nonempty_iff.mp ⟨⟨τ, h2, h0, h1⟩⟩)

lemma exists_simplex_of_qHom_comp {X : SSet.{u}} [Quasicategory X] {x y z : X _⦋0⦌}
    {e₀₁ e₁₂ e₀₂ : X _⦋1⦌}
    (hs01 : X.δ 1 e₀₁ = x) (ht01 : X.δ 0 e₀₁ = y)
    (hs12 : X.δ 1 e₁₂ = y) (ht12 : X.δ 0 e₁₂ = z)
    (hs02 : X.δ 1 e₀₂ = x) (ht02 : X.δ 0 e₀₂ = z)
    (heq : qHom e₀₁ hs01 ht01 ≫ qHom e₁₂ hs12 ht12 = qHom e₀₂ hs02 ht02) :
    ∃ τ : X _⦋2⦌, X.δ 2 τ = e₀₁ ∧ X.δ 0 τ = e₁₂ ∧ X.δ 1 τ = e₀₂ := by
  rcases Truncated.Edge.CompStruct.nonempty_iff.mpr heq with ⟨c⟩
  exact ⟨c.simplex, c.d₂, c.d₀, c.d₁⟩

def HasTwoSidedInv {X : SSet.{u}} (e : X _⦋1⦌) : Prop :=
  ∃ (g : X _⦋1⦌) (α β : X _⦋2⦌),
    X.δ 1 g = X.δ 0 e ∧ X.δ 0 g = X.δ 1 e ∧
    X.δ 2 α = e ∧ X.δ 0 α = g ∧ X.δ 1 α = X.σ 0 (X.δ 1 e) ∧
    X.δ 2 β = g ∧ X.δ 0 β = e ∧ X.δ 1 β = X.σ 0 (X.δ 0 e)

lemma hasTwoSidedInv_iff_isIso {X : SSet.{u}} [Quasicategory X] {x y : X _⦋0⦌}
    (e : X _⦋1⦌) (hs : X.δ 1 e = x) (ht : X.δ 0 e = y) :
    HasTwoSidedInv e ↔ IsIso (qHom e hs ht) := by
  constructor
  · rintro ⟨g, α, β, hgs, hgt, hα2, hα0, hα1, hβ2, hβ0, hβ1⟩
    refine ⟨⟨qHom g (hgs.trans ht) (hgt.trans hs), ?_, ?_⟩⟩
    · rw [← qHom_id x]
      exact qHom_comp_of_simplex hs ht (hgs.trans ht) (hgt.trans hs) _ _ α hα2 hα0
        (hα1.trans (congr_arg (X.σ 0) hs))
    · rw [← qHom_id y]
      exact qHom_comp_of_simplex (hgs.trans ht) (hgt.trans hs) hs ht _ _ β hβ2 hβ0
        (hβ1.trans (congr_arg (X.σ 0) ht))
  · intro hiso
    obtain ⟨ge, hge⟩ := Truncated.HomotopyCategory₂.homMk_surjective (inv (qHom e hs ht))
    rcases exists_simplex_of_qHom_comp hs ht ge.src_eq ge.tgt_eq
      (X.δ_comp_σ_succ_apply (0 : Fin 1) x) (X.δ_comp_σ_self_apply (0 : Fin 1) x)
      (by
        have h1 : qHom e hs ht ≫ inv (qHom e hs ht) = 𝟙 (qObj x) := IsIso.hom_inv_id (qHom e hs ht)
        exact (congr_arg (qHom e hs ht ≫ ·) hge).trans h1) with ⟨α, hα2, hα0, hα1⟩
    rcases exists_simplex_of_qHom_comp ge.src_eq ge.tgt_eq hs ht
      (X.δ_comp_σ_succ_apply (0 : Fin 1) y) (X.δ_comp_σ_self_apply (0 : Fin 1) y)
      (by
        have h1 : inv (qHom e hs ht) ≫ qHom e hs ht = 𝟙 (qObj y) := IsIso.inv_hom_id (qHom e hs ht)
        exact (congr_arg (· ≫ qHom e hs ht) hge).trans h1) with ⟨β, hβ2, hβ0, hβ1⟩
    exact ⟨ge.edge, α, β, ge.src_eq.trans ht.symm, ge.tgt_eq.trans hs.symm,
      hα2, hα0, hα1.trans (congr_arg (X.σ 0) hs.symm),
      hβ2, hβ0, hβ1.trans (congr_arg (X.σ 0) ht.symm)⟩

lemma qcat_of_isRightFib {E B : SSet.{u}} (p : E ⟶ B) (hp : IsRightFib p)
    [Quasicategory B] : Quasicategory E where
  hornFilling' n i σ₀ h0 hn := by
    rcases Quasicategory.hornFilling h0 hn (σ₀ ≫ p) with ⟨τ, hτ⟩
    have := hp (n + 2) i h0
    have hsq : CommSq σ₀ (Λ[n + 2, i].ι : _ ⟶ (Δ[n + 2] : SSet.{u})) p τ := ⟨hτ⟩
    exact ⟨hsq.lift, hsq.fac_left.symm⟩

lemma isRightFib_lift_faces {E B : SSet.{u}} {p : E ⟶ B} (hp : IsRightFib p)
    {n : ℕ} (i : Fin (n + 3)) (hi : 0 < i)
    (F : (j : Fin (n + 3)) → j ≠ i → E _⦋n + 1⦌)
    (hcompat : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      E.δ (j.castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last k)))) (F k hk) =
        E.δ (k.pred (Fin.ne_zero_of_lt hjk)) (F j hj))
    (τ : B _⦋n + 2⦌)
    (hτ : ∀ (j : Fin (n + 3)) (hj : j ≠ i), B.δ j τ = p.app (op ⦋n + 1⦌) (F j hj)) :
    ∃ ω : E _⦋n + 2⦌, p.app (op ⦋n + 2⦌) ω = τ ∧
      ∀ (j : Fin (n + 3)) (hj : j ≠ i), E.δ j ω = F j hj := by
  have := hp (n + 2) i hi
  let hf := hornIsCompatible_of_faces i F hcompat
  have hsq : CommSq hf.desc (Λ[n + 2, i].ι : _ ⟶ (Δ[n + 2] : SSet.{u})) p
      (SSet.yonedaEquiv.symm τ) := by
    refine ⟨horn.hom_ext' fun j hj => ?_⟩
    rw [← Category.assoc, hf.ι_desc, ← Category.assoc, horn.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, hτ j hj, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv hsq.lift, ?_, fun j hj => ?_⟩
  · have := congr_arg SSet.yonedaEquiv hsq.fac_right
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  · have hface := hf.ι_desc j hj
    rw [← hsq.fac_left, ← Category.assoc, horn.ι_ι] at hface
    have := congr_arg SSet.yonedaEquiv hface
    rwa [yonedaEquiv_delta_comp, Equiv.apply_symm_apply] at this

lemma isRightFib_lift_edge1 {E B : SSet.{u}} {p : E ⟶ B} (hp : IsRightFib p)
    (y : E _⦋0⦌) (eb : B _⦋1⦌) (heb : B.δ 0 eb = p.app (op ⦋0⦌) y) :
    ∃ e : E _⦋1⦌, p.app (op ⦋1⦌) e = eb ∧ E.δ 0 e = y := by
  have := hp 1 1 (Fin.lt_def.mpr (by simp))
  let topE : (Λ[1, 1] : SSet.{u}) ⟶ E :=
    Λ[1, 1].ι ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫ SSet.yonedaEquiv.symm y
  have htop0 : ∀ (hj : (0 : Fin 2) ≠ 1), horn.ι 1 0 hj ≫ topE = SSet.yonedaEquiv.symm y := by
    intro hj; dsimp only [topE]
    rw [← Category.assoc, horn.ι_ι, ← Category.assoc]
    have hmap : SSet.stdSimplex.δ (0 : Fin 2) ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = 𝟙 _ := by
      rw [← SSet.stdSimplex.map_id]
      exact (SSet.stdSimplex.map_comp _ _).symm.trans
        (congr_arg SSet.stdSimplex.map (sc_hom_zero_ext _ _))
    rw [hmap, Category.id_comp]
  have hsq : CommSq topE (Λ[1, 1].ι : _ ⟶ (Δ[1] : SSet.{u})) p
      (SSet.yonedaEquiv.symm eb) := by
    refine ⟨horn.hom_ext' fun j hj => ?_⟩
    have hj0 : j = 0 := by fin_cases j <;> simp_all
    subst hj0
    rw [← Category.assoc, htop0 hj, ← Category.assoc, horn.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, heb, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv hsq.lift, ?_, ?_⟩
  · have := congr_arg SSet.yonedaEquiv hsq.fac_right
    rwa [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply] at this
  · have hface := htop0 (by simp)
    rw [← hsq.fac_left, ← Category.assoc, horn.ι_ι] at hface
    have := congr_arg SSet.yonedaEquiv hface
    rwa [yonedaEquiv_delta_comp, Equiv.apply_symm_apply] at this

lemma isRightFib_left_inv_step {E B : SSet.{u}} {p : E ⟶ B} (hp : IsRightFib p)
    (e : E _⦋1⦌) (hinv : HasTwoSidedInv (p.app (op ⦋1⦌) e)) :
    ∃ (g : E _⦋1⦌) (β : E _⦋2⦌),
      E.δ 1 g = E.δ 0 e ∧ E.δ 0 g = E.δ 1 e ∧
      E.δ 2 β = g ∧ E.δ 0 β = e ∧ E.δ 1 β = E.σ 0 (E.δ 0 e) ∧
      HasTwoSidedInv (p.app (op ⦋1⦌) g) := by
  rcases hinv with ⟨gb, αb, βb, hgs, hgt, hα2, hα0, hα1, hβ2, hβ0, hβ1⟩
  let e1 : E _⦋0⦌ := E.δ 0 e
  let F : (j : Fin 3) → j ≠ 2 → E _⦋1⦌ := fun j _ => if j = 0 then e else E.σ 0 e1
  rcases isRightFib_lift_faces hp (n := 0) 2 (Fin.lt_def.mpr (by simp)) F
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k
      all_goals try contradiction
      simpa [F] using E.δ_comp_σ_self_apply (0 : Fin 1) e1)
    βb
    (by
      intro j hj
      fin_cases j
      · exact hβ0
      · dsimp [F, e1]
        rw [hβ1]
        have hn0 := ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ (n := 0) 0).op) e
        have hnσ := ConcreteCategory.congr_hom (p.naturality (SimplexCategory.σ (n :=
          0) 0).op) (E.δ 0 e)
        exact (congr_arg (B.σ 0) hn0.symm).trans hnσ.symm
      · exact (hj rfl).elim)
    with ⟨β, hβp, hβf⟩
  have h0 : E.δ 0 β = e := hβf 0 (by simp)
  have h1 : E.δ 1 β = E.σ 0 e1 := hβf 1 (by simp)
  let g : E _⦋1⦌ := E.δ 2 β
  have hgs' : E.δ 1 g = E.δ 0 e :=
    (E.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) β).trans
      ((congr_arg (E.δ 1) h1).trans (E.δ_comp_σ_succ_apply (0 : Fin 1) e1))
  have hgt' : E.δ 0 g = E.δ 1 e :=
    (E.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by simp) β).trans
      (congr_arg (E.δ 1) h0)
  have hpg : p.app (op ⦋1⦌) g = gb :=
    (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ (n := 1) 2).op) β).trans
      ((congr_arg (B.δ 2) hβp).trans hβ2)
  have hgInv : HasTwoSidedInv (p.app (op ⦋1⦌) g) := by
    rw [hpg]
    exact ⟨p.app (op ⦋1⦌) e, βb, αb, hgt.symm, hgs.symm, hβ2, hβ0,
      hβ1.trans (congr_arg (B.σ 0) hgs.symm), hα2, hα0,
      hα1.trans (congr_arg (B.σ 0) hgt.symm)⟩
  exact ⟨g, β, hgs', hgt', rfl, h0, h1, hgInv⟩

lemma isRightFib_reflects_inv {E B : SSet.{u}} {p : E ⟶ B} (hp : IsRightFib p)
    [Quasicategory B] (e : E _⦋1⦌) (hinv : HasTwoSidedInv (p.app (op ⦋1⦌) e)) :
    HasTwoSidedInv e := by
  have _ : Quasicategory E := qcat_of_isRightFib p hp
  rcases isRightFib_left_inv_step hp e hinv with ⟨g, β, hgs, hgt, hβ2, hβ0, hβ1, hgInv⟩
  rcases isRightFib_left_inv_step hp g hgInv with ⟨h, α, hhs, hht, hα2, hα0, hα1, _⟩
  rw [hasTwoSidedInv_iff_isIso e rfl rfl]
  have hge : qHom g hgs hgt ≫ qHom e rfl rfl = 𝟙 (qObj (E.δ 0 e)) := by
    rw [← qHom_id (E.δ 0 e)]
    exact qHom_comp_of_simplex hgs hgt rfl rfl _ _ β hβ2 hβ0 hβ1
  have hhg : qHom h (hhs.trans hgt) (hht.trans hgs) ≫ qHom g hgs hgt = 𝟙 (qObj (E.δ 1 e)) := by
    rw [← qHom_id (E.δ 1 e)]
    exact qHom_comp_of_simplex (hhs.trans hgt) (hht.trans hgs) hgs hgt _ _ α hα2 hα0
      (hα1.trans (congr_arg (E.σ 0) hgt))
  have hhe : qHom h (hhs.trans hgt) (hht.trans hgs) = qHom e rfl rfl := by
    calc qHom h (hhs.trans hgt) (hht.trans hgs)
        = qHom h (hhs.trans hgt) (hht.trans hgs) ≫ (qHom g hgs hgt ≫ qHom e rfl rfl) := by
          rw [hge, Category.comp_id]
      _ = (qHom h (hhs.trans hgt) (hht.trans hgs) ≫ qHom g hgs hgt) ≫ qHom e rfl rfl :=
          (Category.assoc _ _ _).symm
      _ = qHom e rfl rfl := by rw [hhg, Category.id_comp]
  rw [hhe] at hhg
  exact ⟨⟨qHom g hgs hgt, hhg, hge⟩⟩

lemma isRightFib_lift_edge0 {E B : SSet.{u}} {p : E ⟶ B} (hp : IsRightFib p)
    [Quasicategory B] (e₀ : E _⦋0⦌) (u : B _⦋1⦌)
    (hu0 : B.δ 1 u = p.app (op ⦋0⦌) e₀) (hinv : HasTwoSidedInv u) :
    ∃ eu : E _⦋1⦌, p.app (op ⦋1⦌) eu = u ∧ E.δ 1 eu = e₀ := by
  have _ : Quasicategory E := qcat_of_isRightFib p hp
  rcases hinv with ⟨v, α, β, hvs, hvt, hα2, hα0, hα1, hβ2, hβ0, hβ1⟩
  rcases isRightFib_lift_edge1 hp e₀ v (hvt.trans hu0) with ⟨ev, hevp, hev0⟩
  have hevInv : HasTwoSidedInv ev := isRightFib_reflects_inv hp ev (by
    rw [hevp]
    exact ⟨u, β, α, hvt.symm, hvs.symm, hβ2, hβ0, hβ1.trans (congr_arg (B.σ 0) hvs.symm),
      hα2, hα0, hα1.trans (congr_arg (B.σ 0) hvt.symm)⟩)
  rcases hevInv with ⟨w, _, γ, hws, hwt, _, _, _, hγ2, hγ0, hγ1⟩
  let e₁ : E _⦋0⦌ := E.δ 1 ev
  let b₀ : B _⦋0⦌ := p.app (op ⦋0⦌) e₀
  let b₁ : B _⦋0⦌ := p.app (op ⦋0⦌) e₁
  have hb₁ : B.δ 0 u = b₁ :=
    hvs.symm.trans ((congr_arg (B.δ 1) hevp.symm).trans
      (nat_δ p 1 ev))
  let pw : B _⦋1⦌ := p.app (op ⦋1⦌) w
  have hpws : B.δ 1 pw = b₀ :=
    (nat_δ p 1 w).trans
      (congr_arg (fun z : E _⦋0⦌ => p.app (op ⦋0⦌) z) (hws.trans hev0))
  have hpwt : B.δ 0 pw = b₁ :=
    (nat_δ p 0 w).trans
      (congr_arg (fun z : E _⦋0⦌ => p.app (op ⦋0⦌) z) hwt)
  have hvu : qHom v (hvs.trans hb₁) (hvt.trans hu0) ≫ qHom u hu0 hb₁ = 𝟙 (qObj b₁) := by
    rw [← qHom_id b₁]
    exact qHom_comp_of_simplex (hvs.trans hb₁) (hvt.trans hu0) hu0 hb₁ _ _ β hβ2 hβ0
      (hβ1.trans (congr_arg (B.σ 0) hb₁))
  have hpwv : qHom pw hpws hpwt ≫ qHom v (hvs.trans hb₁) (hvt.trans hu0) = 𝟙 (qObj b₀) := by
    rw [← qHom_id b₀]
    let pγ : B _⦋2⦌ := p.app (op ⦋2⦌) γ
    refine qHom_comp_of_simplex hpws hpwt (hvs.trans hb₁) (hvt.trans hu0) _ _ pγ ?_ ?_ ?_
    · exact (nat_δ p (n := 1) 2 γ).trans (congr_arg (p.app (op ⦋1⦌)) hγ2)
    · exact (nat_δ p (n := 1) 0 γ).trans ((congr_arg (p.app (op ⦋1⦌)) hγ0).trans hevp)
    · have hσ : p.app (op ⦋1⦌) (E.σ 0 e₀) = B.σ 0 (p.app (op ⦋0⦌) e₀) :=
        ConcreteCategory.congr_hom (p.naturality (SimplexCategory.σ (n := 0) 0).op) e₀
      exact (nat_δ p (n := 1) 1 γ).trans
        ((congr_arg (fun z : E _⦋1⦌ => p.app (op ⦋1⦌) z)
          (hγ1.trans (congr_arg (fun z : E _⦋0⦌ => E.σ 0 z) hev0))).trans hσ)
  have hpwu : qHom pw hpws hpwt ≫
      qHom (B.σ 0 b₁) (B.δ_comp_σ_succ_apply (0 : Fin 1) b₁)
        (B.δ_comp_σ_self_apply (0 : Fin 1) b₁) = qHom u hu0 hb₁ := by
    rw [qHom_id, Category.comp_id]
    calc qHom pw hpws hpwt
        = qHom pw hpws hpwt ≫ (qHom v (hvs.trans hb₁) (hvt.trans hu0) ≫ qHom u hu0 hb₁) := by
          rw [hvu, Category.comp_id]
      _ = (qHom pw hpws hpwt ≫ qHom v (hvs.trans hb₁) (hvt.trans hu0)) ≫ qHom u hu0 hb₁ :=
          (Category.assoc _ _ _).symm
      _ = qHom u hu0 hb₁ := by rw [hpwv, Category.id_comp]
  rcases exists_simplex_of_qHom_comp hpws hpwt _ _ hu0 hb₁ hpwu with ⟨η, hη2, hη0, hη1⟩
  let F : (j : Fin 3) → j ≠ 1 → E _⦋1⦌ := fun j _ => if j = 0 then E.σ 0 e₁ else w
  rcases isRightFib_lift_faces hp (n := 0) 1 (Fin.lt_def.mpr (by simp)) F
    (by
      intro j k hj hk hjk
      fin_cases j <;> fin_cases k
      all_goals try contradiction
      simpa [F] using hwt.trans (E.δ_comp_σ_succ_apply (0 : Fin 1) e₁).symm)
    η
    (by
      intro j hj
      fin_cases j
      · exact hη0.trans
          (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.σ (n := 0) 0).op) e₁).symm
      · exact (hj rfl).elim
      · exact hη2)
    with ⟨ηe, hηep, hηef⟩
  refine ⟨E.δ 1 ηe, ?_, ?_⟩
  · exact (ConcreteCategory.congr_hom (p.naturality (SimplexCategory.δ (n := 1) 1).op) ηe).trans
      ((congr_arg (B.δ 1) hηep).trans hη1)
  · exact (E.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) ηe).symm.trans
      ((congr_arg (E.δ 1) (hηef 2 (by simp))).trans (hws.trans hev0))

def initEdgeHom (n : ℕ) : (⦋1⦌ : SimplexCategory) ⟶ ⦋n + 2⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun (j : Fin 2) => if j = 0 then 0 else 1
      monotone' := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all }

lemma special_outer_horn_zero {X : SSet.{u}} [Quasicategory X] (d : ℕ)
    (F : (j : Fin (d + 3)) → j ≠ 0 → X _⦋d + 1⦌)
    (hcompat : ∀ (j k : Fin (d + 3)) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j < k),
      X.δ (j.castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last k)))) (F k hk) =
        X.δ (k.pred (Fin.ne_zero_of_lt hjk)) (F j hj))
    (u : X _⦋1⦌)
    (hu_eq : SSet.yonedaEquiv
        (SSet.stdSimplex.map (SimplexCategory.Hom.mk
            { toFun := fun (j : Fin 2) => if j = 0 then (0 : Fin (d + 2)) else 1
              monotone' := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all }) ≫
          SSet.yonedaEquiv.symm (F (Fin.last (d + 2)) (Fin.last_pos.ne'))) = u)
    (hu_inv : HasTwoSidedInv u) :
    ∃ ω : X _⦋d + 2⦌, ∀ (j : Fin (d + 3)) (hj : j ≠ 0), X.δ j ω = F j hj := by
  let hf := hornIsCompatible_of_faces 0 F hcompat
  let h : (Λ[d + 2, 0] : SSet.{u}) ⟶ X := hf.desc
  have h1ne : (1 : Fin (d + 3)) ≠ 0 := by simp
  let swap2d : (⦋1 + 1 + d⦌ : SimplexCategory) ⟶ ⦋d + 2⦌ :=
    SimplexCategory.Hom.mk
      { toFun := fun (t : Fin (1 + 1 + d + 1)) =>
          ⟨t.1, by have : t.1 < 1 + 1 + d + 1 := t.2; change _ < d + 2 + 1; omega⟩
        monotone' := fun _ _ hab => hab }
  let rightToFace1 : (⦋d⦌ : SimplexCategory) ⟶ ⦋d + 1⦌ :=
    SimplexCategory.Hom.mk
      { toFun := fun (s : Fin (d + 1)) =>
          ⟨1 + s.1, by have : s.1 < d + 1 := s.2; change _ < d + 1 + 1; omega⟩
        monotone' := fun _ _ hab =>
          Fin.le_def.mpr (by have : _ ≤ _ := hab; dsimp; omega) }
  have hrf1 : rightToFace1 ≫ SimplexCategory.δ (1 : Fin (d + 3)) = rightIncl 1 d ≫ swap2d := by
    ext (s : Fin (d + 1)) : 3; apply Fin.ext
    have hs2 : 1 + s.1 < d + 2 := by have : s.1 < d + 1 := s.2; omega
    change ((SimplexCategory.δ (1 : Fin (d + 3))).toOrderHom ⟨1 + s.1, hs2⟩).1 = 1 + 1 + s.1
    have h1val : ((1 : Fin (d + 3)) : ℕ) = 1 := by
      change 1 % (d + 3) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [delta_val_ge (1 : Fin (d + 3)) ⟨1 + s.1, hs2⟩ (by rw [h1val]; change 1 ≤ 1 + s.1; omega)]
    change (1 + s.1) + 1 = 1 + 1 + s.1; omega
  let τ : ((⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ X :=
    (Subcomplex.topIso (Δ[d] : SSet.{u})).hom ≫
      SSet.stdSimplex.map rightToFace1 ≫ horn.ι 0 1 h1ne ≫ h
  let toHorn : (joinSub 1 (boundary.{u} d) : SSet.{u}) ⟶ (Λ[d + 2, 0] : SSet.{u}) :=
    { app := fun ⟨l⟩ => TypeCat.ofHom fun x =>
        ⟨(SSet.stdSimplex.map swap2d).app (op l) x.1, by
          induction l using SimplexCategory.rec with | _ l =>
          let α := SSet.stdSimplex.objEquiv x.1
          have hx := x.2
          have hmiss : ∃ s : Fin (d + 1),
              (⟨2 + s.1, by have : s.1 < d + 1 := s.2; omega⟩ :
                Fin (d + 3)) ∉ Set.range (α ≫ swap2d).toOrderHom := by
            by_cases hex : ∃ a : Fin (l + 1), 1 < (α.toOrderHom a).1
            · rcases rightPart_decomp (k := 1) (r := d) α hex with ⟨d', ι, β, heq, hcov⟩
              have hβ : SSet.stdSimplex.objEquiv.symm β ∈ (boundary.{u} d).obj (op ⦋d'⦌) :=
                hx d' ι β heq
              simp only [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion] at hβ
              rcases hβ with ⟨s, hs⟩
              rw [SSet.stdSimplex.mem_face_iff] at hs
              refine ⟨s, ?_⟩
              rintro ⟨a, ha⟩
              have hav : (α.toOrderHom a).1 = 2 + s.1 := congr_arg Fin.val ha
              rcases hcov a (by omega) with ⟨b, rfl⟩
              have hv := congr_arg Fin.val (scHom_apply heq b)
              change (α.toOrderHom (ι.toOrderHom b)).1 = 2 + (β.toOrderHom b).1 at hv
              have hbs : β.toOrderHom b = s := Fin.ext (by omega)
              have hsb : β.toOrderHom b ∈ ({s}ᶜ : Finset (Fin (d + 1))) := hs b
              exact (Finset.mem_compl.mp hsb) (Finset.mem_singleton.mpr hbs)
            · refine ⟨0, ?_⟩
              rintro ⟨a, ha⟩
              exact hex ⟨a, by have : (α.toOrderHom a).1 = 2 + 0 := congr_arg Fin.val ha; omega⟩
          rcases hmiss with ⟨s, hs⟩
          let ts : Fin (d + 3) := ⟨2 + s.1, by have : s.1 < d + 1 := s.2; omega⟩
          have hts : ts ≠ (0 : Fin (d + 3)) := fun heq => by
            have := congr_arg Fin.val heq; change 2 + s.1 = 0 at this; omega
          refine (SSet.face_le_horn ts 0 hts) _ ?_
          rw [SSet.stdSimplex.mem_face_iff]
          intro a
          simp only [Finset.mem_compl, Finset.mem_singleton]
          intro ha; exact hs ⟨a, ha⟩⟩
      naturality := fun _ _ _ => rfl }
  let τB : (boundary.{u} d : SSet.{u}) ⟶ X :=
    Subcomplex.homOfLE (le_top : boundary.{u} d ≤ ⊤) ≫ τ
  let u' : (sliceSSet X (boundary.{u} d) τB) _⦋1⦌ :=
    ⟨toHorn ≫ h, by
      have hcomm : joinRightIncl 1 (boundary.{u} d) ≫ toHorn =
          Subcomplex.homOfLE (le_top : boundary.{u} d ≤ ⊤) ≫
            (Subcomplex.topIso (Δ[d] : SSet.{u})).hom ≫
            SSet.stdSimplex.map rightToFace1 ≫ horn.ι 0 1 h1ne := by
        rw [← cancel_mono Λ[d + 2, 0].ι]
        simp only [Category.assoc, horn.ι_ι]
        ext l y; apply SSet.stdSimplex.objEquiv.injective
        change SSet.stdSimplex.objEquiv y.1 ≫ rightIncl 1 d ≫ swap2d =
          SSet.stdSimplex.objEquiv y.1 ≫ rightToFace1 ≫ SimplexCategory.δ 1
        rw [hrf1]
      dsimp only [τB, τ]
      rw [← Category.assoc, hcomm]
      simp only [Category.assoc]⟩
  let qBase := sliceRes X (bot_le : ⊥ ≤ boundary.{u} d) τB ≫ (sliceBotIso X d _).hom
  have hqBase : IsRightFib qBase := sliceBoundaryToBase_isRightFib X d τB
  have hqu' : qBase.app (op ⦋1⦌) u' = u := by
    rw [← hu_eq]
    have hlast : (Fin.last (d + 2)) ≠ 0 := Fin.last_pos.ne'
    let e01 : (⦋1⦌ : SimplexCategory) ⟶ ⦋d + 1⦌ :=
      SimplexCategory.Hom.mk
        { toFun := fun (j : Fin 2) => if j = 0 then (0 : Fin (d + 2)) else 1
          monotone' := fun a b hab => by fin_cases a <;> fin_cases b <;> simp_all }
    have hfac : stdToJoinSubBot 1 d ≫ joinSubMono 1 (bot_le : ⊥ ≤ boundary.{u} d) ≫
        toHorn = SSet.stdSimplex.map e01 ≫ horn.ι 0 (Fin.last (d + 2)) hlast := by
      rw [← cancel_mono Λ[d + 2, 0].ι, Category.assoc, Category.assoc, Category.assoc,
        horn.ι_ι]
      apply SSet.yonedaEquiv.injective
      apply SSet.stdSimplex.objEquiv.injective
      ext (j : Fin 2) : 3; apply Fin.ext
      fin_cases j
      · rfl
      · have h1val : ((1 : Fin (d + 2)) : ℕ) = 1 := by
          change 1 % (d + 2) = 1
          exact Nat.mod_eq_of_lt (by omega)
        change 1 = ((SimplexCategory.δ (Fin.last (d + 2))).toOrderHom 1).1
        rw [delta_val_lt (Fin.last (d + 2)) 1 (by rw [h1val]; change 1 < d + 2; omega), h1val]
    change SSet.yonedaEquiv
        (stdToJoinSubBot 1 d ≫ (joinSubMono 1 bot_le ≫ toHorn ≫ h)) =
      SSet.yonedaEquiv (SSet.stdSimplex.map e01 ≫
        SSet.yonedaEquiv.symm (F (Fin.last (d + 2)) hlast))
    rw [← Category.assoc (joinSubMono 1 bot_le), ← Category.assoc (stdToJoinSubBot 1 d),
      hfac, Category.assoc, hf.ι_desc]
  have hu'_inv : HasTwoSidedInv u' := isRightFib_reflects_inv hqBase u' (hqu'.symm ▸ hu_inv)
  let swap0d : (⦋0 + 1 + d⦌ : SimplexCategory) ⟶ ⦋d + 1⦌ := scCast (by omega)
  let unswap2d : (⦋d + 2⦌ : SimplexCategory) ⟶ ⦋1 + 1 + d⦌ := scCast (by omega)
  let j0ToStd : (joinSub 0 (⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ (Δ[d + 1] : SSet.{u}) :=
    (joinSub 0 ⊤).ι ≫ SSet.stdSimplex.map swap0d
  let stdToJ1 : (Δ[d + 2] : SSet.{u}) ⟶
      (joinSub 1 (⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) :=
    SSet.stdSimplex.map unswap2d ≫ (Subcomplex.topIso (Δ[1 + 1 + d] : SSet.{u})).inv ≫
      Subcomplex.homOfLE (le_of_eq (joinSub_top.{u} 1 d).symm)
  let e₀ : (sliceSSet X ⊤ τ) _⦋0⦌ :=
    ⟨j0ToStd ≫ horn.ι 0 1 h1ne ≫ h, by
      have hcomm0 : joinRightIncl 0 ⊤ ≫ j0ToStd =
          (Subcomplex.topIso (Δ[d] : SSet.{u})).hom ≫ SSet.stdSimplex.map rightToFace1 := by
        ext l y; apply SSet.stdSimplex.objEquiv.injective; ext t : 3; rfl
      dsimp only [τ]
      rw [← Category.assoc, hcomm0, Category.assoc]⟩
  have hjm1 : ∀ (u : Fin (0 + 1 + d + 1)),
      ((joinMapHom (SimplexCategory.δ (n := 0) 1) d).toOrderHom u).1 =
        ((SimplexCategory.δ (1 : Fin (d + 3))).toOrderHom (swap0d.toOrderHom u)).1 := by
    intro u
    have h1val : ((1 : Fin (d + 3)) : ℕ) = 1 := by
      change 1 % (d + 3) = 1
      exact Nat.mod_eq_of_lt (by omega)
    by_cases h0 : u.1 ≤ 0
    · rw [joinMapHom_val_le _ _ _ h0,
        delta_val_lt (1 : Fin (d + 3)) (swap0d.toOrderHom u) (by rw [h1val]; change u.1 < 1; omega)]
      have hz : (⟨u.1, Nat.lt_succ_of_le h0⟩ : Fin 1) = 0 := Fin.eq_zero _
      rw [hz, delta_val_lt (1 : Fin 2) 0 (by simp)]
      change 0 = u.1; omega
    · rw [joinMapHom_val_gt _ _ _ h0,
        delta_val_ge (1 : Fin (d + 3)) (swap0d.toOrderHom u) (by rw [h1val]; change 1 ≤ u.1; omega)]
      change 1 + 1 + (u.1 - 1) = u.1 + 1; omega
  have hdu' : (sliceSSet X (boundary.{u} d) τB).δ 1 u' =
      (sliceRes X (le_top : boundary.{u} d ≤ ⊤) τ).app (op ⦋0⦌) e₀ := by
    apply Subtype.ext
    have hcomm : joinSubMap (SimplexCategory.δ (n := 0) 1) (boundary.{u} d) ≫ toHorn =
        joinSubMono 0 (le_top : boundary.{u} d ≤ ⊤) ≫ j0ToStd ≫ horn.ι 0 1 h1ne := by
      rw [← cancel_mono Λ[d + 2, 0].ι]
      simp only [Category.assoc, horn.ι_ι]
      ext l y; apply SSet.stdSimplex.objEquiv.injective
      ext t : 3; apply Fin.ext
      exact hjm1 ((SSet.stdSimplex.objEquiv y.1).toOrderHom t)
    change joinSubMap (SimplexCategory.δ (n := 0) 1) (boundary.{u} d) ≫ toHorn ≫ h =
      joinSubMono 0 le_top ≫ j0ToStd ≫ horn.ι 0 1 h1ne ≫ h
    rw [← Category.assoc, hcomm, Category.assoc, Category.assoc]
  have : Quasicategory (sliceSSet X (boundary.{u} d) τB) := qcat_of_isRightFib qBase hqBase
  rcases isRightFib_lift_edge0 (sliceRes_boundary_top_isRightFib X d τ) e₀ u' hdu' hu'_inv
    with ⟨eu, heup, heu1⟩
  let σ : (Δ[d + 2] : SSet.{u}) ⟶ X := stdToJ1 ≫ eu.1
  refine ⟨SSet.yonedaEquiv σ, fun j hj => ?_⟩
  have hface : SSet.stdSimplex.δ j ≫ σ = SSet.yonedaEquiv.symm (F j hj) := by
    by_cases hj1 : j = 1
    · subst hj1
      have h1 := congr_arg Subtype.val heu1
      let stdToJ0 : (Δ[d + 1] : SSet.{u}) ⟶
          (joinSub 0 (⊤ : (Δ[d] : SSet.{u}).Subcomplex) : SSet.{u}) :=
        SSet.stdSimplex.map (scCast (by omega : d + 1 = 0 + 1 + d)) ≫
          (Subcomplex.topIso (Δ[0 + 1 + d] : SSet.{u})).inv ≫
          Subcomplex.homOfLE (le_of_eq (joinSub_top.{u} 0 d).symm)
      have hL : SSet.stdSimplex.δ (1 : Fin (d + 3)) ≫ stdToJ1 =
          stdToJ0 ≫ joinSubMap (SimplexCategory.δ (n := 0) 1) ⊤ := by
        ext l y; apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
        ext t : 3; apply Fin.ext
        let idx := (SSet.stdSimplex.objEquiv y).toOrderHom t
        exact (hjm1 ⟨idx.1, by have : idx.1 < d + 2 := idx.2; omega⟩).symm
      have hid0 : stdToJ0 ≫ j0ToStd = 𝟙 _ := by
        ext l y; apply SSet.stdSimplex.objEquiv.injective; ext t : 3; rfl
      dsimp only [σ]
      rw [← Category.assoc, hL, Category.assoc]
      change stdToJ0 ≫ ((sliceSSet X ⊤ τ).δ 1 eu).1 = _
      rw [h1]; dsimp only [e₀]
      rw [← Category.assoc, hid0, Category.id_comp, hf.ι_desc]
    · have hj2 : 2 ≤ j.1 := by
        have h0 : j.1 ≠ 0 := fun heq => hj (Fin.ext heq)
        have h1 : j.1 ≠ 1 := fun heq => hj1 (Fin.ext (by
          change j.1 = 1 % (d + 3); rw [Nat.mod_eq_of_lt (by omega)]; exact heq))
        omega
      let s : Fin (d + 1) := ⟨j.1 - 2, by have : j.1 < d + 3 := j.2; omega⟩
      have hmem : ∀ (l : SimplexCategoryᵒᵖ) (x : (Δ[d + 1] : SSet.{u}).obj l),
          (SSet.stdSimplex.map (SimplexCategory.δ j ≫ unswap2d)).app l x ∈
            (joinSub 1 (boundary.{u} d)).obj l := by
        intro l x d' ι β heq
        simp only [SSet.boundary_eq_iSup, Subfunctor.iSup_obj, Set.mem_iUnion]
        refine ⟨s, ?_⟩
        rw [SSet.stdSimplex.mem_face_iff]
        intro a
        simp only [Finset.mem_compl, Finset.mem_singleton]
        intro hsa
        have hv : ((SimplexCategory.δ j).toOrderHom
            ((SSet.stdSimplex.objEquiv x).toOrderHom (ι.toOrderHom a))).1 =
            2 + (β.toOrderHom a).1 :=
          congr_arg Fin.val (scHom_apply heq a)
        have hsav : (β.toOrderHom a).1 = j.1 - 2 := congr_arg Fin.val hsa
        have hne : ((SimplexCategory.δ j).toOrderHom
            ((SSet.stdSimplex.objEquiv x).toOrderHom (ι.toOrderHom a))).1 ≠ j.1 :=
          Fin.val_ne_of_ne (Fin.succAbove_ne j _)
        exact hne (by omega)
      let g : (Δ[d + 1] : SSet.{u}) ⟶ (joinSub 1 (boundary.{u} d) : SSet.{u}) :=
        { app := fun l => TypeCat.ofHom fun x =>
            ⟨(SSet.stdSimplex.map (SimplexCategory.δ j ≫ unswap2d)).app l x, hmem l x⟩
          naturality := fun _ _ _ => rfl }
      have hg1 : g ≫ joinSubMono 1 (le_top : boundary.{u} d ≤ ⊤) =
          SSet.stdSimplex.δ j ≫ stdToJ1 := by
        ext l x; apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective; ext t : 3; rfl
      have hg2 : g ≫ toHorn = horn.ι 0 j hj := by
        rw [← cancel_mono Λ[d + 2, 0].ι, Category.assoc, horn.ι_ι]
        ext l x; apply SSet.stdSimplex.objEquiv.injective; ext t : 3; rfl
      have hp1 : joinSubMono 1 (le_top : boundary.{u} d ≤ ⊤) ≫ eu.1 =
          toHorn ≫ h := congr_arg Subtype.val heup
      dsimp only [σ]
      rw [← Category.assoc, ← hg1, Category.assoc, hp1, ← Category.assoc, hg2, hf.ι_desc]
  have := congr_arg SSet.yonedaEquiv hface
  rwa [yonedaEquiv_delta_comp, Equiv.apply_symm_apply] at this

end QCatHoAndRightFib

section CoherentIsoExtension

def parityVal : ℕ → Bool := fun n => n % 2 == 1

def parityPosAux {l : ℕ} (w : Fin (l + 1) → Bool) (t : ℕ) : t < l + 1 → ℕ :=
  Nat.rec (fun _ => if w 0 = true then 1 else 0)
    (fun t rec ht => rec (Nat.lt_of_succ_lt ht) +
      if w ⟨t + 1, ht⟩ = w ⟨t, Nat.lt_of_succ_lt ht⟩ then 0 else 1) t

lemma parityPosAux_zero {l : ℕ} (w : Fin (l + 1) → Bool) (ht : 0 < l + 1) :
    parityPosAux w 0 ht = if w 0 = true then 1 else 0 := rfl

lemma parityPosAux_succ {l : ℕ} (w : Fin (l + 1) → Bool) (t : ℕ) (ht : t + 1 < l + 1) :
    parityPosAux w (t + 1) ht = parityPosAux w t (Nat.lt_of_succ_lt ht) +
      if w ⟨t + 1, ht⟩ = w ⟨t, Nat.lt_of_succ_lt ht⟩ then 0 else 1 := rfl

lemma parityPosAux_mono {l : ℕ} (w : Fin (l + 1) → Bool) {a b : ℕ}
    (ha : a < l + 1) (hb : b < l + 1) (hab : a ≤ b) :
    parityPosAux w a ha ≤ parityPosAux w b hb := by
  induction b with
  | zero => cases Nat.eq_zero_of_le_zero hab; exact le_rfl
  | succ b ih =>
    rcases Nat.of_le_succ hab with h | rfl
    · exact le_trans (ih (Nat.lt_of_succ_lt hb) h) (Nat.le_add_right _ _)
    · exact le_rfl

lemma parityPosAux_mod {l : ℕ} (w : Fin (l + 1) → Bool) (t : ℕ) :
    ∀ (ht : t < l + 1), parityVal (parityPosAux w t ht) = w ⟨t, ht⟩ := by
  induction t with
  | zero =>
    intro _; dsimp [parityPosAux, parityVal]; cases w 0 <;> rfl
  | succ t ih0 =>
    intro ht
    have ih := ih0 (Nat.lt_of_succ_lt ht)
    rw [parityPosAux_succ]
    by_cases heq : w ⟨t + 1, ht⟩ = w ⟨t, Nat.lt_of_succ_lt ht⟩
    · rw [if_pos heq, Nat.add_zero, ih, heq]
    · rw [if_neg heq]
      dsimp only [parityVal] at ih ⊢
      cases h1 : w ⟨t, Nat.lt_of_succ_lt ht⟩ <;> cases h2 : w ⟨t + 1, ht⟩
      · exact (heq (h2.trans h1.symm)).elim
      · have hm : parityPosAux w t (Nat.lt_of_succ_lt ht) % 2 = 0 := by
          have : (parityPosAux w t (Nat.lt_of_succ_lt ht) % 2 == 1) = false := h1 ▸ ih
          have : parityPosAux w t (Nat.lt_of_succ_lt ht) % 2 ≠ 1 := by simpa using this
          omega
        exact beq_iff_eq.mpr (by omega)
      · have hm : parityPosAux w t (Nat.lt_of_succ_lt ht) % 2 = 1 := by
          have : (parityPosAux w t (Nat.lt_of_succ_lt ht) % 2 == 1) = true := h1 ▸ ih
          simpa using this
        exact beq_false_of_ne (by omega)
      · exact (heq (h2.trans h1.symm)).elim

lemma parityPosAux_bound {l : ℕ} (w : Fin (l + 1) → Bool) (t : ℕ) :
    ∀ (ht : t < l + 1), parityPosAux w t ht ≤ (if w 0 = true then 1 else 0) + t := by
  induction t with
  | zero => intro _; simp [parityPosAux]
  | succ t ih0 =>
    intro ht
    have ih := ih0 (Nat.lt_of_succ_lt ht)
    rw [parityPosAux_succ]
    by_cases h1 : w ⟨t + 1, ht⟩ = w ⟨t, Nat.lt_of_succ_lt ht⟩ <;>
      by_cases h0 : w 0 = true <;> simp only [h1, h0, ↓reduceIte, Bool.false_eq_true] at ih ⊢ <;>
      omega

lemma parityPosAux_le_of_parity {l m : ℕ} (φ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌) (t : ℕ) :
    ∀ (ht : t < l + 1),
      parityPosAux (fun i => parityVal (φ.toOrderHom i).1) t ht ≤ (φ.toOrderHom ⟨t, ht⟩).1 := by
  induction t with
  | zero =>
    intro _; dsimp [parityPosAux, parityVal]
    by_cases h : (φ.toOrderHom 0).1 % 2 = 1
    · simp [h]; omega
    · simp [h]
  | succ t ih0 =>
    intro ht
    have ih := ih0 (Nat.lt_of_succ_lt ht)
    have hmon : (φ.toOrderHom ⟨t, Nat.lt_of_succ_lt ht⟩).1 ≤ (φ.toOrderHom ⟨t + 1, ht⟩).1 :=
      φ.toOrderHom.monotone (Fin.le_def.mpr (Nat.le_succ t))
    rw [parityPosAux_succ]
    by_cases heq : parityVal (φ.toOrderHom ⟨t + 1, ht⟩).1 =
        parityVal (φ.toOrderHom ⟨t, Nat.lt_of_succ_lt ht⟩).1
    · rw [if_pos heq]; omega
    · rw [if_neg heq]
      have hne : (φ.toOrderHom ⟨t + 1, ht⟩).1 ≠ (φ.toOrderHom ⟨t, Nat.lt_of_succ_lt ht⟩).1 :=
        fun h => heq (congr_arg parityVal h)
      omega

def parityHom {l : ℕ} (w : Fin (l + 1) → Bool) (m : ℕ)
    (hbound : parityPosAux w l (Nat.lt_succ_self l) ≤ m) :
    (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun (i : Fin (l + 1)) =>
        ⟨parityPosAux w i.1 i.2,
          Nat.lt_succ_of_le (le_trans (parityPosAux_mono w i.2 (Nat.lt_succ_self l)
            (Nat.le_of_lt_succ i.2)) hbound)⟩
      monotone' := fun a b hab => Fin.le_def.mpr (parityPosAux_mono w a.2 b.2 hab) }

lemma parityHom_of_hom_bound {l m : ℕ} (φ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌) :
    parityPosAux (fun i => parityVal (φ.toOrderHom i).1) l (Nat.lt_succ_self l) ≤ m :=
  le_trans (parityPosAux_le_of_parity φ l (Nat.lt_succ_self l))
    (Nat.le_of_lt_succ (φ.toOrderHom ⟨l, Nat.lt_succ_self l⟩).2)

lemma eq_parityHom_of_eq_last {l m : ℕ} (φ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌)
    (hlast : parityPosAux (fun i => parityVal (φ.toOrderHom i).1) l (Nat.lt_succ_self l) = m) :
    φ = parityHom (fun i => parityVal (φ.toOrderHom i).1) m (le_of_eq hlast) := by
  let w : Fin (l + 1) → Bool := fun i => parityVal (φ.toOrderHom i).1
  have hstep : ∀ (t : ℕ) (ht : t + 1 < l + 1),
      (φ.toOrderHom ⟨t + 1, ht⟩).1 = parityPosAux w (t + 1) ht →
        (φ.toOrderHom ⟨t, Nat.lt_of_succ_lt ht⟩).1 = parityPosAux w t (Nat.lt_of_succ_lt ht) := by
    intro t ht h1
    have hle := parityPosAux_le_of_parity φ t (Nat.lt_of_succ_lt ht)
    have hmon : (φ.toOrderHom ⟨t, Nat.lt_of_succ_lt ht⟩).1 ≤ (φ.toOrderHom ⟨t + 1, ht⟩).1 :=
      φ.toOrderHom.monotone (Fin.le_def.mpr (Nat.le_succ t))
    have h1' : (φ.toOrderHom ⟨t + 1, ht⟩).1 =
        parityPosAux w t (Nat.lt_of_succ_lt ht) +
          if w ⟨t + 1, ht⟩ = w ⟨t, Nat.lt_of_succ_lt ht⟩ then 0 else 1 := by
      rw [← parityPosAux_succ]; exact h1
    have hle' : parityPosAux w t (Nat.lt_of_succ_lt ht) ≤
        (φ.toOrderHom ⟨t, Nat.lt_of_succ_lt ht⟩).1 := hle
    by_cases heq : w ⟨t + 1, ht⟩ = w ⟨t, Nat.lt_of_succ_lt ht⟩
    · have : (if w ⟨t + 1, ht⟩ = w ⟨t, Nat.lt_of_succ_lt ht⟩ then 0 else 1) = 0 := if_pos heq
      omega
    · have : (if w ⟨t + 1, ht⟩ = w ⟨t, Nat.lt_of_succ_lt ht⟩ then 0 else 1) = 1 := if_neg heq
      by_cases hlt : (φ.toOrderHom ⟨t, Nat.lt_of_succ_lt ht⟩).1 =
          (φ.toOrderHom ⟨t + 1, ht⟩).1
      · exfalso; exact heq (congr_arg parityVal hlt.symm)
      · omega
  have hall : ∀ (k : ℕ) (hk : l - k < l + 1),
      (φ.toOrderHom ⟨l - k, hk⟩).1 = parityPosAux w (l - k) hk := by
    intro k
    induction k with
    | zero =>
      intro hk
      have h1 := parityPosAux_le_of_parity φ l hk
      have h2 : (φ.toOrderHom ⟨l, hk⟩).1 ≤ m := Nat.le_of_lt_succ (φ.toOrderHom ⟨l, hk⟩).2
      have hlast' : parityPosAux w l hk = m := hlast
      change (φ.toOrderHom ⟨l, hk⟩).1 = parityPosAux w l hk
      omega
    | succ k ih =>
      intro hk
      by_cases hkl : k < l
      · have hsucc : l - (k + 1) + 1 = l - k := by omega
        have hk' : l - (k + 1) + 1 < l + 1 := by omega
        refine hstep (l - (k + 1)) hk' ?_
        have := ih (by omega)
        have hfeq : (⟨l - (k + 1) + 1, hk'⟩ : Fin (l + 1)) = ⟨l - k, by omega⟩ :=
          Fin.ext hsucc
        have hpeq : parityPosAux w (l - (k + 1) + 1) hk' = parityPosAux w (l - k) (by omega) := by
          congr 1
        rw [hfeq, hpeq]; exact this
      · have h0 : l - (k + 1) = l - k := by omega
        have := ih (by omega)
        have hfeq : (⟨l - (k + 1), hk⟩ : Fin (l + 1)) = ⟨l - k, by omega⟩ := Fin.ext h0
        have hpeq : parityPosAux w (l - (k + 1)) hk = parityPosAux w (l - k) (by omega) := by
          congr 1
        rw [hfeq, hpeq]; exact this
  ext (i : Fin (l + 1)) : 3; apply Fin.ext
  have hi : l - (l - i.1) = i.1 := by omega
  have h := hall (l - i.1) (by omega)
  have hfeq : (⟨l - (l - i.1), by omega⟩ : Fin (l + 1)) = i := Fin.ext hi
  have hpeq : parityPosAux w (l - (l - i.1)) (by omega) = parityPosAux w i.1 i.2 := by congr 1
  rw [hfeq, hpeq] at h
  exact h

def firstEdgeHom (m : ℕ) (hm : 1 ≤ m) : (⦋1⦌ : SimplexCategory) ⟶ ⦋m⦌ :=
  SimplexCategory.Hom.mk
    { toFun := fun (j : Fin 2) =>
        if j = 0 then (0 : Fin (m + 1)) else ⟨1, by change 1 < m + 1; omega⟩
      monotone' := fun a b hab => by
        fin_cases a <;> fin_cases b
        · exact le_rfl
        · exact Fin.zero_le _
        · exact absurd hab (by simp)
        · exact le_rfl }

def cohEdge : coherentIso.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ WalkingIso.iso.{u}.hom

def AltGood {C : SSet.{u}} (u : C _⦋1⦌) (m : ℕ) (s : C _⦋m⦌) : Prop :=
  (∀ (hm : 1 ≤ m), C.map (firstEdgeHom m hm).op s = u) ∧
  (∀ (l : ℕ) (φ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌),
    C.map φ.op s =
      C.map (parityHom (fun i => parityVal (φ.toOrderHom i).1) m
        (parityHom_of_hom_bound φ)).op s)

noncomputable def altTowerStep {C : SSet.{u}} [Quasicategory C] (u : C _⦋1⦌)
    (hu : HasTwoSidedInv u) (m : ℕ) (prev : { s : C _⦋m + 1⦌ // AltGood u (m + 1) s }) :
    { s : C _⦋m + 2⦌ // C.δ (Fin.last (m + 2)) s = prev.1 ∧ AltGood u (m + 2) s } := by
    let sm : C _⦋m + 1⦌ := prev.1
    have hsm_u := prev.2.1 (by omega)
    have hsm_par := prev.2.2
    let vj : Fin (m + 3) → Fin (m + 2) → Bool := fun j a =>
      parityVal ((SimplexCategory.δ j).toOrderHom a).1
    have hvj_bound : ∀ (j : Fin (m + 3)), j ≠ 0 →
        parityPosAux (vj j) (m + 1) (Nat.lt_succ_self (m + 1)) ≤ m + 1 := by
      intro j hj
      have h0 : vj j 0 = false := by
        have hv0 := delta_val_lt j 0 (Fin.pos_of_ne_zero hj)
        dsimp only [vj]; rw [hv0]; rfl
      have hb := parityPosAux_bound (vj j) (m + 1) (Nat.lt_succ_self (m + 1))
      rw [h0] at hb; simpa using hb
    let F : (j : Fin (m + 3)) → j ≠ 0 → C _⦋m + 1⦌ := fun j hj =>
      C.map (parityHom (vj j) (m + 1) (hvj_bound j hj)).op sm
    have hcompat : ∀ (j k : Fin (m + 3)) (hj : j ≠ 0) (hk : k ≠ 0) (hjk : j < k),
        C.δ (j.castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last k)))) (F k hk) =
          C.δ (k.pred (Fin.ne_zero_of_lt hjk)) (F j hj) := by
      intro j k hj hk hjk
      let p₁ := j.castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last k)))
      let p₂ := k.pred (Fin.ne_zero_of_lt hjk)
      change C.map (SimplexCategory.δ p₁).op (C.map (parityHom (vj k) (m + 1) _).op sm) =
        C.map (SimplexCategory.δ p₂).op (C.map (parityHom (vj j) (m + 1) _).op sm)
      rw [← Functor.map_comp_apply, ← Functor.map_comp_apply, ← op_comp, ← op_comp,
        hsm_par _ (SimplexCategory.δ p₁ ≫ _), hsm_par _ (SimplexCategory.δ p₂ ≫ _)]
      have hδδ : SimplexCategory.δ p₁ ≫ SimplexCategory.δ k =
          SimplexCategory.δ p₂ ≫ SimplexCategory.δ j := by
        have h0 := SimplexCategory.δ_comp_δ (i := p₁) (j := p₂) (Fin.le_def.mpr (by
          have : j.1 < k.1 := hjk; change j.1 ≤ k.1 - 1; omega))
        simpa only [p₁, p₂, Fin.succ_pred, Fin.castSucc_castPred] using h0
      have hw : (fun i : Fin (m + 1) =>
          parityVal ((SimplexCategory.δ p₁ ≫
            parityHom (vj k) (m + 1) (hvj_bound k hk)).toOrderHom i).1) =
          (fun i : Fin (m + 1) =>
          parityVal ((SimplexCategory.δ p₂ ≫
            parityHom (vj j) (m + 1) (hvj_bound j hj)).toOrderHom i).1) := by
        funext i
        have h1 := parityPosAux_mod (vj k) ((SimplexCategory.δ p₁).toOrderHom i).1
          ((SimplexCategory.δ p₁).toOrderHom i).2
        have h2 := parityPosAux_mod (vj j) ((SimplexCategory.δ p₂).toOrderHom i).1
          ((SimplexCategory.δ p₂).toOrderHom i).2
        change parityVal (parityPosAux (vj k) _ _) = parityVal (parityPosAux (vj j) _ _)
        rw [h1, h2]
        exact congr_arg (fun g => parityVal (g.toOrderHom i).1) hδδ
      refine congr_arg (fun g : (⦋m⦌ : SimplexCategory) ⟶ ⦋m + 1⦌ => C.map g.op sm) ?_
      ext (i : Fin (m + 1)) : 3; apply Fin.ext
      exact congr_arg (fun w : Fin (m + 1) → Bool => parityPosAux w i.1 i.2) hw
    have hFlast : F (Fin.last (m + 2)) Fin.last_pos.ne' = sm := by
      have hid : parityHom (vj (Fin.last (m + 2))) (m + 1)
          (hvj_bound (Fin.last (m + 2)) Fin.last_pos.ne') = 𝟙 ⦋m + 1⦌ := by
        have hval : ∀ a : Fin (m + 2),
            parityPosAux (vj (Fin.last (m + 2))) a.1 a.2 = a.1 := by
          intro ⟨t, ht⟩
          induction t with
          | zero =>
            have h0 : vj (Fin.last (m + 2)) 0 = false := by
              have hv0 := delta_val_lt (Fin.last (m + 2)) 0 (by change 0 < m + 2; omega)
              dsimp only [vj]; rw [hv0]; rfl
            rw [parityPosAux_zero, if_neg (by simp [h0])]
          | succ t ih =>
            rw [parityPosAux_succ, ih (Nat.lt_of_succ_lt ht)]
            have hne : vj (Fin.last (m + 2)) ⟨t + 1, ht⟩ ≠
                vj (Fin.last (m + 2)) ⟨t, Nat.lt_of_succ_lt ht⟩ := by
              have h1 : ((SimplexCategory.δ (Fin.last (m + 2))).toOrderHom ⟨t + 1, ht⟩).1 = t + 1 :=
                delta_val_lt (Fin.last (m + 2)) ⟨t + 1, ht⟩ (by change t + 1 < m + 2; exact ht)
              have h2 : ((SimplexCategory.δ (Fin.last (m + 2))).toOrderHom
                  ⟨t, Nat.lt_of_succ_lt ht⟩).1 = t :=
                delta_val_lt (Fin.last (m + 2)) ⟨t, Nat.lt_of_succ_lt ht⟩
                  (by change t < m + 2; omega)
              dsimp [vj, parityVal]; rw [h1, h2]
              intro heq
              by_cases hp : t % 2 = 1
              · have hp' : (t + 1) % 2 = 0 := by omega
                simp [hp, hp'] at heq
              · have hp' : (t + 1) % 2 = 1 := by omega
                simp [hp, hp'] at heq
            rw [if_neg hne]
        ext (a : Fin (m + 2)) : 3; exact Fin.ext (hval a)
      dsimp only [F]; rw [hid, op_id, Functor.map_id_apply]
    let e01 : (⦋1⦌ : SimplexCategory) ⟶ ⦋m + 1⦌ := firstEdgeHom (m + 1) (by omega)
    have hu_face : ∀ (g01 : (⦋1⦌ : SimplexCategory) ⟶ ⦋m + 1⦌),
        (g01.toOrderHom 0).1 = 0 → (g01.toOrderHom 1).1 = 1 →
        SSet.yonedaEquiv (SSet.stdSimplex.map g01 ≫
          SSet.yonedaEquiv.symm (F (Fin.last (m + 2)) Fin.last_pos.ne')) = u := by
      intro g01 hg0 hg1
      rw [hFlast, ← hsm_u]
      have heq : g01 = e01 := by
        ext (j : Fin 2) : 3; apply Fin.ext
        fin_cases j
        · exact hg0
        · exact hg1
      rw [heq]
      refine (SSet.yonedaEquiv_comp (SSet.stdSimplex.map e01) (SSet.yonedaEquiv.symm sm)).trans ?_
      have hn := ConcreteCategory.congr_hom ((SSet.yonedaEquiv.symm sm).naturality e01.op)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋m + 1⦌))
      refine ((congr_arg ((SSet.yonedaEquiv.symm sm).app (op ⦋1⦌)) ?_).trans hn).trans
        (congr_arg (C.map e01.op) (Equiv.apply_symm_apply SSet.yonedaEquiv sm))
      apply SSet.stdSimplex.objEquiv.injective
      exact (Category.id_comp e01).trans (Category.comp_id e01).symm
    let hex : ∃ ω : C _⦋m + 2⦌,
        ∀ (j : Fin (m + 3)) (hj : j ≠ 0), C.δ j ω = F j hj :=
      special_outer_horn_zero m F hcompat u
        (hu_face _ rfl (Nat.mod_eq_of_lt (show 1 < m + 2 by omega))) hu
    let ω := hex.choose
    have hω := hex.choose_spec
    have hlast_eq : C.δ (Fin.last (m + 2)) ω = sm :=
      (hω (Fin.last (m + 2)) Fin.last_pos.ne').trans hFlast
    refine ⟨ω, hlast_eq, fun _ => ?_, fun l φ => ?_⟩
    · have hfac : firstEdgeHom (m + 2) (by omega) =
          e01 ≫ SimplexCategory.δ (Fin.last (m + 2)) := by
        ext (j : Fin 2) : 3; apply Fin.ext
        fin_cases j
        · exact (delta_val_lt (Fin.last (m + 2)) 0 (by change 0 < m + 2; omega)).symm
        · exact (delta_val_lt (Fin.last (m + 2)) ⟨1, by change 1 < m + 2; omega⟩
            (by change 1 < m + 2; omega)).symm
      rw [hfac, op_comp, Functor.map_comp_apply]
      change C.map e01.op (C.δ (Fin.last (m + 2)) ω) = u
      rw [hω (Fin.last (m + 2)) Fin.last_pos.ne', hFlast, hsm_u]
    · let w : Fin (l + 1) → Bool := fun i => parityVal (φ.toOrderHom i).1
      by_cases hlast : parityPosAux w l (Nat.lt_succ_self l) = m + 2
      · exact congr_arg (fun g => C.map g.op ω) (eq_parityHom_of_eq_last φ hlast)
      · have hle : parityPosAux w l (Nat.lt_succ_self l) ≤ m + 1 := by
          have : parityPosAux w l (Nat.lt_succ_self l) ≤ m + 2 := parityHom_of_hom_bound φ; omega
        have hmiss : ∃ j : Fin (m + 3), j ≠ 0 ∧ j ∉ Set.range φ.toOrderHom := by
          by_contra hall
          push Not at hall
          have hhit : ∀ k : ℕ, (hk : 1 ≤ k) → (hk2 : k < m + 3) →
              ∃ i : Fin (l + 1), (φ.toOrderHom i).1 = k := fun k hk hk2 =>
            let ⟨i, hi⟩ := hall ⟨k, hk2⟩ (fun h => by have : k = 0 := congr_arg Fin.val h; omega)
            ⟨i, congr_arg Fin.val hi⟩
          have hstep : ∀ k : ℕ, (hk : 1 ≤ k) → (hk2 : k < m + 3) →
              ∃ i : Fin (l + 1), (φ.toOrderHom i).1 = k ∧ k ≤ parityPosAux w i.1 i.2 := by
            intro k
            induction k with
            | zero => intro hk; omega
            | succ k ih =>
              intro hk hk2
              by_cases hk0 : k = 0
              · subst hk0
                rcases hhit 1 le_rfl hk2 with ⟨i, hi⟩
                refine ⟨i, hi, ?_⟩
                by_cases hw0 : w 0 = true
                · have h01 : 1 ≤ parityPosAux w 0 (Nat.zero_lt_succ l) := by
                    simp [parityPosAux, hw0]
                  exact le_trans h01 (parityPosAux_mono w _ i.2 (Nat.zero_le i.1))
                · have hwi : w i = true := by dsimp [w]; rw [hi]; rfl
                  have hi0 : 0 < i.1 := by
                    by_contra h0
                    have : i = 0 := Fin.ext (show i.1 = 0 by omega)
                    rw [this] at hwi; exact hw0 hwi
                  have hmod0 : parityPosAux w i.1 i.2 ≠ 0 := by
                    intro hz
                    have hm := parityPosAux_mod w i.1 i.2
                    rw [hz, hwi] at hm; cases hm
                  omega
              · rcases ih (by omega) (by omega) with ⟨i₁, hi₁, hpi₁⟩
                rcases hhit (k + 1) (by omega) hk2 with ⟨i₂, hi₂⟩
                have hlt : i₁.1 < i₂.1 := by
                  by_contra hge
                  have := φ.toOrderHom.monotone (show i₂ ≤ i₁ from Fin.le_def.mpr (by omega))
                  change (φ.toOrderHom i₂).1 ≤ (φ.toOrderHom i₁).1 at this
                  omega
                have hne_mod : parityVal (parityPosAux w i₂.1 i₂.2) ≠
                    parityVal (parityPosAux w i₁.1 i₁.2) := by
                  rw [parityPosAux_mod, parityPosAux_mod]
                  dsimp [w, parityVal]; rw [hi₁, hi₂]
                  intro heq
                  by_cases hp : k % 2 = 1
                  · have hp' : (k + 1) % 2 = 0 := by omega
                    simp [hp, hp'] at heq
                  · have hp' : (k + 1) % 2 = 1 := by omega
                    simp [hp, hp'] at heq
                have hmon := parityPosAux_mono w i₁.2 i₂.2 (le_of_lt hlt)
                have hne : parityPosAux w i₂.1 i₂.2 ≠ parityPosAux w i₁.1 i₁.2 :=
                  fun h => hne_mod (congr_arg parityVal h)
                exact ⟨i₂, hi₂, by omega⟩
          rcases hstep (m + 2) (by omega) (Nat.lt_succ_self (m + 2)) with ⟨i, _, hpi⟩
          have := parityPosAux_mono w i.2 (Nat.lt_succ_self l) (Nat.le_of_lt_succ i.2)
          omega
        rcases hmiss with ⟨j, hj0, hjmiss⟩
        let ψ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m + 1⦌ :=
          SimplexCategory.Hom.mk
            { toFun := fun (i : Fin (l + 1)) =>
                if hlt : (φ.toOrderHom i).1 < j.1 then
                  ⟨(φ.toOrderHom i).1, by
                    have : j.1 < m + 3 := j.2; change (φ.toOrderHom i).1 < m + 2; omega⟩
                else
                  ⟨(φ.toOrderHom i).1 - 1, by
                    have : (φ.toOrderHom i).1 < m + 3 := (φ.toOrderHom i).2
                    have hne : (φ.toOrderHom i).1 ≠ j.1 := fun h => hjmiss ⟨i, Fin.ext h⟩
                    change (φ.toOrderHom i).1 - 1 < m + 2; omega⟩
              monotone' := fun a b hab => Fin.le_def.mpr (by
                have hm : (φ.toOrderHom a).1 ≤ (φ.toOrderHom b).1 := φ.toOrderHom.monotone hab
                have ha : (φ.toOrderHom a).1 ≠ j.1 := fun h => hjmiss ⟨a, Fin.ext h⟩
                have hb : (φ.toOrderHom b).1 ≠ j.1 := fun h => hjmiss ⟨b, Fin.ext h⟩
                by_cases h1 : (φ.toOrderHom a).1 < j.1 <;>
                  by_cases h2 : (φ.toOrderHom b).1 < j.1 <;>
                  simp only [h1, h2, ↓reduceDIte] <;> omega) }
        have hφfac : φ = ψ ≫ SimplexCategory.δ j := by
          ext (i : Fin (l + 1)) : 3; apply Fin.ext
          have hi : (φ.toOrderHom i).1 ≠ j.1 := fun h => hjmiss ⟨i, Fin.ext h⟩
          change (φ.toOrderHom i).1 = ((SimplexCategory.δ j).toOrderHom (ψ.toOrderHom i)).1
          by_cases hlt : (φ.toOrderHom i).1 < j.1
          · have hψ : (ψ.toOrderHom i).1 = (φ.toOrderHom i).1 := by
              change (if h : (φ.toOrderHom i).1 < j.1 then _ else (_ : Fin (m + 2))).1 = _
              rw [dif_pos hlt]
            have hlt' : (ψ.toOrderHom i).1 < j.1 := hψ.symm ▸ hlt
            rw [delta_val_lt j (ψ.toOrderHom i) hlt', hψ]
          · have hψ : (ψ.toOrderHom i).1 = (φ.toOrderHom i).1 - 1 := by
              change (if h : (φ.toOrderHom i).1 < j.1 then _ else (_ : Fin (m + 2))).1 = _
              rw [dif_neg hlt]
            have hjlt : j.1 < (φ.toOrderHom i).1 := Nat.lt_of_le_of_ne (Nat.not_lt.mp hlt) hi.symm
            have hjle : j.1 ≤ (ψ.toOrderHom i).1 := by rw [hψ]; omega
            rw [delta_val_ge j (ψ.toOrderHom i) hjle, hψ]; omega
        have hp_fac : parityHom w (m + 2) (parityHom_of_hom_bound φ) =
            parityHom w (m + 1) hle ≫ SimplexCategory.δ (Fin.last (m + 2)) := by
          ext (i : Fin (l + 1)) : 3; apply Fin.ext
          have hlt : ((parityHom w (m + 1) hle).toOrderHom i).1 < (Fin.last (m + 2)).1 :=
            ((parityHom w (m + 1) hle).toOrderHom i).2
          exact (delta_val_lt (Fin.last (m + 2))
            ((parityHom w (m + 1) hle).toOrderHom i) hlt).symm
        have hL : C.map φ.op ω = C.map (ψ ≫ SimplexCategory.δ j).op ω :=
          congr_arg (fun g : (⦋l⦌ : SimplexCategory) ⟶ ⦋m + 2⦌ => C.map g.op ω) hφfac
        have hR : C.map (parityHom w (m + 2) (parityHom_of_hom_bound φ)).op ω =
            C.map (parityHom w (m + 1) hle ≫ SimplexCategory.δ (Fin.last (m + 2))).op ω :=
          congr_arg (fun g : (⦋l⦌ : SimplexCategory) ⟶ ⦋m + 2⦌ => C.map g.op ω) hp_fac
        change C.map φ.op ω = C.map (parityHom w (m + 2) (parityHom_of_hom_bound φ)).op ω
        rw [hL, hR, op_comp, op_comp, Functor.map_comp_apply, Functor.map_comp_apply]
        change C.map ψ.op (C.δ j ω) =
          C.map (parityHom w (m + 1) hle).op (C.δ (Fin.last (m + 2)) ω)
        rw [hω j hj0, hω (Fin.last (m + 2)) Fin.last_pos.ne', hFlast]
        dsimp only [F]
        rw [← Functor.map_comp_apply, ← op_comp, hsm_par]
        refine congr_arg (fun g : (⦋_⦌ : SimplexCategory) ⟶ ⦋_⦌ => C.map g.op _) ?_;
          ext (i : Fin (l + 1)) : 3; apply Fin.ext
        have hw_eq : (fun a : Fin (l + 1) =>
            parityVal ((ψ ≫ parityHom (vj j) (m + 1) (hvj_bound j hj0)).toOrderHom a).1) = w := by
          funext a
          have hm := parityPosAux_mod (vj j) (ψ.toOrderHom a).1 (ψ.toOrderHom a).2
          change parityVal (parityPosAux (vj j) (ψ.toOrderHom a).1 (ψ.toOrderHom a).2) = w a
          rw [hm]
          exact congr_arg (fun g => parityVal (g.toOrderHom a).1) hφfac.symm
        exact congr_arg (fun u' => parityPosAux u' i.1 i.2) hw_eq

noncomputable def altTower {C : SSet.{u}} [Quasicategory C] (u : C _⦋1⦌)
    (hu : HasTwoSidedInv u) : (m : ℕ) → { s : C _⦋m⦌ // AltGood u m s } := fun m =>
  match m with
  | 0 =>
    ⟨C.δ 1 u, fun hm => (by omega), fun l φ =>
      congr_arg (fun g : (⦋l⦌ : SimplexCategory) ⟶ ⦋0⦌ => C.map g.op (C.δ 1 u)) (sc_hom_zero_ext _
        _)⟩
  | 1 =>
    ⟨u, fun _ => by
      have hid : firstEdgeHom 1 (le_refl 1) = 𝟙 ⦋1⦌ := by
        ext (j : Fin 2) : 3; fin_cases j <;> rfl
      rw [hid, op_id, Functor.map_id_apply],
      fun l φ => by
        by_cases hlast : parityPosAux (fun i => parityVal (φ.toOrderHom i).1) l
            (Nat.lt_succ_self l) = 1
        · exact congr_arg (fun g => C.map g.op u) (eq_parityHom_of_eq_last φ hlast)
        · have h0 : parityPosAux (fun i => parityVal (φ.toOrderHom i).1) l
              (Nat.lt_succ_self l) = 0 := by
            have := parityHom_of_hom_bound φ; omega
          have hall0 : ∀ i : Fin (l + 1), (φ.toOrderHom i).1 = 0 := by
            intro i
            have hpi : parityPosAux (fun i => parityVal (φ.toOrderHom i).1) i.1 i.2 = 0 := by
              have := parityPosAux_mono (fun i => parityVal (φ.toOrderHom i).1) i.2
                (Nat.lt_succ_self l) (Nat.le_of_lt_succ i.2)
              omega
            have hmod := parityPosAux_mod (fun i => parityVal (φ.toOrderHom i).1) i.1 i.2
            rw [hpi] at hmod
            have : parityVal 0 = false := rfl
            rw [this] at hmod
            have hlt2 : (φ.toOrderHom i).1 < 2 := (φ.toOrderHom i).2
            have hne1 : (φ.toOrderHom i).1 ≠ 1 := fun h1 => by
              have : parityVal (φ.toOrderHom i).1 = true := by rw [h1]; rfl
              exact Bool.false_ne_true (hmod.trans this)
            omega
          refine congr_arg (fun g : (⦋l⦌ : SimplexCategory) ⟶ ⦋1⦌ => C.map g.op u) ?_
          ext (i : Fin (l + 1)) : 3; apply Fin.ext
          have hpi : parityPosAux (fun i => parityVal (φ.toOrderHom i).1) i.1 i.2 = 0 := by
            have := parityPosAux_mono (fun i => parityVal (φ.toOrderHom i).1) i.2
              (Nat.lt_succ_self l) (Nat.le_of_lt_succ i.2)
            omega
          exact (hall0 i).trans hpi.symm⟩
  | m + 2 =>
    let st := altTowerStep u hu m (altTower u hu (m + 1))
    ⟨st.1, st.2.2⟩

lemma exists_coherentIso_map {C : SSet.{u}} [Quasicategory C] (u : C _⦋1⦌)
    (hu : HasTwoSidedInv u) :
    ∃ Φ : coherentIso.{u} ⟶ C, Φ.app (op ⦋1⦌) cohEdge.{u} = u := by
  let s : (m : ℕ) → C _⦋m⦌ := fun m => (altTower u hu m).1
  have hs_u : ∀ (m : ℕ) (hm : 1 ≤ m), C.map (firstEdgeHom m hm).op (s m) = u :=
    fun m hm => (altTower u hu m).2.1 hm
  have hs_par : ∀ (m l : ℕ) (φ : (⦋l⦌ : SimplexCategory) ⟶ ⦋m⦌),
      C.map φ.op (s m) =
        C.map (parityHom (fun i => parityVal (φ.toOrderHom i).1) m
          (parityHom_of_hom_bound φ)).op (s m) :=
    fun m l φ => (altTower u hu m).2.2 l φ
  have hs_last : ∀ m : ℕ, C.δ (Fin.last (m + 1)) (s (m + 1)) = s m := by
    intro m
    cases m with
    | zero => exact congr_arg (fun i : Fin 2 => C.δ i u) (Fin.ext (show (Fin.last 1).1 =
      1 from rfl))
    | succ m => exact (altTowerStep u hu m (altTower u hu (m + 1))).2.1
  have hs_step : ∀ (l m : ℕ) (w : Fin (l + 1) → Bool)
      (h1 : parityPosAux w l (Nat.lt_succ_self l) ≤ m)
      (h2 : parityPosAux w l (Nat.lt_succ_self l) ≤ m + 1),
      C.map (parityHom w (m + 1) h2).op (s (m + 1)) = C.map (parityHom w m h1).op (s m) := by
    intro l m w h1 h2
    have hfac : parityHom w (m + 1) h2 = parityHom w m h1 ≫ SimplexCategory.δ (Fin.last (m + 1)) :=
      by
      ext (i : Fin (l + 1)) : 3; apply Fin.ext
      let pi := (parityHom w m h1).toOrderHom i
      change parityPosAux w i.1 i.2 = ((SimplexCategory.δ (Fin.last (m + 1))).toOrderHom pi).1
      exact (delta_val_lt (Fin.last (m + 1)) pi (by have : pi.1 < m + 1 := pi.2; exact this)).symm
    rw [hfac, op_comp, Functor.map_comp_apply]
    change C.map (parityHom w m h1).op (C.δ (Fin.last (m + 1)) (s (m + 1))) = _
    rw [hs_last]
  have hs_le : ∀ (l m₁ m₂ : ℕ) (w : Fin (l + 1) → Bool) (hm : m₁ ≤ m₂)
      (h1 : parityPosAux w l (Nat.lt_succ_self l) ≤ m₁)
      (h2 : parityPosAux w l (Nat.lt_succ_self l) ≤ m₂),
      C.map (parityHom w m₂ h2).op (s m₂) = C.map (parityHom w m₁ h1).op (s m₁) := by
    intro l m₁ m₂ w hm h1 h2
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm
    induction k with
    | zero => congr 1
    | succ k ih =>
      have hk : parityPosAux w l (Nat.lt_succ_self l) ≤ m₁ + k := le_trans h1 (Nat.le_add_right _ _)
      exact (hs_step l (m₁ + k) w hk h2).trans (ih (Nat.le_add_right _ _) hk)
  let cWord : ∀ {l : ℕ}, coherentIso.{u} _⦋l⦌ → Fin (l + 1) → Bool :=
    fun c i => WalkingIso.equivBool (c.obj i)
  have cBound : ∀ (l : ℕ) (c : coherentIso.{u} _⦋l⦌),
      parityPosAux (cWord c) l (Nat.lt_succ_self l) ≤ l + 1 := fun l c => by
    have := parityPosAux_bound (cWord c) l (Nat.lt_succ_self l)
    split_ifs at this <;> omega
  let Φ : coherentIso.{u} ⟶ C :=
    { app := fun l => TypeCat.ofHom fun c =>
        let c' : coherentIso.{u} _⦋l.unop.len⦌ := c
        C.map (parityHom (cWord c') (l.unop.len + 1) (cBound l.unop.len c')).op
          (s (l.unop.len + 1))
      naturality := by
        rintro ⟨l₁⟩ ⟨l₂⟩ θ
        induction l₁ using SimplexCategory.rec with | _ l₁ =>
        induction l₂ using SimplexCategory.rec with | _ l₂ =>
        ext (c : coherentIso.{u} _⦋l₁⦌)
        let M := max (l₁ + 1) (l₂ + 1)
        let c₂ : coherentIso.{u} _⦋l₂⦌ := coherentIso.{u}.map θ c
        have hb1M : parityPosAux (cWord c) l₁ (Nat.lt_succ_self l₁) ≤ M :=
          le_trans (cBound l₁ c) (le_max_left _ _)
        have hb2M : parityPosAux (cWord c₂) l₂ (Nat.lt_succ_self l₂) ≤ M :=
          le_trans (cBound l₂ c₂) (le_max_right _ _)
        change C.map (parityHom (cWord c₂) (l₂ + 1) (cBound l₂ c₂)).op (s (l₂ + 1)) =
          C.map θ (C.map (parityHom (cWord c) (l₁ + 1) (cBound l₁ c)).op (s (l₁ + 1)))
        rw [← hs_le l₂ (l₂ + 1) M (cWord c₂) (le_max_right _ _) (cBound l₂ c₂) hb2M,
          ← hs_le l₁ (l₁ + 1) M (cWord c) (le_max_left _ _) (cBound l₁ c) hb1M,
          ← Functor.map_comp_apply]
        change C.map (parityHom (cWord c₂) M hb2M).op (s M) =
          C.map (θ.unop ≫ parityHom (cWord c) M hb1M).op (s M)
        rw [hs_par M l₂ (θ.unop ≫ parityHom (cWord c) M hb1M)]
        have hw : (fun i : Fin (l₂ + 1) =>
            parityVal ((θ.unop ≫ parityHom (cWord c) M hb1M).toOrderHom i).1) = cWord c₂ := by
          funext i
          have hm := parityPosAux_mod (cWord c) (θ.unop.toOrderHom i).1 (θ.unop.toOrderHom i).2
          change parityVal (parityPosAux (cWord c) _ _) = cWord c₂ i
          rw [hm]; rfl
        refine congr_arg (fun g : (⦋l₂⦌ : SimplexCategory) ⟶ ⦋M⦌ => C.map g.op (s M)) ?_
        ext (i : Fin (l₂ + 1)) : 3; apply Fin.ext
        exact congr_arg (fun w : Fin (l₂ + 1) → Bool => parityPosAux w i.1 i.2) hw.symm }
  refine ⟨Φ, ?_⟩
  let ch : coherentIso.{u} _⦋1⦌ := cohEdge.{u}
  change C.map (parityHom (cWord ch) 2 (cBound 1 ch)).op (s 2) = u
  have heq : parityHom (cWord ch) 2 (cBound 1 ch) = firstEdgeHom 2 (by omega) := by
    ext (j : Fin 2) : 3; apply Fin.ext
    fin_cases j <;> rfl
  rw [heq]
  exact hs_u 2 (by omega)

end CoherentIsoExtension

section MarkedFibrationPullback

def Fib {X S : MarkedSSet.{u}} (p : X ⟶ S) (s : S.carrier _⦋0⦌) : SSet.{u} where
  obj m :=
    { z : X.carrier.obj m //
      p.hom.app m z = S.carrier.map (SimplexCategory.const m.unop ⦋0⦌ 0).op s }
  map φ := TypeCat.ofHom fun z =>
    ⟨X.carrier.map φ z.1, by
      have hn : p.hom.app _ (X.carrier.map φ z.1) = S.carrier.map φ (p.hom.app _ z.1) :=
        ConcreteCategory.congr_hom (p.hom.naturality φ) z.1
      rw [hn, z.2, ← Functor.map_comp_apply]
      exact congr_arg (fun g : _ ⟶ (⦋0⦌ : SimplexCategory) => S.carrier.map g.op s) (sc_hom_zero_ext
        _ _)⟩
  map_id _ := by ext z; simp
  map_comp _ _ := by ext z; simp

def fibIncl {X S : MarkedSSet.{u}} (p : X ⟶ S) (s : S.carrier _⦋0⦌) :
    Fib p s ⟶ X.carrier where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

lemma p_rlp_gen1 {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    (n : ℕ) (i : Fin (n + 1)) (h0 : 0 < i) (hn : i < Fin.last n) :
    HasLiftingProperty (flatMap (Λ[n, i].ι : _ ⟶ (Δ[n] : SSet.{u}))) p :=
  hp _ (show redGen.{u} (redHom.{u} (Sum.inl ⟨n, i, h0, hn⟩)) from ⟨ULift.up _⟩)

lemma p_rlp_gen2 {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p) (n : ℕ) :
    HasLiftingProperty (outerHornFinalInclusion.{u} n) p :=
  hp _ (show redGen.{u} (redHom.{u} (Sum.inr (Sum.inl n))) from ⟨ULift.up _⟩)

lemma p_rlp_gen3 {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p) :
    HasLiftingProperty compMarkedInclusion.{u} p :=
  hp _ (show redGen.{u} (redHom.{u} (Sum.inr (Sum.inr (Sum.inl ())))) from ⟨ULift.up _⟩)

lemma p_rlp_gen4 {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p) :
    HasLiftingProperty (flatToSharp coherentIso.{u}) p :=
  hp _ (show redGen.{u} (redHom.{u} (Sum.inr (Sum.inr (Sum.inr ())))) from ⟨ULift.up _⟩)

lemma p_lift_inner {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    {n : ℕ} (i : Fin (n + 3)) (h0 : 0 < i) (hn : i < Fin.last (n + 2))
    (F : (j : Fin (n + 3)) → j ≠ i → X.carrier _⦋n + 1⦌)
    (hcompat : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
      X.carrier.δ (j.castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last k)))) (F k hk) =
        X.carrier.δ (k.pred (Fin.ne_zero_of_lt hjk)) (F j hj))
    (τ : S.carrier _⦋n + 2⦌)
    (hτ : ∀ (j : Fin (n + 3)) (hj : j ≠ i), S.carrier.δ j τ = p.hom.app (op ⦋n + 1⦌) (F j hj)) :
    ∃ ω : X.carrier _⦋n + 2⦌, p.hom.app (op ⦋n + 2⦌) ω = τ ∧
      ∀ (j : Fin (n + 3)) (hj : j ≠ i), X.carrier.δ j ω = F j hj := by
  have := p_rlp_gen1 hp (n + 2) i h0 hn
  let hf := hornIsCompatible_of_faces i F hcompat
  let topM : flat (Λ[n + 2, i] : SSet.{u}) ⟶ X :=
    { hom := hf.desc
      map_marked := by
        rintro _ ⟨x, rfl⟩
        have hn' := ConcreteCategory.congr_hom
          (hf.desc.naturality (SimplexCategory.σ (n := 0) 0).op) x
        exact hn'.symm ▸ X.deg_mem _ }
  let botM : flat (Δ[n + 2] : SSet.{u}) ⟶ S :=
    { hom := SSet.yonedaEquiv.symm τ
      map_marked := by
        rintro _ ⟨x, rfl⟩
        have hn' := ConcreteCategory.congr_hom
          ((SSet.yonedaEquiv.symm τ).naturality (SimplexCategory.σ (n := 0) 0).op) x
        exact hn'.symm ▸ S.deg_mem _ }
  have hsq : CommSq topM (flatMap (Λ[n + 2, i].ι : _ ⟶ (Δ[n + 2] : SSet.{u}))) p botM := by
    refine ⟨markedHom_ext (horn.hom_ext' fun j hj => ?_)⟩
    change horn.ι i j hj ≫ hf.desc ≫ p.hom =
      horn.ι i j hj ≫ Λ[n + 2, i].ι ≫ SSet.yonedaEquiv.symm τ
    rw [← Category.assoc, hf.ι_desc, ← Category.assoc, horn.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, hτ j hj, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv hsq.lift.hom, ?_, fun j hj => ?_⟩
  · have hfr : hsq.lift.hom ≫ p.hom = botM.hom := congr_arg MarkedHom.hom hsq.fac_right
    exact ((SSet.yonedaEquiv_comp hsq.lift.hom p.hom).symm.trans
      (congr_arg SSet.yonedaEquiv hfr)).trans (Equiv.apply_symm_apply _ _)
  · have hfl : Λ[n + 2, i].ι ≫ hsq.lift.hom = hf.desc := congr_arg MarkedHom.hom hsq.fac_left
    have hface : (horn.ι i j hj ≫ Λ[n + 2, i].ι) ≫ hsq.lift.hom =
        SSet.yonedaEquiv.symm (F j hj) :=
      (Category.assoc _ _ _).trans ((congr_arg _ hfl).trans (hf.ι_desc j hj))
    rw [horn.ι_ι] at hface
    exact ((yonedaEquiv_delta_comp j hsq.lift.hom).symm.trans
      (congr_arg SSet.yonedaEquiv hface)).trans (Equiv.apply_symm_apply _ _)

lemma p_lift21 {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    (e₀₁ e₁₂ : X.carrier _⦋1⦌) (h : X.carrier.δ 0 e₀₁ = X.carrier.δ 1 e₁₂)
    (τ : S.carrier _⦋2⦌) (hτ2 : S.carrier.δ 2 τ = p.hom.app (op ⦋1⦌) e₀₁)
    (hτ0 : S.carrier.δ 0 τ = p.hom.app (op ⦋1⦌) e₁₂) :
    ∃ α : X.carrier _⦋2⦌, p.hom.app (op ⦋2⦌) α = τ ∧
      X.carrier.δ 2 α = e₀₁ ∧ X.carrier.δ 0 α = e₁₂ := by
  let F : (j : Fin 3) → j ≠ 1 → X.carrier _⦋1⦌ := fun j _ => if j = 0 then e₁₂ else e₀₁
  rcases p_lift_inner hp (n := 0) 1 (Fin.lt_def.mpr (by simp))
    (Fin.lt_def.mpr (by simp [Fin.last])) F
    (by
      intro j k hj hk hjk; fin_cases j <;> fin_cases k
      all_goals try contradiction
      simpa [F] using h) τ
    (by intro j hj; fin_cases j; exact hτ0; exact (hj rfl).elim; exact hτ2)
    with ⟨α, hαp, hαf⟩
  exact ⟨α, hαp, hαf 2 (by simp), hαf 0 (by simp)⟩

lemma p_lift31 {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    (f₀ f₂ f₃ : X.carrier _⦋2⦌)
    (h02 : X.carrier.δ 0 f₂ = X.carrier.δ 1 f₀)
    (h03 : X.carrier.δ 0 f₃ = X.carrier.δ 2 f₀)
    (h23 : X.carrier.δ 2 f₃ = X.carrier.δ 2 f₂)
    (ωb : S.carrier _⦋3⦌)
    (hω0 : S.carrier.δ 0 ωb = p.hom.app (op ⦋2⦌) f₀)
    (hω2 : S.carrier.δ 2 ωb = p.hom.app (op ⦋2⦌) f₂)
    (hω3 : S.carrier.δ 3 ωb = p.hom.app (op ⦋2⦌) f₃) :
    ∃ τ : X.carrier _⦋2⦌, p.hom.app (op ⦋2⦌) τ = S.carrier.δ 1 ωb ∧
      X.carrier.δ 2 τ = X.carrier.δ 1 f₃ ∧
      X.carrier.δ 0 τ = X.carrier.δ 0 f₀ ∧
      X.carrier.δ 1 τ = X.carrier.δ 1 f₂ := by
  let F : (j : Fin 4) → j ≠ 1 → X.carrier _⦋2⦌ := fun j _ =>
    if j = 0 then f₀ else if j = 2 then f₂ else f₃
  rcases p_lift_inner hp (n := 1) 1 (Fin.lt_def.mpr (by simp))
    (Fin.lt_def.mpr (by simp [Fin.last])) F
    (by
      intro j k hj hk hjk; fin_cases j <;> fin_cases k
      all_goals try contradiction
      · simpa [F] using h02
      · simpa [F] using h03
      · exact h23) ωb
    (by intro j hj; fin_cases j; exact hω0; exact (hj rfl).elim; exact hω2; exact hω3)
    with ⟨ω, hωp, hωf⟩
  refine ⟨X.carrier.δ 1 ω,
    (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ (n := 2) 1).op) ω).trans
      (congr_arg (S.carrier.δ 1) hωp),
    (X.carrier.δ_comp_δ_apply (n := 1) (i := 1) (j := 2) (by simp) ω).symm.trans
      (congr_arg (X.carrier.δ 1) (hωf 3 (by simp))),
    (X.carrier.δ_comp_δ_apply (n := 1) (i := 0) (j := 0) (by simp) ω).trans
      (congr_arg (X.carrier.δ 0) (hωf 0 (by simp))),
    (X.carrier.δ_comp_δ_apply (n := 1) (i := 1) (j := 1) (by simp) ω).symm.trans
      (congr_arg (X.carrier.δ 1) (hωf 2 (by simp)))⟩

lemma p_lift32 {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    (f₀ f₁ f₃ : X.carrier _⦋2⦌)
    (h01 : X.carrier.δ 0 f₁ = X.carrier.δ 0 f₀)
    (h03 : X.carrier.δ 0 f₃ = X.carrier.δ 2 f₀)
    (h13 : X.carrier.δ 1 f₃ = X.carrier.δ 2 f₁)
    (ωb : S.carrier _⦋3⦌)
    (hω0 : S.carrier.δ 0 ωb = p.hom.app (op ⦋2⦌) f₀)
    (hω1 : S.carrier.δ 1 ωb = p.hom.app (op ⦋2⦌) f₁)
    (hω3 : S.carrier.δ 3 ωb = p.hom.app (op ⦋2⦌) f₃) :
    ∃ τ : X.carrier _⦋2⦌, p.hom.app (op ⦋2⦌) τ = S.carrier.δ 2 ωb ∧
      X.carrier.δ 2 τ = X.carrier.δ 2 f₃ ∧
      X.carrier.δ 0 τ = X.carrier.δ 1 f₀ ∧
      X.carrier.δ 1 τ = X.carrier.δ 1 f₁ := by
  let F : (j : Fin 4) → j ≠ 2 → X.carrier _⦋2⦌ := fun j _ =>
    if j = 0 then f₀ else if j = 1 then f₁ else f₃
  rcases p_lift_inner hp (n := 1) 2 (Fin.lt_def.mpr (by simp))
    (Fin.lt_def.mpr (by simp [Fin.last])) F
    (by
      intro j k hj hk hjk; fin_cases j <;> fin_cases k
      all_goals try contradiction
      · simpa [F] using h01
      · simpa [F] using h03
      · simpa [F] using h13) ωb
    (by intro j hj; fin_cases j; exact hω0; exact hω1; exact (hj rfl).elim; exact hω3)
    with ⟨ω, hωp, hωf⟩
  refine ⟨X.carrier.δ 2 ω,
    (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ (n := 2) 2).op) ω).trans
      (congr_arg (S.carrier.δ 2) hωp),
    (X.carrier.δ_comp_δ_apply (n := 1) (i := 2) (j := 2) (by simp) ω).symm.trans
      (congr_arg (X.carrier.δ 2) (hωf 3 (by simp))),
    (X.carrier.δ_comp_δ_apply (n := 1) (i := 0) (j := 1) (by simp) ω).trans
      (congr_arg (X.carrier.δ 1) (hωf 0 (by simp))),
    (X.carrier.δ_comp_δ_apply (n := 1) (i := 1) (j := 1) (by simp) ω).trans
      (congr_arg (X.carrier.δ 1) (hωf 1 (by simp)))⟩

lemma p_fib_qcat {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    (s : S.carrier _⦋0⦌) : Quasicategory (Fib p s) where
  hornFilling' n i σ₀ h0 hn := by
    let F : (j : Fin (n + 3)) → j ≠ i → X.carrier _⦋n + 1⦌ := fun j hj =>
      (SSet.yonedaEquiv (horn.ι i j hj ≫ σ₀)).1
    have hcompat : ∀ (j k : Fin (n + 3)) (hj : j ≠ i) (hk : k ≠ i) (hjk : j < k),
        X.carrier.δ (j.castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last k)))) (F k hk) =
          X.carrier.δ (k.pred (Fin.ne_zero_of_lt hjk)) (F j hj) := by
      intro j k hj hk hjk
      let p₁ := j.castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last k)))
      let p₂ := k.pred (Fin.ne_zero_of_lt hjk)
      have hι : SSet.stdSimplex.δ p₁ ≫ horn.ι i k hk =
          SSet.stdSimplex.δ p₂ ≫ horn.ι i j hj := by
        rw [← cancel_mono Λ[n + 2, i].ι, Category.assoc, Category.assoc, horn.ι_ι, horn.ι_ι]
        refine (SSet.stdSimplex.map_comp _ _).symm.trans
          ((congr_arg SSet.stdSimplex.map ?_).trans (SSet.stdSimplex.map_comp _ _))
        have h0 := SimplexCategory.δ_comp_δ (i := p₁) (j := p₂)
          (Fin.le_def.mpr (by have : j.1 < k.1 := hjk; change j.1 ≤ k.1 - 1; omega))
        simpa only [p₁, p₂, Fin.succ_pred, Fin.castSucc_castPred] using h0
      have hc : SSet.stdSimplex.δ p₁ ≫ (horn.ι i k hk ≫ σ₀) =
          SSet.stdSimplex.δ p₂ ≫ (horn.ι i j hj ≫ σ₀) := by
        rw [← Category.assoc, hι, Category.assoc]
      have h1 : (SSet.yonedaEquiv (SSet.stdSimplex.δ p₁ ≫ (horn.ι i k hk ≫ σ₀))).1 =
          X.carrier.δ p₁ (F k hk) :=
        congr_arg Subtype.val (yonedaEquiv_delta_comp p₁ (horn.ι i k hk ≫ σ₀))
      have h2 : (SSet.yonedaEquiv (SSet.stdSimplex.δ p₂ ≫ (horn.ι i j hj ≫ σ₀))).1 =
          X.carrier.δ p₂ (F j hj) :=
        congr_arg Subtype.val (yonedaEquiv_delta_comp p₂ (horn.ι i j hj ≫ σ₀))
      exact h1.symm.trans
        ((congr_arg (fun g : (Δ[n] : SSet.{u}) ⟶ Fib p s => (SSet.yonedaEquiv g).1) hc).trans h2)
    let τ : S.carrier _⦋n + 2⦌ := S.carrier.map (SimplexCategory.const ⦋n + 2⦌ ⦋0⦌ 0).op s
    rcases p_lift_inner hp i h0 hn F hcompat τ (fun j hj => by
      have h2 := (SSet.yonedaEquiv (horn.ι i j hj ≫ σ₀)).2
      rw [h2]
      change S.carrier.map (SimplexCategory.δ j).op
        (S.carrier.map (SimplexCategory.const ⦋n + 2⦌ ⦋0⦌ 0).op s) = _
      rw [← Functor.map_comp_apply, ← op_comp]; rfl) with ⟨ω, hωp, hωf⟩
    refine ⟨SSet.yonedaEquiv.symm ⟨ω, hωp⟩, horn.hom_ext' fun j hj => ?_⟩
    rw [← Category.assoc, horn.ι_ι]
    apply SSet.yonedaEquiv.injective; apply Subtype.ext
    let ωf : (Fib p s) _⦋n + 2⦌ := ⟨ω, hωp⟩
    have h1 := yonedaEquiv_delta_comp j (SSet.yonedaEquiv.symm ωf)
    have h2 : SSet.yonedaEquiv (SSet.yonedaEquiv.symm ωf) = ωf := Equiv.apply_symm_apply _ _
    exact (hωf j hj).symm.trans
      ((congr_arg (fun z : (Fib p s) _⦋n + 2⦌ => ((Fib p s).δ j z).1) h2.symm).trans
        (congr_arg Subtype.val h1.symm))

lemma p_lift_marked_edge {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    (b : X.carrier _⦋0⦌) (eb : S.carrier _⦋1⦌) (heb : eb ∈ S.marked)
    (hd0 : S.carrier.δ 0 eb = p.hom.app (op ⦋0⦌) b) :
    ∃ e : X.carrier _⦋1⦌, e ∈ X.marked ∧ p.hom.app (op ⦋1⦌) e = eb ∧ X.carrier.δ 0 e = b := by
  have := p_rlp_gen2 hp 0
  let topHom : (Λ[1, Fin.last 1] : SSet.{u}) ⟶ X.carrier :=
    Λ[1, Fin.last 1].ι ≫ SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) ≫
      SSet.yonedaEquiv.symm b
  have htop0 : ∀ (hj : (0 : Fin 2) ≠ Fin.last 1),
      horn.ι (Fin.last 1) 0 hj ≫ topHom = SSet.yonedaEquiv.symm b := fun hj => by
    dsimp only [topHom]
    rw [← Category.assoc, horn.ι_ι, ← Category.assoc]
    have hmap : SSet.stdSimplex.δ (0 : Fin 2) ≫
        SSet.stdSimplex.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) = 𝟙 _ := by
      rw [← SSet.stdSimplex.map_id]
      exact (SSet.stdSimplex.map_comp _ _).symm.trans
        (congr_arg SSet.stdSimplex.map (sc_hom_zero_ext _ _))
    rw [hmap, Category.id_comp]
  let topM : outerHornFinalMarked.{u} 0 ⟶ X :=
    { hom := topHom
      map_marked := by
        intro e _
        rcases (SSet.mem_horn_iff_notMem_range e.1 (Fin.last 1)).mp e.2 with
          ⟨j, hji, hnr⟩
        have hj0 : j = 0 := by fin_cases j <;> simp_all [Fin.last]
        subst hj0
        let v0 : (Λ[1, Fin.last 1] : SSet.{u}) _⦋0⦌ := (Λ[1, Fin.last 1] : SSet.{u}).δ 0 e
        have h1 : ∀ s : Fin 2, (SSet.stdSimplex.objEquiv e.1).toOrderHom s = 1 := fun s => by
          have hne : (SSet.stdSimplex.objEquiv e.1).toOrderHom s ≠ 0 := fun h => hnr ⟨s, h⟩
          have : ((SSet.stdSimplex.objEquiv e.1).toOrderHom s).1 < 2 :=
            ((SSet.stdSimplex.objEquiv e.1).toOrderHom s).2
          exact Fin.ext (by
            have : ((SSet.stdSimplex.objEquiv e.1).toOrderHom s).1 ≠ 0 := fun h0 =>
              hne (Fin.ext h0)
            change ((SSet.stdSimplex.objEquiv e.1).toOrderHom s).1 = 1
            omega)
        have he_deg : e = (Λ[1, Fin.last 1] : SSet.{u}).σ 0 v0 := by
          apply Subtype.ext; apply SSet.stdSimplex.objEquiv.injective
          ext (t : Fin 2) : 3
          exact (h1 t).trans (h1 _).symm
        rw [he_deg]
        have hn := ConcreteCategory.congr_hom
          (topHom.naturality (SimplexCategory.σ (n := 0) 0).op) v0
        exact hn.symm ▸ X.deg_mem _ }
  let botM : stdSimplexFinalMarked.{u} 0 ⟶ S :=
    { hom := SSet.yonedaEquiv.symm eb
      map_marked := by
        rintro _ (⟨x, rfl⟩ | rfl)
        · have hn := ConcreteCategory.congr_hom
            ((SSet.yonedaEquiv.symm eb).naturality (SimplexCategory.σ (n := 0) 0).op) x
          exact hn.symm ▸ S.deg_mem _
        · have hid : finalEdge.{u} 0 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
            apply SSet.stdSimplex.objEquiv.injective
            ext (t : Fin 2) : 3; fin_cases t <;> rfl
          rw [hid]
          exact (Equiv.apply_symm_apply SSet.yonedaEquiv eb).symm ▸ heb }
  have hsq : CommSq topM (outerHornFinalInclusion.{u} 0) p botM := by
    refine ⟨markedHom_ext (horn.hom_ext' fun j hj => ?_)⟩
    have hj0 : j = 0 := by fin_cases j <;> simp_all [Fin.last]
    subst hj0
    change horn.ι _ 0 hj ≫ topHom ≫ p.hom =
      horn.ι _ 0 hj ≫ Λ[1, Fin.last 1].ι ≫ SSet.yonedaEquiv.symm eb
    rw [← Category.assoc, htop0 hj, ← Category.assoc, horn.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, hd0, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  have hid : finalEdge.{u} 0 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply SSet.stdSimplex.objEquiv.injective
    ext (t : Fin 2) : 3; fin_cases t <;> rfl
  refine ⟨SSet.yonedaEquiv hsq.lift.hom, ?_, ?_, ?_⟩
  · have hm := hsq.lift.map_marked (Or.inr rfl : finalEdge.{u} 0 ∈ _)
    rwa [hid] at hm
  · have hfr : hsq.lift.hom ≫ p.hom = botM.hom := congr_arg MarkedHom.hom hsq.fac_right
    exact ((SSet.yonedaEquiv_comp hsq.lift.hom p.hom).symm.trans
      (congr_arg SSet.yonedaEquiv hfr)).trans (Equiv.apply_symm_apply _ _)
  · have h0ne : (0 : Fin 2) ≠ Fin.last 1 := by simp [Fin.last]
    have hfl : Λ[1, Fin.last 1].ι ≫ hsq.lift.hom = topHom := congr_arg MarkedHom.hom hsq.fac_left
    have hface : (horn.ι (Fin.last 1) 0 h0ne ≫ Λ[1, Fin.last 1].ι) ≫ hsq.lift.hom =
        SSet.yonedaEquiv.symm b :=
      (Category.assoc _ _ _).trans ((congr_arg _ hfl).trans (htop0 h0ne))
    rw [horn.ι_ι] at hface
    exact ((yonedaEquiv_delta_comp (0 : Fin 2) hsq.lift.hom).symm.trans
      (congr_arg SSet.yonedaEquiv hface)).trans (Equiv.apply_symm_apply _ _)

lemma p_lift_cart {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    {n : ℕ} (F : (j : Fin (n + 3)) → j ≠ Fin.last (n + 2) → X.carrier _⦋n + 1⦌)
    (hcompat : ∀ (j k : Fin (n + 3)) (hj : j ≠ Fin.last (n + 2))
        (hk : k ≠ Fin.last (n + 2)) (hjk : j < k),
      X.carrier.δ (j.castPred (ne_of_lt (lt_of_lt_of_le hjk (Fin.le_last k)))) (F k hk) =
        X.carrier.δ (k.pred (Fin.ne_zero_of_lt hjk)) (F j hj))
    (hmark : (SSet.yonedaEquiv.symm (F 0 Fin.last_pos.ne'.symm)).app (op ⦋1⦌)
        (finalEdge.{u} n) ∈ X.marked)
    (τ : S.carrier _⦋n + 2⦌)
    (hτ : ∀ (j : Fin (n + 3)) (hj : j ≠ Fin.last (n + 2)),
      S.carrier.δ j τ = p.hom.app (op ⦋n + 1⦌) (F j hj)) :
    ∃ ω : X.carrier _⦋n + 2⦌, p.hom.app (op ⦋n + 2⦌) ω = τ ∧
      ∀ (j : Fin (n + 3)) (hj : j ≠ Fin.last (n + 2)), X.carrier.δ j ω = F j hj := by
  have := p_rlp_gen2 hp (n + 1)
  let hf := hornIsCompatible_of_faces (Fin.last (n + 2)) F hcompat
  have hfe_fac : finalEdgeHom n ≫ SimplexCategory.δ (0 : Fin (n + 3)) = finalEdgeHom (n + 1) := by
    ext (t : Fin 2) : 3; apply Fin.ext
    fin_cases t
    · exact delta_val_ge 0 ⟨n, by change n < n + 2; omega⟩ (Nat.zero_le _)
    · exact delta_val_ge 0 (Fin.last (n + 1)) (Nat.zero_le _)
  have hmark_bot : (SSet.yonedaEquiv.symm τ).app (op ⦋1⦌) (finalEdge.{u} (n + 1)) ∈ S.marked := by
    have h0 : SSet.stdSimplex.δ (0 : Fin (n + 3)) ≫ SSet.yonedaEquiv.symm τ =
        SSet.yonedaEquiv.symm (F 0 Fin.last_pos.ne'.symm) ≫ p.hom := by
      apply SSet.yonedaEquiv.injective
      rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, hτ 0 Fin.last_pos.ne'.symm,
        SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    have hfe_eq : (SSet.stdSimplex.δ (0 : Fin (n + 3))).app (op ⦋1⦌) (finalEdge.{u} n) =
        finalEdge.{u} (n + 1) := SSet.stdSimplex.objEquiv.injective hfe_fac
    rw [← hfe_eq]
    change (SSet.stdSimplex.δ (0 : Fin (n + 3)) ≫ SSet.yonedaEquiv.symm τ).app (op ⦋1⦌)
      (finalEdge.{u} n) ∈ S.marked
    rw [h0]
    exact p.map_marked hmark
  let topM : outerHornFinalMarked.{u} (n + 1) ⟶ X :=
    { hom := hf.desc
      map_marked := by
        intro e he
        rcases he with ⟨x, hx⟩ | heq
        · let v0 : (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}) _⦋0⦌ :=
            (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).δ 0 e
          have hxv : x = v0.1 :=
            ((Δ[n + 2] : SSet.{u}).δ_comp_σ_self_apply (0 : Fin 1) x).symm.trans
              (congr_arg ((Δ[n + 2] : SSet.{u}).δ (Fin.castSucc (0 : Fin 1))) hx)
          have he_eq : e = (Λ[n + 2, Fin.last (n + 2)] : SSet.{u}).σ 0 v0 :=
            Subtype.ext (hx.symm.trans (congr_arg ((Δ[n + 2] : SSet.{u}).σ 0) hxv))
          rw [he_eq]
          have hn := ConcreteCategory.congr_hom
            (hf.desc.naturality (SimplexCategory.σ (n := 0) 0).op) v0
          exact hn.symm ▸ X.deg_mem _
        · have he_eq : e = (horn.ι (Fin.last (n + 2)) 0 Fin.last_pos.ne'.symm).app (op ⦋1⦌)
              (finalEdge.{u} n) := by
            apply Subtype.ext
            exact heq.trans (SSet.stdSimplex.objEquiv.injective hfe_fac).symm
          rw [he_eq]
          change (horn.ι (Fin.last (n + 2)) 0 Fin.last_pos.ne'.symm ≫ hf.desc).app (op ⦋1⦌)
            (finalEdge.{u} n) ∈ X.marked
          rw [hf.ι_desc]
          exact hmark }
  let botM : stdSimplexFinalMarked.{u} (n + 1) ⟶ S :=
    { hom := SSet.yonedaEquiv.symm τ
      map_marked := by
        rintro _ (⟨x, rfl⟩ | rfl)
        · have hn := ConcreteCategory.congr_hom
            ((SSet.yonedaEquiv.symm τ).naturality (SimplexCategory.σ (n := 0) 0).op) x
          exact hn.symm ▸ S.deg_mem _
        · exact hmark_bot }
  have hsq : CommSq topM (outerHornFinalInclusion.{u} (n + 1)) p botM := by
    refine ⟨markedHom_ext (horn.hom_ext' fun j hj => ?_)⟩
    change horn.ι _ j hj ≫ hf.desc ≫ p.hom =
      horn.ι _ j hj ≫ Λ[n + 2, Fin.last (n + 2)].ι ≫ SSet.yonedaEquiv.symm τ
    rw [← Category.assoc, hf.ι_desc, ← Category.assoc, horn.ι_ι]
    apply SSet.yonedaEquiv.injective
    rw [yonedaEquiv_delta_comp, Equiv.apply_symm_apply, hτ j hj, SSet.yonedaEquiv_comp,
      Equiv.apply_symm_apply]
  refine ⟨SSet.yonedaEquiv hsq.lift.hom, ?_, fun j hj => ?_⟩
  · have hfr : hsq.lift.hom ≫ p.hom = botM.hom := congr_arg MarkedHom.hom hsq.fac_right
    exact ((SSet.yonedaEquiv_comp hsq.lift.hom p.hom).symm.trans
      (congr_arg SSet.yonedaEquiv hfr)).trans (Equiv.apply_symm_apply _ _)
  · have hfl : Λ[n + 2, Fin.last (n + 2)].ι ≫ hsq.lift.hom = hf.desc :=
      congr_arg MarkedHom.hom hsq.fac_left
    have hface : (horn.ι (Fin.last (n + 2)) j hj ≫ Λ[n + 2, Fin.last (n + 2)].ι) ≫
        hsq.lift.hom = SSet.yonedaEquiv.symm (F j hj) :=
      (Category.assoc _ _ _).trans ((congr_arg _ hfl).trans (hf.ι_desc j hj))
    rw [horn.ι_ι] at hface
    exact ((yonedaEquiv_delta_comp j hsq.lift.hom).symm.trans
      (congr_arg SSet.yonedaEquiv hface)).trans (Equiv.apply_symm_apply _ _)

lemma p_div2 {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    (e₁₂ e₀₂ : X.carrier _⦋1⦌) (hm : e₁₂ ∈ X.marked)
    (hd0 : X.carrier.δ 0 e₀₂ = X.carrier.δ 0 e₁₂)
    (τb : S.carrier _⦋2⦌) (hτ0 : S.carrier.δ 0 τb = p.hom.app (op ⦋1⦌) e₁₂)
    (hτ1 : S.carrier.δ 1 τb = p.hom.app (op ⦋1⦌) e₀₂) :
    ∃ τ : X.carrier _⦋2⦌, p.hom.app (op ⦋2⦌) τ = τb ∧
      X.carrier.δ 0 τ = e₁₂ ∧ X.carrier.δ 1 τ = e₀₂ := by
  let F : (j : Fin 3) → j ≠ Fin.last 2 → X.carrier _⦋1⦌ := fun j _ =>
    if j = 0 then e₁₂ else e₀₂
  have hid : finalEdge.{u} 0 = SSet.stdSimplex.objEquiv.symm (𝟙 ⦋1⦌) := by
    apply SSet.stdSimplex.objEquiv.injective; ext (t : Fin 2) : 3; fin_cases t <;> rfl
  rcases p_lift_cart hp (n := 0) F
    (by
      intro j k hj hk hjk; fin_cases j <;> fin_cases k
      all_goals try (exfalso; exact hj rfl)
      all_goals try (exfalso; exact hk rfl)
      all_goals try (exfalso; simp at hjk; done)
      simpa [F] using hd0)
    (by dsimp [F]; rw [hid]; exact (Equiv.apply_symm_apply SSet.yonedaEquiv e₁₂).symm ▸ hm)
    τb
    (by intro j hj; fin_cases j; exact hτ0; exact hτ1; exact (hj rfl).elim)
    with ⟨τ, hτp, hτf⟩
  exact ⟨τ, hτp, hτf 0 (by simp [Fin.last]), hτf 1 (by simp [Fin.last])⟩

lemma p_div3 {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    (f₀ f₁ f₂ : X.carrier _⦋2⦌) (hm : X.carrier.δ 0 f₀ ∈ X.marked)
    (h01 : X.carrier.δ 0 f₁ = X.carrier.δ 0 f₀)
    (h02 : X.carrier.δ 0 f₂ = X.carrier.δ 1 f₀)
    (h12 : X.carrier.δ 1 f₂ = X.carrier.δ 1 f₁)
    (ωb : S.carrier _⦋3⦌)
    (hω0 : S.carrier.δ 0 ωb = p.hom.app (op ⦋2⦌) f₀)
    (hω1 : S.carrier.δ 1 ωb = p.hom.app (op ⦋2⦌) f₁)
    (hω2 : S.carrier.δ 2 ωb = p.hom.app (op ⦋2⦌) f₂) :
    ∃ τ : X.carrier _⦋2⦌, p.hom.app (op ⦋2⦌) τ = S.carrier.δ 3 ωb ∧
      X.carrier.δ 0 τ = X.carrier.δ 2 f₀ ∧
      X.carrier.δ 1 τ = X.carrier.δ 2 f₁ ∧
      X.carrier.δ 2 τ = X.carrier.δ 2 f₂ := by
  let F : (j : Fin 4) → j ≠ Fin.last 3 → X.carrier _⦋2⦌ := fun j _ =>
    if j = 0 then f₀ else if j = 1 then f₁ else f₂
  have hfe1 : finalEdgeHom 1 = SimplexCategory.δ (0 : Fin 3) := by
    ext (t : Fin 2) : 3; fin_cases t <;> rfl
  have hmark : (SSet.yonedaEquiv.symm f₀).app (op ⦋1⦌) (finalEdge.{u} 1) ∈ X.marked := by
    have heq : (SSet.yonedaEquiv.symm f₀).app (op ⦋1⦌) (finalEdge.{u} 1) = X.carrier.δ 0 f₀ := by
      have : finalEdge.{u} 1 = (Δ[2] : SSet.{u}).δ 0 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) :=
        SSet.stdSimplex.objEquiv.injective (hfe1.trans (Category.comp_id _).symm)
      rw [this]
      exact (ConcreteCategory.congr_hom
        ((SSet.yonedaEquiv.symm f₀).naturality (SimplexCategory.δ (0 : Fin 3)).op) _).trans
        (congr_arg (X.carrier.δ 0) (Equiv.apply_symm_apply SSet.yonedaEquiv f₀))
    rwa [heq]
  rcases p_lift_cart hp (n := 1) F
    (by
      intro j k hj hk hjk; fin_cases j <;> fin_cases k
      all_goals try (exfalso; exact hj rfl)
      all_goals try (exfalso; exact hk rfl)
      all_goals try (exfalso; simp [Fin.lt_def] at hjk; done)
      · simpa [F] using h01
      · simpa [F] using h02
      · simpa [F] using h12)
    hmark ωb
    (by intro j hj; fin_cases j; exact hω0; exact hω1; exact hω2; exact (hj rfl).elim)
    with ⟨ω, hωp, hωf⟩
  refine ⟨X.carrier.δ 3 ω,
    (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ (3 : Fin 4)).op) ω).trans
      (congr_arg (S.carrier.δ 3) hωp),
    (X.carrier.δ_comp_δ_apply (n := 1) (i := 0) (j := 2) (by simp) ω).trans
      (congr_arg (X.carrier.δ 2) (hωf 0 (by simp [Fin.last]))),
    (X.carrier.δ_comp_δ_apply (n := 1) (i := 1) (j := 2) (by simp) ω).trans
      (congr_arg (X.carrier.δ 2) (hωf 1 (by simp [Fin.last]))),
    (X.carrier.δ_comp_δ_apply (n := 1) (i := 2) (j := 2) (by simp) ω).trans
      (congr_arg (X.carrier.δ 2) (hωf 2 (by simp [Fin.last])))⟩

lemma p_comp_marked {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    (τ : X.carrier _⦋2⦌) (h2 : X.carrier.δ 2 τ ∈ X.marked)
    (h0 : X.carrier.δ 0 τ ∈ X.marked) (h1b : S.carrier.δ 1 (p.hom.app (op ⦋2⦌) τ) ∈ S.marked) :
    X.carrier.δ 1 τ ∈ X.marked := by
  have := p_rlp_gen3 hp
  let topM : innerHornTwoMarked.{u} ⟶ X :=
    { hom := SSet.yonedaEquiv.symm τ
      map_marked := by
        rintro e (⟨x, rfl⟩ | ⟨e₀, rfl⟩)
        · have hn := ConcreteCategory.congr_hom
            ((SSet.yonedaEquiv.symm τ).naturality (SimplexCategory.σ (n := 0) 0).op) x
          exact hn.symm ▸ X.deg_mem _
        · let α := SSet.stdSimplex.objEquiv e₀.1
          by_cases heq : α.toOrderHom 0 = α.toOrderHom 1
          · let x : (Δ[2] : SSet.{u}) _⦋0⦌ :=
              SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ (α.toOrderHom 0))
            have hdeg : e₀.1 = (Δ[2] : SSet.{u}).σ 0 x := by
              apply SSet.stdSimplex.objEquiv.injective
              ext (t : Fin 2) : 3; fin_cases t; rfl; exact heq.symm
            change (SSet.yonedaEquiv.symm τ).app (op ⦋1⦌) e₀.1 ∈ X.marked
            rw [hdeg]
            have hn := ConcreteCategory.congr_hom
              ((SSet.yonedaEquiv.symm τ).naturality (SimplexCategory.σ (n := 0) 0).op) x
            exact hn.symm ▸ X.deg_mem _
          · have hlt : (α.toOrderHom 0).1 < (α.toOrderHom 1).1 :=
              lt_of_le_of_ne (α.toOrderHom.monotone (by simp)) (fun h => heq (Fin.ext h))
            have h2lt : (α.toOrderHom 1).1 < 3 := (α.toOrderHom 1).2
            have hnot02 : ¬ ((α.toOrderHom 0).1 = 0 ∧ (α.toOrderHom 1).1 = 2) := by
              rintro ⟨ha0, ha1⟩
              have hcases : (0 : Fin 3) ∉ Set.range α.toOrderHom ∨
                  (2 : Fin 3) ∉ Set.range α.toOrderHom := by
                rcases (SSet.mem_horn_iff_notMem_range e₀.1 (1 : Fin 3)).mp e₀.2 with
                  ⟨j, hj, hjm⟩
                fin_cases j
                · exact Or.inl hjm
                · exact (hj rfl).elim
                · exact Or.inr hjm
              rcases hcases with h0m | h2m
              · exact h0m ⟨0, Fin.ext ha0⟩
              · exact h2m ⟨1, Fin.ext ha1⟩
            by_cases ha0 : (α.toOrderHom 0).1 = 0
            · have ha1 : (α.toOrderHom 1).1 = 1 := by omega
              have hδ2 : e₀.1 = (Δ[2] : SSet.{u}).δ 2 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) := by
                apply SSet.stdSimplex.objEquiv.injective
                ext (t : Fin 2) : 3; apply Fin.ext
                fin_cases t; exact ha0; exact ha1
              change (SSet.yonedaEquiv.symm τ).app (op ⦋1⦌) e₀.1 ∈ X.marked
              rw [hδ2]
              have hn := ConcreteCategory.congr_hom
                ((SSet.yonedaEquiv.symm τ).naturality (SimplexCategory.δ (2 : Fin 3)).op)
                (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
              have hτid : (SSet.yonedaEquiv.symm τ).app (op ⦋2⦌)
                  (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = τ :=
                Equiv.apply_symm_apply SSet.yonedaEquiv τ
              exact (hn.trans (congr_arg (X.carrier.δ 2) hτid)).symm ▸ h2
            · have ha01 : (α.toOrderHom 0).1 = 1 := by omega
              have ha12 : (α.toOrderHom 1).1 = 2 := by omega
              have hδ0 : e₀.1 = (Δ[2] : SSet.{u}).δ 0 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) := by
                apply SSet.stdSimplex.objEquiv.injective
                ext (t : Fin 2) : 3; apply Fin.ext
                fin_cases t; exact ha01; exact ha12
              change (SSet.yonedaEquiv.symm τ).app (op ⦋1⦌) e₀.1 ∈ X.marked
              rw [hδ0]
              have hn := ConcreteCategory.congr_hom
                ((SSet.yonedaEquiv.symm τ).naturality (SimplexCategory.δ (0 : Fin 3)).op)
                (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
              have hτid : (SSet.yonedaEquiv.symm τ).app (op ⦋2⦌)
                  (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = τ :=
                Equiv.apply_symm_apply SSet.yonedaEquiv τ
              exact (hn.trans (congr_arg (X.carrier.δ 0) hτid)).symm ▸ h0 }
  let botM : sharp (Δ[2] : SSet.{u}) ⟶ S :=
    { hom := SSet.yonedaEquiv.symm (p.hom.app (op ⦋2⦌) τ)
      map_marked := by
        intro e _
        let α := SSet.stdSimplex.objEquiv e
        by_cases heq : α.toOrderHom 0 = α.toOrderHom 1
        · let x : (Δ[2] : SSet.{u}) _⦋0⦌ :=
            SSet.stdSimplex.objEquiv.symm (SimplexCategory.const ⦋0⦌ ⦋2⦌ (α.toOrderHom 0))
          have hdeg : e = (Δ[2] : SSet.{u}).σ 0 x := by
            apply SSet.stdSimplex.objEquiv.injective
            ext (t : Fin 2) : 3; fin_cases t; rfl; exact heq.symm
          rw [hdeg]
          have hn := ConcreteCategory.congr_hom
            ((SSet.yonedaEquiv.symm (p.hom.app (op ⦋2⦌) τ)).naturality
              (SimplexCategory.σ (n := 0) 0).op) x
          exact hn.symm ▸ S.deg_mem _
        · have hlt : (α.toOrderHom 0).1 < (α.toOrderHom 1).1 :=
            lt_of_le_of_ne (α.toOrderHom.monotone (by simp)) (fun h => heq (Fin.ext h))
          have h2lt : (α.toOrderHom 1).1 < 3 := (α.toOrderHom 1).2
          have hcases : ((α.toOrderHom 0).1 = 0 ∧ (α.toOrderHom 1).1 = 1) ∨
              ((α.toOrderHom 0).1 = 0 ∧ (α.toOrderHom 1).1 = 2) ∨
              ((α.toOrderHom 0).1 = 1 ∧ (α.toOrderHom 1).1 = 2) := by omega
          rcases hcases with ⟨a0, a1⟩ | ⟨a0, a1⟩ | ⟨a0, a1⟩
          · have hδ : e = (Δ[2] : SSet.{u}).δ 2 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) := by
              apply SSet.stdSimplex.objEquiv.injective
              ext (t : Fin 2) : 3; apply Fin.ext; fin_cases t; exact a0; exact a1
            rw [hδ]
            have hn := ConcreteCategory.congr_hom
              ((SSet.yonedaEquiv.symm (p.hom.app (op ⦋2⦌) τ)).naturality
                (SimplexCategory.δ (2 : Fin 3)).op)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
            have hid2 : (SSet.yonedaEquiv.symm (p.hom.app (op ⦋2⦌) τ)).app (op ⦋2⦌)
                (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = p.hom.app (op ⦋2⦌) τ :=
              Equiv.apply_symm_apply SSet.yonedaEquiv (p.hom.app (op ⦋2⦌) τ)
            have hp2 := ConcreteCategory.congr_hom
              (p.hom.naturality (SimplexCategory.δ (2 : Fin 3)).op) τ
            exact (hn.trans (congr_arg (S.carrier.δ 2) hid2)).symm ▸ (hp2 ▸ p.map_marked h2)
          · have hδ : e = (Δ[2] : SSet.{u}).δ 1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) := by
              apply SSet.stdSimplex.objEquiv.injective
              ext (t : Fin 2) : 3; apply Fin.ext; fin_cases t; exact a0; exact a1
            rw [hδ]
            have hn := ConcreteCategory.congr_hom
              ((SSet.yonedaEquiv.symm (p.hom.app (op ⦋2⦌) τ)).naturality
                (SimplexCategory.δ (1 : Fin 3)).op)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
            have hid2 : (SSet.yonedaEquiv.symm (p.hom.app (op ⦋2⦌) τ)).app (op ⦋2⦌)
                (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = p.hom.app (op ⦋2⦌) τ :=
              Equiv.apply_symm_apply SSet.yonedaEquiv (p.hom.app (op ⦋2⦌) τ)
            exact (hn.trans (congr_arg (S.carrier.δ 1) hid2)).symm ▸ h1b
          · have hδ : e = (Δ[2] : SSet.{u}).δ 0 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) := by
              apply SSet.stdSimplex.objEquiv.injective
              ext (t : Fin 2) : 3; apply Fin.ext; fin_cases t; exact a0; exact a1
            rw [hδ]
            have hn := ConcreteCategory.congr_hom
              ((SSet.yonedaEquiv.symm (p.hom.app (op ⦋2⦌) τ)).naturality
                (SimplexCategory.δ (0 : Fin 3)).op)
              (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
            have hid2 : (SSet.yonedaEquiv.symm (p.hom.app (op ⦋2⦌) τ)).app (op ⦋2⦌)
                (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = p.hom.app (op ⦋2⦌) τ :=
              Equiv.apply_symm_apply SSet.yonedaEquiv (p.hom.app (op ⦋2⦌) τ)
            have hp0 := ConcreteCategory.congr_hom
              (p.hom.naturality (SimplexCategory.δ (0 : Fin 3)).op) τ
            exact (hn.trans (congr_arg (S.carrier.δ 0) hid2)).symm ▸ (hp0 ▸ p.map_marked h0) }
  have hsq : CommSq topM compMarkedInclusion.{u} p botM := by
    refine ⟨markedHom_ext ?_⟩
    apply SSet.yonedaEquiv.injective
    change SSet.yonedaEquiv (SSet.yonedaEquiv.symm τ ≫ p.hom) =
      SSet.yonedaEquiv (𝟙 _ ≫ SSet.yonedaEquiv.symm (p.hom.app (op ⦋2⦌) τ))
    rw [Category.id_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  have hfl : hsq.lift.hom = SSet.yonedaEquiv.symm τ :=
    (Category.id_comp hsq.lift.hom).symm.trans (congr_arg MarkedHom.hom hsq.fac_left)
  let e02 : (Δ[2] : SSet.{u}) _⦋1⦌ := (Δ[2] : SSet.{u}).δ 1 (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hm := hsq.lift.map_marked (Set.mem_univ e02)
  change hsq.lift.hom.app (op ⦋1⦌) e02 ∈ X.marked at hm
  rw [hfl] at hm
  have hn : (SSet.yonedaEquiv.symm τ).app (op ⦋1⦌) e02 =
      X.carrier.δ 1 ((SSet.yonedaEquiv.symm τ).app (op ⦋2⦌)
        (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))) :=
    ConcreteCategory.congr_hom
      ((SSet.yonedaEquiv.symm τ).naturality (SimplexCategory.δ (1 : Fin 3)).op)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌))
  have hτid : (SSet.yonedaEquiv.symm τ).app (op ⦋2⦌)
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋2⦌)) = τ :=
    Equiv.apply_symm_apply SSet.yonedaEquiv τ
  exact (hn.trans (congr_arg (X.carrier.δ 1) hτid)) ▸ hm

lemma p_fib_iso_marked {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    (s : S.carrier _⦋0⦌) (u : (Fib p s) _⦋1⦌) (hinv : HasTwoSidedInv u) :
    u.1 ∈ X.marked := by
  have _ : Quasicategory (Fib p s) := p_fib_qcat hp s
  have := p_rlp_gen4 hp
  rcases exists_coherentIso_map u hinv with ⟨Φ, hΦ⟩
  let topM : flat coherentIso.{u} ⟶ X :=
    { hom := Φ ≫ fibIncl p s
      map_marked := by
        rintro _ ⟨x, rfl⟩
        have hn := ConcreteCategory.congr_hom
          ((Φ ≫ fibIncl p s).naturality (SimplexCategory.σ (n := 0) 0).op) x
        exact hn.symm ▸ X.deg_mem _ }
  let botM : sharp coherentIso.{u} ⟶ S :=
    { hom :=
        { app := fun m => TypeCat.ofHom fun _ =>
            S.carrier.map (SimplexCategory.const m.unop ⦋0⦌ 0).op s
          naturality := fun _ _ φ => by
            ext _
            change S.carrier.map (SimplexCategory.const _ ⦋0⦌ 0).op s =
              S.carrier.map φ (S.carrier.map (SimplexCategory.const _ ⦋0⦌ 0).op s)
            rw [← Functor.map_comp_apply]
            exact congr_arg (fun g : _ ⟶ (⦋0⦌ : SimplexCategory) => S.carrier.map g.op s)
              (sc_hom_zero_ext _ _) }
      map_marked := fun _ _ => by
        have hdeg : S.carrier.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op s = S.carrier.σ 0 s :=
          congr_arg (fun g : _ ⟶ (⦋0⦌ : SimplexCategory) => S.carrier.map g.op s)
            (sc_hom_zero_ext _ (SimplexCategory.σ (n := 0) 0))
        exact hdeg.symm ▸ S.deg_mem s }
  have hsq : CommSq topM (flatToSharp coherentIso.{u}) p botM :=
    ⟨markedHom_ext (by ext m c; exact (Φ.app m c).2)⟩
  have hfl : hsq.lift.hom = Φ ≫ fibIncl p s :=
    (Category.id_comp hsq.lift.hom).symm.trans (congr_arg MarkedHom.hom hsq.fac_left)
  have hm := hsq.lift.map_marked (Set.mem_univ cohEdge.{u})
  change hsq.lift.hom.app (op ⦋1⦌) cohEdge.{u} ∈ X.marked at hm
  rw [hfl] at hm
  change (Φ.app (op ⦋1⦌) cohEdge.{u}).1 ∈ X.marked at hm
  rwa [hΦ] at hm

def fibMk0 {X S : MarkedSSet.{u}} (p : X ⟶ S) {s : S.carrier _⦋0⦌}
    (a : X.carrier _⦋0⦌) (ha : p.hom.app (op ⦋0⦌) a = s) : (Fib p s) _⦋0⦌ :=
  ⟨a, ha.trans ((congr_arg (fun g : _ ⟶ (⦋0⦌ : SimplexCategory) => S.carrier.map g.op s)
    (sc_hom_zero_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))).trans
    (by simp)).symm⟩

lemma fib0_p {X S : MarkedSSet.{u}} (p : X ⟶ S) {s : S.carrier _⦋0⦌}
    (a : (Fib p s) _⦋0⦌) : p.hom.app (op ⦋0⦌) a.1 = s :=
  a.2.trans ((congr_arg (fun g : _ ⟶ (⦋0⦌ : SimplexCategory) => S.carrier.map g.op s)
    (sc_hom_zero_ext (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0) (𝟙 ⦋0⦌))).trans (by simp))

lemma fib1_of_p {X S : MarkedSSet.{u}} (p : X ⟶ S) {s : S.carrier _⦋0⦌}
    {e : X.carrier _⦋1⦌} (he : p.hom.app (op ⦋1⦌) e = S.carrier.σ 0 s) :
    p.hom.app (op ⦋1⦌) e = S.carrier.map (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0).op s :=
  he.trans (congr_arg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => S.carrier.map g.op s)
    (sc_hom_zero_ext (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ (n := 0) 0))).symm

lemma fib1_p {X S : MarkedSSet.{u}} (p : X ⟶ S) {s : S.carrier _⦋0⦌}
    (e : (Fib p s) _⦋1⦌) : p.hom.app (op ⦋1⦌) e.1 = S.carrier.σ 0 s :=
  e.2.trans (congr_arg (fun g : (⦋1⦌ : SimplexCategory) ⟶ ⦋0⦌ => S.carrier.map g.op s)
    (sc_hom_zero_ext (SimplexCategory.const ⦋1⦌ ⦋0⦌ 0) (SimplexCategory.σ (n := 0) 0)))

lemma fib2_of_p {X S : MarkedSSet.{u}} (p : X ⟶ S) {s : S.carrier _⦋0⦌}
    {τ : X.carrier _⦋2⦌} (hτ : p.hom.app (op ⦋2⦌) τ = S.carrier.σ 0 (S.carrier.σ 0 s)) :
    p.hom.app (op ⦋2⦌) τ = S.carrier.map (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0).op s :=
  hτ.trans ((congr_arg (fun g : _ ⟶ (⦋0⦌ : SimplexCategory) => S.carrier.map g.op s)
    (sc_hom_zero_ext (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
      (SimplexCategory.σ (n := 1) 0 ≫ SimplexCategory.σ (n := 0) 0))).trans
    (by rw [op_comp, Functor.map_comp_apply]; rfl)).symm

lemma fib2_p {X S : MarkedSSet.{u}} (p : X ⟶ S) {s : S.carrier _⦋0⦌}
    (τ : (Fib p s) _⦋2⦌) : p.hom.app (op ⦋2⦌) τ.1 = S.carrier.σ 0 (S.carrier.σ 0 s) :=
  τ.2.trans ((congr_arg (fun g : _ ⟶ (⦋0⦌ : SimplexCategory) => S.carrier.map g.op s)
    (sc_hom_zero_ext (SimplexCategory.const ⦋2⦌ ⦋0⦌ 0)
      (SimplexCategory.σ (n := 1) 0 ≫ SimplexCategory.σ (n := 0) 0))).trans
    (by rw [op_comp, Functor.map_comp_apply]; rfl))

def IsPbSq {X S : MarkedSSet.{u}} (p : X ⟶ S) (eb : S.carrier _⦋1⦌)
    (c c' w u : X.carrier _⦋1⦌) : Prop :=
  ∃ (h : X.carrier _⦋1⦌) (α β : X.carrier _⦋2⦌),
    p.hom.app (op ⦋2⦌) α = S.carrier.σ 1 eb ∧
    X.carrier.δ 2 α = c ∧ X.carrier.δ 0 α = w ∧ X.carrier.δ 1 α = h ∧
    p.hom.app (op ⦋2⦌) β = S.carrier.σ 0 eb ∧
    X.carrier.δ 2 β = u ∧ X.carrier.δ 0 β = c' ∧ X.carrier.δ 1 β = h

lemma isPbSq_id {X S : MarkedSSet.{u}} (p : X ⟶ S) (eb : S.carrier _⦋1⦌)
    (c : X.carrier _⦋1⦌) (hc : p.hom.app (op ⦋1⦌) c = eb) :
    IsPbSq p eb c c (X.carrier.σ 0 (X.carrier.δ 0 c)) (X.carrier.σ 0 (X.carrier.δ 1 c)) := by
  refine ⟨c, X.carrier.σ 1 c, X.carrier.σ 0 c, ?_,
    X.carrier.δ_comp_σ_succ_apply (1 : Fin 2) c,
    sset_δ_σ_le (Q := X.carrier) (0 : Fin 2) (0 : Fin 1) (by simp) c,
    X.carrier.δ_comp_σ_self_apply (1 : Fin 2) c, ?_,
    sset_δ_σ_gt (Q := X.carrier) (1 : Fin 2) (0 : Fin 1) (by simp) c,
    X.carrier.δ_comp_σ_self_apply (0 : Fin 2) c,
    X.carrier.δ_comp_σ_succ_apply (0 : Fin 2) c⟩
  · exact (ConcreteCategory.congr_hom
      (p.hom.naturality (SimplexCategory.σ (n := 1) 1).op) c).trans (congr_arg (S.carrier.σ 1) hc)
  · exact (ConcreteCategory.congr_hom
      (p.hom.naturality (SimplexCategory.σ (n := 1) 0).op) c).trans (congr_arg (S.carrier.σ 0) hc)

lemma isPbSq_exists {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    {s₁ s₂ : S.carrier _⦋0⦌} (eb : S.carrier _⦋1⦌)
    (hs1 : S.carrier.δ 1 eb = s₁) (hs2 : S.carrier.δ 0 eb = s₂)
    (c c' : X.carrier _⦋1⦌) (hc : p.hom.app (op ⦋1⦌) c = eb)
    (hc' : p.hom.app (op ⦋1⦌) c' = eb) (hc'm : c' ∈ X.marked)
    (w : (Fib p s₂) _⦋1⦌) (hws : X.carrier.δ 1 w.1 = X.carrier.δ 0 c)
    (hwt : X.carrier.δ 0 w.1 = X.carrier.δ 0 c') :
    ∃ u : (Fib p s₁) _⦋1⦌,
      X.carrier.δ 1 u.1 = X.carrier.δ 1 c ∧
      X.carrier.δ 0 u.1 = X.carrier.δ 1 c' ∧
      IsPbSq p eb c c' w.1 u.1 := by
  have hpw : p.hom.app (op ⦋1⦌) w.1 = S.carrier.σ 0 s₂ := fib1_p p w
  rcases p_lift21 hp c w.1 hws.symm (S.carrier.σ 1 eb)
    ((S.carrier.δ_comp_σ_succ_apply (1 : Fin 2) eb).trans hc.symm)
    ((sset_δ_σ_le (Q := S.carrier) (0 : Fin 2) (0 : Fin 1) (by simp) eb).trans
      ((congr_arg (S.carrier.σ 0) hs2).trans hpw.symm))
    with ⟨α, hαp, hα2, hα0⟩
  let h := X.carrier.δ 1 α
  have hph : p.hom.app (op ⦋1⦌) h = eb :=
    (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ (1 : Fin 3)).op) α).trans
      ((congr_arg (S.carrier.δ 1) hαp).trans (S.carrier.δ_comp_σ_self_apply (1 : Fin 2) eb))
  have hhd0 : X.carrier.δ 0 h = X.carrier.δ 0 c' :=
    (X.carrier.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by simp) α).trans
      ((congr_arg (X.carrier.δ 0) hα0).trans hwt)
  rcases p_div2 hp c' h hc'm hhd0 (S.carrier.σ 0 eb)
    ((S.carrier.δ_comp_σ_self_apply (0 : Fin 2) eb).trans hc'.symm)
    ((S.carrier.δ_comp_σ_succ_apply (0 : Fin 2) eb).trans hph.symm)
    with ⟨β, hβp, hβ0, hβ1⟩
  let u0 := X.carrier.δ 2 β
  have hpu0 : p.hom.app (op ⦋1⦌) u0 = S.carrier.σ 0 s₁ :=
    (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ (2 : Fin 3)).op) β).trans
      ((congr_arg (S.carrier.δ 2) hβp).trans
        ((sset_δ_σ_gt (Q := S.carrier) (1 : Fin 2) (0 : Fin 1) (by simp) eb).trans
          (congr_arg (S.carrier.σ 0) hs1)))
  have hus : X.carrier.δ 1 u0 = X.carrier.δ 1 c :=
    (X.carrier.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) β).trans
      ((congr_arg (X.carrier.δ 1) hβ1).trans
        ((X.carrier.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) α).symm.trans
          (congr_arg (X.carrier.δ 1) hα2)))
  have hut : X.carrier.δ 0 u0 = X.carrier.δ 1 c' :=
    (X.carrier.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by simp) β).trans
      (congr_arg (X.carrier.δ 1) hβ0)
  exact ⟨⟨u0, fib1_of_p p hpu0⟩, hus, hut, ⟨h, α, β, hαp, hα2, hα0, rfl, hβp, rfl, hβ0, hβ1⟩⟩

lemma isPbSq_unique {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    {s₁ : S.carrier _⦋0⦌} (eb : S.carrier _⦋1⦌) (hs1 : S.carrier.δ 1 eb = s₁)
    (c c' w : X.carrier _⦋1⦌) (hc : p.hom.app (op ⦋1⦌) c = eb) (hc'm : c' ∈ X.marked)
    {a a' : (Fib p s₁) _⦋0⦌} (u₁ u₂ : (Fib p s₁) _⦋1⦌)
    (hu1s : (Fib p s₁).δ 1 u₁ = a) (hu1t : (Fib p s₁).δ 0 u₁ = a')
    (hu2s : (Fib p s₁).δ 1 u₂ = a) (hu2t : (Fib p s₁).δ 0 u₂ = a')
    (h1 : IsPbSq p eb c c' w u₁.1) (h2 : IsPbSq p eb c c' w u₂.1) :
    have _ : Quasicategory (Fib p s₁) := p_fib_qcat hp s₁
    qHom u₁ hu1s hu1t = qHom u₂ hu2s hu2t := by
  have _ : Quasicategory (Fib p s₁) := p_fib_qcat hp s₁
  rcases h1 with ⟨h₁, α₁, β₁, hα1p, hα12, hα10, hα11, hβ1p, hβ12, hβ10, hβ11⟩
  rcases h2 with ⟨h₂, α₂, β₂, hα2p, hα22, hα20, hα21, hβ2p, hβ22, hβ20, hβ21⟩
  let ωb1 : S.carrier _⦋3⦌ := S.carrier.σ 0 (S.carrier.σ 1 eb)
  have hωb1_0 : S.carrier.δ 0 ωb1 = S.carrier.σ 1 eb :=
    S.carrier.δ_comp_σ_self_apply (0 : Fin 3) _
  have hωb1_1 : S.carrier.δ 1 ωb1 = S.carrier.σ 1 eb :=
    S.carrier.δ_comp_σ_succ_apply (0 : Fin 3) _
  have hωb1_2 : S.carrier.δ 2 ωb1 = S.carrier.σ 0 eb :=
    (sset_δ_σ_gt (Q := S.carrier) (1 : Fin 3) (0 : Fin 2) (by simp) _).trans
      (congr_arg (S.carrier.σ 0) (S.carrier.δ_comp_σ_self_apply (1 : Fin 2) eb))
  have hωb1_3 : S.carrier.δ 3 ωb1 = S.carrier.σ 0 eb :=
    (sset_δ_σ_gt (Q := S.carrier) (2 : Fin 3) (0 : Fin 2) (by simp) _).trans
      (congr_arg (S.carrier.σ 0) (S.carrier.δ_comp_σ_succ_apply (1 : Fin 2) eb))
  rcases p_lift32 hp α₂ α₁ (X.carrier.σ 0 c)
    (hα10.trans hα20.symm)
    ((X.carrier.δ_comp_σ_self_apply (0 : Fin 2) c).trans hα22.symm)
    ((X.carrier.δ_comp_σ_succ_apply (0 : Fin 2) c).trans hα12.symm)
    ωb1 (hωb1_0.trans hα2p.symm) (hωb1_1.trans hα1p.symm)
    (hωb1_3.trans ((congr_arg (S.carrier.σ 0) hc.symm).trans
      (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.σ (n := 1) 0).op) c).symm))
    with ⟨γ, hγp, hγ2, hγ0, hγ1⟩
  let ωb2 : S.carrier _⦋3⦌ := S.carrier.σ 0 (S.carrier.σ 0 eb)
  rcases p_div3 hp β₂ β₁ γ (hβ20.symm ▸ hc'm)
    (hβ10.trans hβ20.symm) (hγ0.trans (hα21.trans hβ21.symm)) (hγ1.trans (hα11.trans hβ11.symm))
    ωb2
    ((S.carrier.δ_comp_σ_self_apply (0 : Fin 3) _).trans hβ2p.symm)
    ((S.carrier.δ_comp_σ_succ_apply (0 : Fin 3) _).trans hβ1p.symm)
    ((sset_δ_σ_gt (Q := S.carrier) (1 : Fin 3) (0 : Fin 2) (by simp) _).trans
      ((congr_arg (S.carrier.σ 0) (S.carrier.δ_comp_σ_succ_apply (0 : Fin 2) eb)).trans
        (hωb1_2.symm.trans hγp.symm)))
    with ⟨τ, hτp, hτ0, hτ1, hτ2⟩
  have hτ_fib : p.hom.app (op ⦋2⦌) τ = S.carrier.σ 0 (S.carrier.σ 0 s₁) := by
    rw [hτp]
    exact (sset_δ_σ_gt (Q := S.carrier) (2 : Fin 3) (0 : Fin 2) (by simp) _).trans
      (congr_arg (S.carrier.σ 0)
        ((sset_δ_σ_gt (Q := S.carrier) (1 : Fin 2) (0 : Fin 1) (by simp) eb).trans
          (congr_arg (S.carrier.σ 0) hs1)))
  have hc1a : X.carrier.δ 1 c = a.1 := by
    have : X.carrier.δ 1 u₁.1 = X.carrier.δ 1 c :=
      (congr_arg (X.carrier.δ 1) hβ12.symm).trans
        ((X.carrier.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) β₁).trans
          ((congr_arg (X.carrier.δ 1) hβ11).trans
            ((congr_arg (X.carrier.δ 1) hα11.symm).trans
              ((X.carrier.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) α₁).symm.trans
                (congr_arg (X.carrier.δ 1) hα12)))))
    exact this.symm.trans (congr_arg Subtype.val hu1s)
  let τf : (Fib p s₁) _⦋2⦌ := ⟨τ, fib2_of_p p hτ_fib⟩
  have hcomp := qHom_comp_of_simplex (X := Fib p s₁)
    ((Fib p s₁).δ_comp_σ_succ_apply (0 : Fin 1) a)
    ((Fib p s₁).δ_comp_σ_self_apply (0 : Fin 1) a)
    hu2s hu2t hu1s hu1t τf
    (Subtype.ext (hτ2.trans (hγ2.trans
      ((sset_δ_σ_gt (Q := X.carrier) (1 : Fin 2) (0 : Fin 1) (by simp) c).trans
        (congr_arg (X.carrier.σ 0) hc1a)))))
    (Subtype.ext (hτ0.trans hβ22))
    (Subtype.ext (hτ1.trans hβ12))
  rw [qHom_id, Category.id_comp] at hcomp
  exact hcomp.symm

lemma isPbSq_homotopic {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    {s₂ : S.carrier _⦋0⦌} (eb : S.carrier _⦋1⦌) (hs2 : S.carrier.δ 0 eb = s₂)
    (c c' u : X.carrier _⦋1⦌) (w₁ w₂ : (Fib p s₂) _⦋1⦌) (τw : (Fib p s₂) _⦋2⦌)
    (hτ2 : (Fib p s₂).δ 2 τw = w₁)
    (hτ0 : (Fib p s₂).δ 0 τw = (Fib p s₂).σ 0 ((Fib p s₂).δ 0 w₁))
    (hτ1 : (Fib p s₂).δ 1 τw = w₂)
    (h1 : IsPbSq p eb c c' w₁.1 u) :
    IsPbSq p eb c c' w₂.1 u := by
  rcases h1 with ⟨h, α, β, hαp, hα2, hα0, hα1, hβp, hβ2, hβ0, hβ1⟩
  have hpτw : p.hom.app (op ⦋2⦌) τw.1 = S.carrier.σ 0 (S.carrier.σ 0 s₂) := fib2_p p τw
  let ωb : S.carrier _⦋3⦌ := S.carrier.σ 1 (S.carrier.σ 1 eb)
  have hd0h : X.carrier.δ 0 h = X.carrier.δ 0 w₁.1 :=
    (congr_arg (X.carrier.δ 0) hα1.symm).trans
      ((X.carrier.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by simp) α).trans
        (congr_arg (X.carrier.δ 0) hα0))
  have hph : p.hom.app (op ⦋1⦌) h = eb :=
    (congr_arg (p.hom.app (op ⦋1⦌)) hα1.symm).trans
      ((ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ (1 : Fin 3)).op) α).trans
        ((congr_arg (S.carrier.δ 1) hαp).trans (S.carrier.δ_comp_σ_self_apply (1 : Fin 2) eb)))
  rcases p_lift32 hp τw.1 (X.carrier.σ 1 h) α
    ((sset_δ_σ_le (Q := X.carrier) (0 : Fin 2) (0 : Fin 1) (by simp) h).trans
      ((congr_arg (X.carrier.σ 0) hd0h).trans (congr_arg Subtype.val hτ0).symm))
    (hα0.trans (congr_arg Subtype.val hτ2).symm)
    (hα1.trans (X.carrier.δ_comp_σ_succ_apply (1 : Fin 2) h).symm)
    ωb
    ((sset_δ_σ_le (Q := S.carrier) (0 : Fin 3) (0 : Fin 2) (by simp) _).trans
      ((congr_arg (S.carrier.σ 0)
        (sset_δ_σ_le (Q := S.carrier) (0 : Fin 2) (0 : Fin 1) (by simp) eb)).trans
        ((congr_arg (fun z => S.carrier.σ 0 (S.carrier.σ 0 z)) hs2).trans hpτw.symm)))
    ((S.carrier.δ_comp_σ_self_apply (1 : Fin 3) _).trans
      ((congr_arg (S.carrier.σ 1) hph.symm).trans
        (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.σ (n := 1) 1).op) h).symm))
    ((sset_δ_σ_gt (Q := S.carrier) (2 : Fin 3) (1 : Fin 2) (by simp) _).trans
      ((congr_arg (S.carrier.σ 1) (S.carrier.δ_comp_σ_succ_apply (1 : Fin 2) eb)).trans hαp.symm))
    with ⟨α', hα'p, hα'2, hα'0, hα'1⟩
  refine ⟨h, α', β,
    hα'p.trans (S.carrier.δ_comp_σ_succ_apply (1 : Fin 3) _),
    hα'2.trans hα2,
    hα'0.trans (congr_arg Subtype.val hτ1),
    hα'1.trans (X.carrier.δ_comp_σ_self_apply (1 : Fin 2) h),
    hβp, hβ2, hβ0, hβ1⟩

lemma isPbSq_comp {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    {s₁ s₂ : S.carrier _⦋0⦌} (eb : S.carrier _⦋1⦌)
    (hs1 : S.carrier.δ 1 eb = s₁) (hs2 : S.carrier.δ 0 eb = s₂)
    (c₀ c₁ c₂ : X.carrier _⦋1⦌)
    (w₀₁ w₁₂ w₀₂ : (Fib p s₂) _⦋1⦌) (τw : (Fib p s₂) _⦋2⦌)
    (hτw2 : (Fib p s₂).δ 2 τw = w₀₁) (hτw0 : (Fib p s₂).δ 0 τw = w₁₂)
    (hτw1 : (Fib p s₂).δ 1 τw = w₀₂)
    (u₀₁ u₁₂ u₀₂ : (Fib p s₁) _⦋1⦌) (τu : (Fib p s₁) _⦋2⦌)
    (hτu2 : (Fib p s₁).δ 2 τu = u₀₁) (hτu0 : (Fib p s₁).δ 0 τu = u₁₂)
    (hτu1 : (Fib p s₁).δ 1 τu = u₀₂)
    (h01 : IsPbSq p eb c₀ c₁ w₀₁.1 u₀₁.1)
    (h12 : IsPbSq p eb c₁ c₂ w₁₂.1 u₁₂.1) :
    IsPbSq p eb c₀ c₂ w₀₂.1 u₀₂.1 := by
  rcases h01 with ⟨h₁, α₁, β₁, hα1p, hα12, hα10, hα11, hβ1p, hβ12, hβ10, hβ11⟩
  rcases h12 with ⟨h₂, α₂, β₂, hα2p, hα22, hα20, hα21, hβ2p, hβ22, hβ20, hβ21⟩
  have hph1 : p.hom.app (op ⦋1⦌) h₁ = eb :=
    (congr_arg (p.hom.app (op ⦋1⦌)) hα11.symm).trans
      ((ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ (1 : Fin 3)).op) α₁).trans
        ((congr_arg (S.carrier.δ 1) hα1p).trans (S.carrier.δ_comp_σ_self_apply (1 : Fin 2) eb)))
  have hpw12 : p.hom.app (op ⦋1⦌) w₁₂.1 = S.carrier.σ 0 s₂ := fib1_p p w₁₂
  have hdh1w12 : X.carrier.δ 0 h₁ = X.carrier.δ 1 w₁₂.1 := by
    have h1 : X.carrier.δ 0 h₁ = X.carrier.δ 0 w₀₁.1 :=
      (congr_arg (X.carrier.δ 0) hα11.symm).trans
        ((X.carrier.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by simp) α₁).trans
          (congr_arg (X.carrier.δ 0) hα10))
    have h2 : X.carrier.δ 0 w₀₁.1 = X.carrier.δ 1 w₁₂.1 :=
      (congr_arg (fun z : (Fib p s₂) _⦋1⦌ => X.carrier.δ 0 z.1) hτw2.symm).trans
        ((X.carrier.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by simp) τw.1).trans
          (congr_arg (fun z : (Fib p s₂) _⦋1⦌ => X.carrier.δ 1 z.1) hτw0))
    exact h1.trans h2
  rcases p_lift21 hp h₁ w₁₂.1 hdh1w12 (S.carrier.σ 1 eb)
    ((S.carrier.δ_comp_σ_succ_apply (1 : Fin 2) eb).trans hph1.symm)
    ((sset_δ_σ_le (Q := S.carrier) (0 : Fin 2) (0 : Fin 1) (by simp) eb).trans
      ((congr_arg (S.carrier.σ 0) hs2).trans hpw12.symm))
    with ⟨δs, hδp, hδ2, hδ0⟩
  have hpτw : p.hom.app (op ⦋2⦌) τw.1 = S.carrier.σ 0 (S.carrier.σ 0 s₂) := fib2_p p τw
  have hpτu : p.hom.app (op ⦋2⦌) τu.1 = S.carrier.σ 0 (S.carrier.σ 0 s₁) := fib2_p p τu
  rcases p_lift32 hp τw.1 δs α₁
    (hδ0.trans (congr_arg Subtype.val hτw0).symm)
    (hα10.trans (congr_arg Subtype.val hτw2).symm)
    (hα11.trans hδ2.symm)
    (S.carrier.σ 1 (S.carrier.σ 1 eb))
    ((sset_δ_σ_le (Q := S.carrier) (0 : Fin 3) (0 : Fin 2) (by simp) _).trans
      ((congr_arg (S.carrier.σ 0)
        (sset_δ_σ_le (Q := S.carrier) (0 : Fin 2) (0 : Fin 1) (by simp) eb)).trans
        ((congr_arg (fun z => S.carrier.σ 0 (S.carrier.σ 0 z)) hs2).trans hpτw.symm)))
    ((S.carrier.δ_comp_σ_self_apply (1 : Fin 3) _).trans hδp.symm)
    ((sset_δ_σ_gt (Q := S.carrier) (2 : Fin 3) (1 : Fin 2) (by simp) _).trans
      ((congr_arg (S.carrier.σ 1) (S.carrier.δ_comp_σ_succ_apply (1 : Fin 2) eb)).trans hα1p.symm))
    with ⟨α, hαp, hα2, hα0, hα1⟩
  let ωm : S.carrier _⦋3⦌ := S.carrier.σ 2 (S.carrier.σ 0 eb)
  have hωm0 : S.carrier.δ 0 ωm = S.carrier.σ 1 eb :=
    (sset_δ_σ_le (Q := S.carrier) (0 : Fin 3) (1 : Fin 2) (by simp) _).trans
      (congr_arg (S.carrier.σ 1) (S.carrier.δ_comp_σ_self_apply (0 : Fin 2) eb))
  have hωm1 : S.carrier.δ 1 ωm = S.carrier.σ 1 eb :=
    (sset_δ_σ_le (Q := S.carrier) (1 : Fin 3) (1 : Fin 2) (by simp) _).trans
      (congr_arg (S.carrier.σ 1) (S.carrier.δ_comp_σ_succ_apply (0 : Fin 2) eb))
  have hωm2 : S.carrier.δ 2 ωm = S.carrier.σ 0 eb := S.carrier.δ_comp_σ_self_apply (2 : Fin 3) _
  have hωm3 : S.carrier.δ 3 ωm = S.carrier.σ 0 eb := S.carrier.δ_comp_σ_succ_apply (2 : Fin 3) _
  rcases p_lift32 hp α₂ δs β₁
    (hδ0.trans hα20.symm) (hβ10.trans hα22.symm) (hβ11.trans hδ2.symm)
    ωm (hωm0.trans hα2p.symm) (hωm1.trans hδp.symm) (hωm3.trans hβ1p.symm)
    with ⟨εs, hεp, hε2, hε0, hε1⟩
  rcases p_lift31 hp β₂ εs τu.1
    (hε0.trans (hα21.trans hβ21.symm))
    ((congr_arg Subtype.val hτu0).trans hβ22.symm)
    ((congr_arg Subtype.val hτu2).trans (hε2.trans hβ12).symm)
    (S.carrier.σ 0 (S.carrier.σ 0 eb))
    ((S.carrier.δ_comp_σ_self_apply (0 : Fin 3) _).trans hβ2p.symm)
    ((sset_δ_σ_gt (Q := S.carrier) (1 : Fin 3) (0 : Fin 2) (by simp) _).trans
      ((congr_arg (S.carrier.σ 0) (S.carrier.δ_comp_σ_succ_apply (0 : Fin 2) eb)).trans
        (hωm2.symm.trans hεp.symm)))
    ((sset_δ_σ_gt (Q := S.carrier) (2 : Fin 3) (0 : Fin 2) (by simp) _).trans
      ((congr_arg (S.carrier.σ 0)
        (sset_δ_σ_gt (Q := S.carrier) (1 : Fin 2) (0 : Fin 1) (by simp) eb)).trans
        ((congr_arg (fun z => S.carrier.σ 0 (S.carrier.σ 0 z)) hs1).trans hpτu.symm)))
    with ⟨β, hβp, hβ2, hβ0, hβ1⟩
  exact ⟨X.carrier.δ 1 δs, α, β,
    hαp.trans (S.carrier.δ_comp_σ_succ_apply (1 : Fin 3) _),
    hα2.trans hα12, hα0.trans (congr_arg Subtype.val hτw1), hα1,
    hβp.trans (S.carrier.δ_comp_σ_succ_apply (0 : Fin 3) _),
    hβ2.trans (congr_arg Subtype.val hτu1), hβ0.trans hβ20, hβ1.trans hε1⟩

structure CartChoice {X S : MarkedSSet.{u}} (p : X ⟶ S) {s₁ s₂ : S.carrier _⦋0⦌}
    (eb : S.carrier _⦋1⦌) (hs1 : S.carrier.δ 1 eb = s₁) (hs2 : S.carrier.δ 0 eb = s₂) where
  obj : (Fib p s₂) _⦋0⦌ → (Fib p s₁) _⦋0⦌
  cart : (b : (Fib p s₂) _⦋0⦌) → X.carrier _⦋1⦌
  cart_marked : ∀ b, cart b ∈ X.marked
  cart_p : ∀ b, p.hom.app (op ⦋1⦌) (cart b) = eb
  cart_src : ∀ b, X.carrier.δ 1 (cart b) = (obj b).1
  cart_tgt : ∀ b, X.carrier.δ 0 (cart b) = b.1

noncomputable def mkCartChoice {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    {s₁ s₂ : S.carrier _⦋0⦌} (eb : S.carrier _⦋1⦌) (heb : eb ∈ S.marked)
    (hs1 : S.carrier.δ 1 eb = s₁) (hs2 : S.carrier.δ 0 eb = s₂) :
    CartChoice p eb hs1 hs2 :=
  let ch : (b : (Fib p s₂) _⦋0⦌) →
      { e : X.carrier _⦋1⦌ // e ∈ X.marked ∧ p.hom.app (op ⦋1⦌) e = eb ∧ X.carrier.δ 0 e = b.1 } :=
    fun b =>
      let h := p_lift_marked_edge hp b.1 eb heb (hs2.trans (fib0_p p b).symm)
      ⟨h.choose, h.choose_spec⟩
  { obj := fun b => fibMk0 p (X.carrier.δ 1 (ch b).1)
      ((ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ (1 : Fin 2)).op) (ch
        b).1).trans
        ((congr_arg (S.carrier.δ 1) (ch b).2.2.1).trans hs1))
    cart := fun b => (ch b).1
    cart_marked := fun b => (ch b).2.1
    cart_p := fun b => (ch b).2.2.1
    cart_src := fun _ => rfl
    cart_tgt := fun b => (ch b).2.2.2 }

noncomputable def pbFunctor {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    {s₁ s₂ : S.carrier _⦋0⦌} {eb : S.carrier _⦋1⦌}
    {hs1 : S.carrier.δ 1 eb = s₁} {hs2 : S.carrier.δ 0 eb = s₂}
    (C : CartChoice p eb hs1 hs2) :
    have _ : Quasicategory (Fib p s₁) := p_fib_qcat hp s₁
    have _ : Quasicategory (Fib p s₂) := p_fib_qcat hp s₂
    QHo (Fib p s₂) ⥤ QHo (Fib p s₁) := by
  have _ : Quasicategory (Fib p s₁) := p_fib_qcat hp s₁
  have _ : Quasicategory (Fib p s₂) := p_fib_qcat hp s₂
  let mapEdge : {b b' : (Fib p s₂) _⦋0⦌} →
      Truncated.Edge (X := (SSet.truncation 2).obj (Fib p s₂)) b b' →
      (qObj (C.obj b) ⟶ qObj (C.obj b')) := fun {b b'} e =>
    let hex := isPbSq_exists hp eb hs1 hs2 (C.cart b) (C.cart b') (C.cart_p b) (C.cart_p b')
      (C.cart_marked b') e.edge
      ((congr_arg Subtype.val e.src_eq).trans (C.cart_tgt b).symm)
      ((congr_arg Subtype.val e.tgt_eq).trans (C.cart_tgt b').symm)
    qHom hex.choose
      (Subtype.ext (hex.choose_spec.1.trans (C.cart_src b)))
      (Subtype.ext (hex.choose_spec.2.1.trans (C.cart_src b')))
  have mapEdge_spec : ∀ {b b' : (Fib p s₂) _⦋0⦌}
      (e : Truncated.Edge (X := (SSet.truncation 2).obj (Fib p s₂)) b b')
      (u : (Fib p s₁) _⦋1⦌) (hus : (Fib p s₁).δ 1 u = C.obj b)
      (hut : (Fib p s₁).δ 0 u = C.obj b'),
      IsPbSq p eb (C.cart b) (C.cart b') e.edge.1 u.1 →
        mapEdge e = qHom u hus hut := fun {b b'} e u hus hut hpb => by
    let hex := isPbSq_exists hp eb hs1 hs2 (C.cart b) (C.cart b') (C.cart_p b) (C.cart_p b')
      (C.cart_marked b') e.edge
      ((congr_arg Subtype.val e.src_eq).trans (C.cart_tgt b).symm)
      ((congr_arg Subtype.val e.tgt_eq).trans (C.cart_tgt b').symm)
    exact isPbSq_unique hp eb hs1 (C.cart b) (C.cart b') e.edge.1 (C.cart_p b)
      (C.cart_marked b') hex.choose u _ _ hus hut hex.choose_spec.2.2 hpb
  refine
    { obj := fun b => qObj (C.obj b.pt)
      map := fun {b b'} f =>
        Quotient.liftOn f mapEdge (fun e₁ e₂ hrel => by
          rcases hrel with ⟨cs⟩
          let hex := isPbSq_exists hp eb hs1 hs2 (C.cart b.pt) (C.cart b'.pt)
            (C.cart_p b.pt) (C.cart_p b'.pt) (C.cart_marked b'.pt) e₁.edge
            ((congr_arg Subtype.val e₁.src_eq).trans (C.cart_tgt b.pt).symm)
            ((congr_arg Subtype.val e₁.tgt_eq).trans (C.cart_tgt b'.pt).symm)
          have hpb2 := isPbSq_homotopic hp eb hs2 (C.cart b.pt) (C.cart b'.pt)
            hex.choose.1 e₁.edge e₂.edge cs.simplex cs.d₂
            (cs.d₀.trans (congr_arg ((Fib p s₂).σ 0) e₁.tgt_eq.symm)) cs.d₁
            hex.choose_spec.2.2
          exact (mapEdge_spec e₂ hex.choose
            (Subtype.ext (hex.choose_spec.1.trans (C.cart_src b.pt)))
            (Subtype.ext (hex.choose_spec.2.1.trans (C.cart_src b'.pt))) hpb2).symm)
      map_id := fun b => by
        change mapEdge (Truncated.Edge.id b.pt) = 𝟙 (qObj (C.obj b.pt))
        rw [← qHom_id (C.obj b.pt)]
        refine mapEdge_spec (Truncated.Edge.id b.pt) ((Fib p s₁).σ 0 (C.obj b.pt)) _ _ ?_
        have hid := isPbSq_id p eb (C.cart b.pt) (C.cart_p b.pt)
        rwa [C.cart_tgt b.pt, C.cart_src b.pt] at hid
      map_comp := fun {b₀ b₁ b₂} f₀₁ f₁₂ => by
        induction f₀₁ using Quotient.ind with | _ e₀₁ =>
        induction f₁₂ using Quotient.ind with | _ e₁₂ =>
        obtain ⟨e₀₂, hcomp⟩ := Truncated.HomotopyCategory₂.homMk_surjective
          (Truncated.HomotopyCategory₂.homMk e₀₁ ≫ Truncated.HomotopyCategory₂.homMk e₁₂)
        change Quotient.liftOn
            (Truncated.HomotopyCategory₂.homMk e₀₁ ≫ Truncated.HomotopyCategory₂.homMk e₁₂)
            mapEdge _ = _
        rw [← hcomp]
        rcases Truncated.Edge.CompStruct.nonempty_iff.mpr hcomp.symm with ⟨csw⟩
        let hex01 := isPbSq_exists hp eb hs1 hs2 (C.cart b₀.pt) (C.cart b₁.pt)
          (C.cart_p b₀.pt) (C.cart_p b₁.pt) (C.cart_marked b₁.pt) e₀₁.edge
          ((congr_arg Subtype.val e₀₁.src_eq).trans (C.cart_tgt b₀.pt).symm)
          ((congr_arg Subtype.val e₀₁.tgt_eq).trans (C.cart_tgt b₁.pt).symm)
        let hex12 := isPbSq_exists hp eb hs1 hs2 (C.cart b₁.pt) (C.cart b₂.pt)
          (C.cart_p b₁.pt) (C.cart_p b₂.pt) (C.cart_marked b₂.pt) e₁₂.edge
          ((congr_arg Subtype.val e₁₂.src_eq).trans (C.cart_tgt b₁.pt).symm)
          ((congr_arg Subtype.val e₁₂.tgt_eq).trans (C.cart_tgt b₂.pt).symm)
        let u₀₁ := hex01.choose
        let u₁₂ := hex12.choose
        have hu01s : (Fib p s₁).δ 1 u₀₁ = C.obj b₀.pt :=
          Subtype.ext (hex01.choose_spec.1.trans (C.cart_src b₀.pt))
        have hu01t : (Fib p s₁).δ 0 u₀₁ = C.obj b₁.pt :=
          Subtype.ext (hex01.choose_spec.2.1.trans (C.cart_src b₁.pt))
        have hu12s : (Fib p s₁).δ 1 u₁₂ = C.obj b₁.pt :=
          Subtype.ext (hex12.choose_spec.1.trans (C.cart_src b₁.pt))
        have hu12t : (Fib p s₁).δ 0 u₁₂ = C.obj b₂.pt :=
          Subtype.ext (hex12.choose_spec.2.1.trans (C.cart_src b₂.pt))
        rcases qcat_fill21 (X := Fib p s₁) u₀₁ u₁₂ (hu01t.trans hu12s.symm)
          with ⟨τu, hτu2, hτu0⟩
        let u₀₂ := (Fib p s₁).δ 1 τu
        have hu02s : (Fib p s₁).δ 1 u₀₂ = C.obj b₀.pt :=
          (((Fib p s₁).δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) τu).symm.trans
            (congr_arg ((Fib p s₁).δ 1) hτu2)).trans hu01s
        have hu02t : (Fib p s₁).δ 0 u₀₂ = C.obj b₂.pt :=
          (((Fib p s₁).δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by simp) τu).trans
            (congr_arg ((Fib p s₁).δ 0) hτu0)).trans hu12t
        have hpb02 := isPbSq_comp hp eb hs1 hs2 (C.cart b₀.pt) (C.cart b₁.pt) (C.cart b₂.pt)
          e₀₁.edge e₁₂.edge e₀₂.edge csw.simplex csw.d₂ csw.d₀ csw.d₁
          u₀₁ u₁₂ u₀₂ τu hτu2 hτu0 rfl hex01.choose_spec.2.2 hex12.choose_spec.2.2
        change mapEdge e₀₂ = qHom u₀₁ hu01s hu01t ≫ qHom u₁₂ hu12s hu12t
        rw [mapEdge_spec e₀₂ u₀₂ hu02s hu02t hpb02]
        exact (qHom_comp_of_simplex hu01s hu01t hu12s hu12t hu02s hu02t τu hτu2 hτu0 rfl).symm }

lemma pbFunctor_map_spec {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    {s₁ s₂ : S.carrier _⦋0⦌} {eb : S.carrier _⦋1⦌}
    {hs1 : S.carrier.δ 1 eb = s₁} {hs2 : S.carrier.δ 0 eb = s₂}
    (C : CartChoice p eb hs1 hs2)
    {b b' : (Fib p s₂) _⦋0⦌} (w : (Fib p s₂) _⦋1⦌)
    (hws : (Fib p s₂).δ 1 w = b) (hwt : (Fib p s₂).δ 0 w = b')
    (u : (Fib p s₁) _⦋1⦌) (hus : (Fib p s₁).δ 1 u = C.obj b)
    (hut : (Fib p s₁).δ 0 u = C.obj b')
    (hpb : IsPbSq p eb (C.cart b) (C.cart b') w.1 u.1) :
    have _ : Quasicategory (Fib p s₁) := p_fib_qcat hp s₁
    have _ : Quasicategory (Fib p s₂) := p_fib_qcat hp s₂
    (pbFunctor hp C).map (qHom w hws hwt) = qHom u hus hut := by
  have _ : Quasicategory (Fib p s₁) := p_fib_qcat hp s₁
  have _ : Quasicategory (Fib p s₂) := p_fib_qcat hp s₂
  let hex := isPbSq_exists hp eb hs1 hs2 (C.cart b) (C.cart b') (C.cart_p b) (C.cart_p b')
    (C.cart_marked b') w
    ((congr_arg Subtype.val hws).trans (C.cart_tgt b).symm)
    ((congr_arg Subtype.val hwt).trans (C.cart_tgt b').symm)
  exact isPbSq_unique hp eb hs1 (C.cart b) (C.cart b') w.1 (C.cart_p b)
    (C.cart_marked b') hex.choose u _ _ hus hut hex.choose_spec.2.2 hpb

lemma pbLoopNatIso {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    {s₁ s₂ : S.carrier _⦋0⦌} {fBar gBar : S.carrier _⦋1⦌}
    {hf1 : S.carrier.δ 1 fBar = s₁} {hf2 : S.carrier.δ 0 fBar = s₂}
    {hg1 : S.carrier.δ 1 gBar = s₂} {hg2 : S.carrier.δ 0 gBar = s₁}
    (Cf : CartChoice p fBar hf1 hf2) (Cg : CartChoice p gBar hg1 hg2)
    (σb : S.carrier _⦋2⦌) (hσ2 : S.carrier.δ 2 σb = fBar)
    (hσ0 : S.carrier.δ 0 σb = gBar) (hσ1 : S.carrier.δ 1 σb = S.carrier.σ 0 s₁) :
    have _ : Quasicategory (Fib p s₁) := p_fib_qcat hp s₁
    have _ : Quasicategory (Fib p s₂) := p_fib_qcat hp s₂
    ∃ (η : pbFunctor hp Cg ⋙ pbFunctor hp Cf ≅ 𝟭 (QHo (Fib p s₁))),
      ∀ (a : (Fib p s₁) _⦋0⦌) (μ : X.carrier _⦋2⦌),
        p.hom.app (op ⦋2⦌) μ = σb →
        X.carrier.δ 2 μ = Cf.cart (Cg.obj a) →
        X.carrier.δ 0 μ = Cg.cart a →
        ∃ (c : (Fib p s₁) _⦋1⦌) (hcs : (Fib p s₁).δ 1 c = Cf.obj (Cg.obj a))
          (hct : (Fib p s₁).δ 0 c = a),
          c.1 = X.carrier.δ 1 μ ∧ η.hom.app (qObj a) = qHom c hcs hct := by
  have _ : Quasicategory (Fib p s₁) := p_fib_qcat hp s₁
  have _ : Quasicategory (Fib p s₂) := p_fib_qcat hp s₂
  have mkComp : ∀ a : (Fib p s₁) _⦋0⦌,
      ∃ (μ : X.carrier _⦋2⦌) (c : (Fib p s₁) _⦋1⦌)
        (hcs : (Fib p s₁).δ 1 c = Cf.obj (Cg.obj a)) (hct : (Fib p s₁).δ 0 c = a),
        p.hom.app (op ⦋2⦌) μ = σb ∧
        X.carrier.δ 2 μ = Cf.cart (Cg.obj a) ∧
        X.carrier.δ 0 μ = Cg.cart a ∧
        c.1 = X.carrier.δ 1 μ ∧ c.1 ∈ X.marked := by
    intro a
    rcases p_lift21 hp (Cf.cart (Cg.obj a)) (Cg.cart a)
      ((Cf.cart_tgt (Cg.obj a)).trans (Cg.cart_src a).symm) σb
      (hσ2.trans (Cf.cart_p _).symm) (hσ0.trans (Cg.cart_p _).symm)
      with ⟨μ, hμp, hμ2, hμ0⟩
    have hpc : p.hom.app (op ⦋1⦌) (X.carrier.δ 1 μ) = S.carrier.σ 0 s₁ :=
      (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ (1 : Fin 3)).op) μ).trans
        ((congr_arg (S.carrier.δ 1) hμp).trans hσ1)
    let c : (Fib p s₁) _⦋1⦌ := ⟨X.carrier.δ 1 μ, fib1_of_p p hpc⟩
    have hcs : (Fib p s₁).δ 1 c = Cf.obj (Cg.obj a) := Subtype.ext
      (((X.carrier.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) μ).symm.trans
        (congr_arg (X.carrier.δ 1) hμ2)).trans (Cf.cart_src _))
    have hct : (Fib p s₁).δ 0 c = a := Subtype.ext
      (((X.carrier.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by simp) μ).trans
        (congr_arg (X.carrier.δ 0) hμ0)).trans (Cg.cart_tgt a))
    have hcm : c.1 ∈ X.marked := p_comp_marked hp μ
      (hμ2.symm ▸ Cf.cart_marked _) (hμ0.symm ▸ Cg.cart_marked a)
      (by rw [hμp, hσ1]; exact S.deg_mem s₁)
    exact ⟨μ, c, hcs, hct, hμp, hμ2, hμ0, rfl, hcm⟩
  have comp_nat : ∀ {a a' : (Fib p s₁) _⦋0⦌}
      (μ : X.carrier _⦋2⦌) (c : (Fib p s₁) _⦋1⦌)
      (hcs : (Fib p s₁).δ 1 c = Cf.obj (Cg.obj a)) (hct : (Fib p s₁).δ 0 c = a)
      (_ : p.hom.app (op ⦋2⦌) μ = σb) (_ : X.carrier.δ 2 μ = Cf.cart (Cg.obj a))
      (_ : X.carrier.δ 0 μ = Cg.cart a) (_ : c.1 = X.carrier.δ 1 μ)
      (μ' : X.carrier _⦋2⦌) (c' : (Fib p s₁) _⦋1⦌)
      (hc's : (Fib p s₁).δ 1 c' = Cf.obj (Cg.obj a')) (hc't : (Fib p s₁).δ 0 c' = a')
      (_ : p.hom.app (op ⦋2⦌) μ' = σb) (_ : X.carrier.δ 2 μ' = Cf.cart (Cg.obj a'))
      (_ : X.carrier.δ 0 μ' = Cg.cart a') (_ : c'.1 = X.carrier.δ 1 μ')
      (w : (Fib p s₁) _⦋1⦌) (hws : (Fib p s₁).δ 1 w = a) (hwt : (Fib p s₁).δ 0 w = a'),
      (pbFunctor hp Cf).map ((pbFunctor hp Cg).map (qHom w hws hwt)) ≫ qHom c' hc's hc't =
        qHom c hcs hct ≫ qHom w hws hwt := by
    intro a a' μ c hcs hct hμp hμ2 hμ0 hcμ μ' c' hc's hc't hμ'p hμ'2 hμ'0 hc'μ' w hws hwt
    rcases isPbSq_exists hp gBar hg1 hg2 (Cg.cart a) (Cg.cart a') (Cg.cart_p a) (Cg.cart_p a')
      (Cg.cart_marked a') w
      ((congr_arg Subtype.val hws).trans (Cg.cart_tgt a).symm)
      ((congr_arg Subtype.val hwt).trans (Cg.cart_tgt a').symm)
      with ⟨u₁, hu1s, hu1t, ⟨hg, αg, βg, hαgp, hαg2, hαg0, hαg1, hβgp, hβg2, hβg0, hβg1⟩⟩
    have hu1s' : (Fib p s₂).δ 1 u₁ = Cg.obj a := Subtype.ext (hu1s.trans (Cg.cart_src a))
    have hu1t' : (Fib p s₂).δ 0 u₁ = Cg.obj a' := Subtype.ext (hu1t.trans (Cg.cart_src a'))
    rcases isPbSq_exists hp fBar hf1 hf2 (Cf.cart (Cg.obj a)) (Cf.cart (Cg.obj a'))
      (Cf.cart_p _) (Cf.cart_p _) (Cf.cart_marked _) u₁
      ((congr_arg Subtype.val hu1s').trans (Cf.cart_tgt _).symm)
      ((congr_arg Subtype.val hu1t').trans (Cf.cart_tgt _).symm)
      with ⟨u₀, hu0s, hu0t, ⟨hf, αf, βf, hαfp, hαf2, hαf0, hαf1, hβfp, hβf2, hβf0, hβf1⟩⟩
    have hu0s' : (Fib p s₁).δ 1 u₀ = Cf.obj (Cg.obj a) := Subtype.ext (hu0s.trans (Cf.cart_src _))
    have hu0t' : (Fib p s₁).δ 0 u₀ = Cf.obj (Cg.obj a') := Subtype.ext (hu0t.trans (Cf.cart_src _))
    have hmap1 := pbFunctor_map_spec hp Cg w hws hwt u₁ hu1s' hu1t'
      ⟨hg, αg, βg, hαgp, hαg2, hαg0, hαg1, hβgp, hβg2, hβg0, hβg1⟩
    have hmap2 := pbFunctor_map_spec hp Cf u₁ hu1s' hu1t' u₀ hu0s' hu0t'
      ⟨hf, αf, βf, hαfp, hαf2, hαf0, hαf1, hβfp, hβf2, hβf0, hβf1⟩
    refine (congr_arg (· ≫ qHom c' hc's hc't)
      ((congr_arg (pbFunctor hp Cf).map hmap1).trans hmap2)).trans ?_
    rcases qcat_fill21 (X := Fib p s₁) u₀ c' (hu0t'.trans hc's.symm) with ⟨ξ, hξ2, hξ0⟩
    let d := (Fib p s₁).δ 1 ξ
    have hds : (Fib p s₁).δ 1 d = Cf.obj (Cg.obj a) :=
      (((Fib p s₁).δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) ξ).symm.trans
        (congr_arg ((Fib p s₁).δ 1) hξ2)).trans hu0s'
    have hdt : (Fib p s₁).δ 0 d = a' :=
      (((Fib p s₁).δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by simp) ξ).trans
        (congr_arg ((Fib p s₁).δ 0) hξ0)).trans hc't
    have hpξ : p.hom.app (op ⦋2⦌) ξ.1 = S.carrier.σ 0 (S.carrier.σ 0 s₁) := fib2_p p ξ
    have hpw : p.hom.app (op ⦋1⦌) w.1 = S.carrier.σ 0 s₁ := fib1_p p w
    rcases p_lift31 hp μ' ξ.1 βf
      ((congr_arg Subtype.val hξ0).trans hc'μ')
      (hβf0.trans hμ'2.symm)
      (hβf2.trans (congr_arg Subtype.val hξ2).symm)
      (S.carrier.σ 0 σb)
      ((S.carrier.δ_comp_σ_self_apply (0 : Fin 3) σb).trans hμ'p.symm)
      ((sset_δ_σ_gt (Q := S.carrier) (1 : Fin 3) (0 : Fin 2) (by simp) σb).trans
        ((congr_arg (S.carrier.σ 0) hσ1).trans hpξ.symm))
      ((sset_δ_σ_gt (Q := S.carrier) (2 : Fin 3) (0 : Fin 2) (by simp) σb).trans
        ((congr_arg (S.carrier.σ 0) hσ2).trans hβfp.symm))
      with ⟨ρ₁, hρ1p, hρ12, hρ10, hρ11⟩
    have hρ1p' : p.hom.app (op ⦋2⦌) ρ₁ = σb :=
      hρ1p.trans (S.carrier.δ_comp_σ_succ_apply (0 : Fin 3) σb)
    rcases p_lift32 hp βg ρ₁ αf
      (hρ10.trans (hμ'0.trans hβg0.symm))
      (hαf0.trans hβg2.symm)
      (hαf1.trans (hρ12.trans hβf1).symm)
      (S.carrier.σ 1 σb)
      ((sset_δ_σ_le (Q := S.carrier) (0 : Fin 3) (0 : Fin 2) (by simp) σb).trans
        ((congr_arg (S.carrier.σ 0) hσ0).trans hβgp.symm))
      ((S.carrier.δ_comp_σ_self_apply (1 : Fin 3) σb).trans hρ1p'.symm)
      ((sset_δ_σ_gt (Q := S.carrier) (2 : Fin 3) (1 : Fin 2) (by simp) σb).trans
        ((congr_arg (S.carrier.σ 1) hσ2).trans hαfp.symm))
      with ⟨ρ₂, hρ2p, hρ22, hρ20, hρ21⟩
    have hρ2p' : p.hom.app (op ⦋2⦌) ρ₂ = σb :=
      hρ2p.trans (S.carrier.δ_comp_σ_succ_apply (1 : Fin 3) σb)
    rcases p_lift31 hp αg ρ₂ μ
      (hρ20.trans (hβg1.trans hαg1.symm))
      (hμ0.trans hαg2.symm)
      (hμ2.trans (hρ22.trans hαf2).symm)
      (S.carrier.σ 2 σb)
      ((sset_δ_σ_le (Q := S.carrier) (0 : Fin 3) (1 : Fin 2) (by simp) σb).trans
        ((congr_arg (S.carrier.σ 1) hσ0).trans hαgp.symm))
      ((S.carrier.δ_comp_σ_self_apply (2 : Fin 3) σb).trans hρ2p'.symm)
      ((S.carrier.δ_comp_σ_succ_apply (2 : Fin 3) σb).trans hμp.symm)
      with ⟨ρ₃, hρ3p, hρ32, hρ30, hρ31⟩
    have hρ3_fib : p.hom.app (op ⦋2⦌) ρ₃ = S.carrier.σ 0 (S.carrier.σ 0 s₁) :=
      hρ3p.trans ((sset_δ_σ_le (Q := S.carrier) (1 : Fin 3) (1 : Fin 2) (by simp) σb).trans
        ((congr_arg (S.carrier.σ 1) hσ1).trans
          (S.carrier.σ_comp_σ_apply (n := 0) (i := (0 : Fin 1)) (j := (0 : Fin 1))
            (by simp) s₁).symm))
    let ρ₃f : (Fib p s₁) _⦋2⦌ := ⟨ρ₃, fib2_of_p p hρ3_fib⟩
    have hL := qHom_comp_of_simplex hu0s' hu0t' hc's hc't hds hdt ξ hξ2 hξ0 rfl
    have hR := qHom_comp_of_simplex hcs hct hws hwt hds hdt ρ₃f
      (Subtype.ext (hρ32.trans hcμ.symm))
      (Subtype.ext (hρ30.trans hαg0))
      (Subtype.ext (hρ31.trans (hρ21.trans hρ11)))
    exact hL.trans hR.symm
  have comp_isIso : ∀ (a : (Fib p s₁) _⦋0⦌) (c : (Fib p s₁) _⦋1⦌)
      (hcs : (Fib p s₁).δ 1 c = Cf.obj (Cg.obj a)) (hct : (Fib p s₁).δ 0 c = a),
      c.1 ∈ X.marked → IsIso (qHom c hcs hct) := by
    intro a c hcs hct hcm
    have hpc : p.hom.app (op ⦋1⦌) c.1 = S.carrier.σ 0 s₁ := fib1_p p c
    rcases p_div2 hp c.1 (X.carrier.σ 0 a.1) hcm
      ((X.carrier.δ_comp_σ_self_apply (0 : Fin 1) a.1).trans (congr_arg Subtype.val hct).symm)
      (S.carrier.σ 0 (S.carrier.σ 0 s₁))
      ((S.carrier.δ_comp_σ_self_apply (0 : Fin 2) _).trans hpc.symm)
      ((S.carrier.δ_comp_σ_succ_apply (0 : Fin 2) _).trans
        ((congr_arg (S.carrier.σ 0) (fib0_p p a).symm).trans
          (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.σ (n :=
            0) 0).op) a.1).symm))
      with ⟨β, hβp, hβ0, hβ1⟩
    have hpcinv : p.hom.app (op ⦋1⦌) (X.carrier.δ 2 β) = S.carrier.σ 0 s₁ :=
      (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ (2 : Fin 3)).op) β).trans
        ((congr_arg (S.carrier.δ 2) hβp).trans
          ((sset_δ_σ_gt (Q := S.carrier) (1 : Fin 2) (0 : Fin 1) (by simp) _).trans
            (congr_arg (S.carrier.σ 0) (S.carrier.δ_comp_σ_succ_apply (0 : Fin 1) s₁))))
    let cinv : (Fib p s₁) _⦋1⦌ := ⟨X.carrier.δ 2 β, fib1_of_p p hpcinv⟩
    have hcis : (Fib p s₁).δ 1 cinv = a := Subtype.ext
      (((X.carrier.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) β).trans
        (congr_arg (X.carrier.δ 1) hβ1)).trans (X.carrier.δ_comp_σ_succ_apply (0 : Fin 1) a.1))
    have hcit : (Fib p s₁).δ 0 cinv = Cf.obj (Cg.obj a) := Subtype.ext
      (((X.carrier.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by simp) β).trans
        (congr_arg (X.carrier.δ 1) hβ0)).trans (congr_arg Subtype.val hcs))
    have hright : qHom cinv hcis hcit ≫ qHom c hcs hct = 𝟙 (qObj a) := by
      rw [← qHom_id a]
      exact qHom_comp_of_simplex hcis hcit hcs hct _ _ ⟨β, fib2_of_p p hβp⟩
        rfl (Subtype.ext hβ0) (Subtype.ext hβ1)
    rcases qcat_fill21 (X := Fib p s₁) c cinv (hct.trans hcis.symm) with ⟨γ, hγ2, hγ0⟩
    let d := (Fib p s₁).δ 1 γ
    have hds : (Fib p s₁).δ 1 d = Cf.obj (Cg.obj a) :=
      (((Fib p s₁).δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) γ).symm.trans
        (congr_arg ((Fib p s₁).δ 1) hγ2)).trans hcs
    have hdt : (Fib p s₁).δ 0 d = Cf.obj (Cg.obj a) :=
      (((Fib p s₁).δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by simp) γ).trans
        (congr_arg ((Fib p s₁).δ 0) hγ0)).trans hcit
    have hcd : qHom c hcs hct ≫ qHom cinv hcis hcit = qHom d hds hdt :=
      qHom_comp_of_simplex hcs hct hcis hcit hds hdt γ hγ2 hγ0 rfl
    have hcomp_c : qHom d hds hdt ≫ qHom c hcs hct = qHom c hcs hct := by
      rw [← hcd, Category.assoc, hright, Category.comp_id]
    rcases exists_simplex_of_qHom_comp hds hdt hcs hct hcs hct hcomp_c
      with ⟨β', hβ'2, hβ'0, hβ'1⟩
    have hpβ' : p.hom.app (op ⦋2⦌) β'.1 = S.carrier.σ 0 (S.carrier.σ 0 s₁) := fib2_p p β'
    have hpb1 : IsPbSq p (S.carrier.σ 0 s₁) c.1 c.1 (X.carrier.σ 0 a.1) d.1 :=
      ⟨c.1, X.carrier.σ 1 c.1, β'.1,
        (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.σ (n := 1) 1).op) c.1).trans
          (congr_arg (S.carrier.σ 1) hpc),
        X.carrier.δ_comp_σ_succ_apply (1 : Fin 2) c.1,
        (sset_δ_σ_le (Q := X.carrier) (0 : Fin 2) (0 : Fin 1) (by simp) c.1).trans
          (congr_arg (X.carrier.σ 0) (congr_arg Subtype.val hct)),
        X.carrier.δ_comp_σ_self_apply (1 : Fin 2) c.1,
        hpβ', congr_arg Subtype.val hβ'2, congr_arg Subtype.val hβ'0,
        congr_arg Subtype.val hβ'1⟩
    have hpb2 : IsPbSq p (S.carrier.σ 0 s₁) c.1 c.1 (X.carrier.σ 0 a.1)
        ((Fib p s₁).σ 0 (Cf.obj (Cg.obj a))).1 := by
      have hid := isPbSq_id p (S.carrier.σ 0 s₁) c.1 hpc
      rwa [show X.carrier.δ 0 c.1 = a.1 from congr_arg Subtype.val hct,
        show X.carrier.δ 1 c.1 = (Cf.obj (Cg.obj a)).1 from congr_arg Subtype.val hcs] at hid
    have hdeq := isPbSq_unique hp (S.carrier.σ 0 s₁)
      (S.carrier.δ_comp_σ_succ_apply (0 : Fin 1) s₁) c.1 c.1 (X.carrier.σ 0 a.1) hpc hcm
      d ((Fib p s₁).σ 0 (Cf.obj (Cg.obj a))) hds hdt
      ((Fib p s₁).δ_comp_σ_succ_apply (0 : Fin 1) _)
      ((Fib p s₁).δ_comp_σ_self_apply (0 : Fin 1) _) hpb1 hpb2
    have hdeq' : qHom d hds hdt = 𝟙 (qObj (Cf.obj (Cg.obj a))) :=
      hdeq.trans (qHom_id (Cf.obj (Cg.obj a)))
    exact ⟨⟨qHom cinv hcis hcit, hcd.trans hdeq', hright⟩⟩
  let ηHom : pbFunctor hp Cg ⋙ pbFunctor hp Cf ⟶ 𝟭 (QHo (Fib p s₁)) :=
    { app := fun a =>
        let ch := mkComp a.pt
        qHom ch.choose_spec.choose ch.choose_spec.choose_spec.choose
          ch.choose_spec.choose_spec.choose_spec.choose
      naturality := fun a a' f => by
        induction f using Quotient.ind with | _ e =>
        let ch := mkComp a.pt
        let ch' := mkComp a'.pt
        rcases ch.choose_spec.choose_spec.choose_spec.choose_spec with
          ⟨h1, h2, h3, h4, _⟩
        rcases ch'.choose_spec.choose_spec.choose_spec.choose_spec with
          ⟨h1', h2', h3', h4', _⟩
        exact comp_nat ch.choose _ _ _ h1 h2 h3 h4 ch'.choose _ _ _ h1' h2' h3' h4'
          e.edge e.src_eq e.tgt_eq }
  have _ : ∀ a : QHo (Fib p s₁), IsIso (ηHom.app a) := fun a => by
    let ch := mkComp a.pt
    exact comp_isIso a.pt _ _ _ ch.choose_spec.choose_spec.choose_spec.choose_spec.2.2.2.2
  have _ : IsIso ηHom := NatIso.isIso_of_isIso_app ηHom
  refine ⟨asIso ηHom, fun a μ hμp hμ2 hμ0 => ?_⟩
  have hpc : p.hom.app (op ⦋1⦌) (X.carrier.δ 1 μ) = S.carrier.σ 0 s₁ :=
    (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ (1 : Fin 3)).op) μ).trans
      ((congr_arg (S.carrier.δ 1) hμp).trans hσ1)
  let c : (Fib p s₁) _⦋1⦌ := ⟨X.carrier.δ 1 μ, fib1_of_p p hpc⟩
  have hcs : (Fib p s₁).δ 1 c = Cf.obj (Cg.obj a) := Subtype.ext
    (((X.carrier.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) μ).symm.trans
      (congr_arg (X.carrier.δ 1) hμ2)).trans (Cf.cart_src _))
  have hct : (Fib p s₁).δ 0 c = a := Subtype.ext
    (((X.carrier.δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by simp) μ).trans
      (congr_arg (X.carrier.δ 0) hμ0)).trans (Cg.cart_tgt a))
  refine ⟨c, hcs, hct, rfl, ?_⟩
  let ch := mkComp a
  rcases ch.choose_spec.choose_spec.choose_spec.choose_spec with ⟨h1, h2, h3, h4, _⟩
  have hn := comp_nat ch.choose ch.choose_spec.choose ch.choose_spec.choose_spec.choose
    ch.choose_spec.choose_spec.choose_spec.choose h1 h2 h3 h4 μ c hcs hct hμp hμ2 hμ0 rfl
    ((Fib p s₁).σ 0 a) ((Fib p s₁).δ_comp_σ_succ_apply (0 : Fin 1) a)
    ((Fib p s₁).δ_comp_σ_self_apply (0 : Fin 1) a)
  rw [qHom_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id] at hn
  exact ((Category.id_comp _).symm.trans (hn.trans (Category.comp_id _))).symm

lemma loop_left_inv {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    {s₁ s₂ : S.carrier _⦋0⦌} {fBar gBar : S.carrier _⦋1⦌}
    {hf1 : S.carrier.δ 1 fBar = s₁} {hf2 : S.carrier.δ 0 fBar = s₂}
    {hg1 : S.carrier.δ 1 gBar = s₂} {hg2 : S.carrier.δ 0 gBar = s₁}
    (Cf : CartChoice p fBar hf1 hf2) (Cg : CartChoice p gBar hg1 hg2)
    (σb : S.carrier _⦋2⦌) (hσ2 : S.carrier.δ 2 σb = fBar)
    (hσ0 : S.carrier.δ 0 σb = gBar) (hσ1 : S.carrier.δ 1 σb = S.carrier.σ 0 s₁)
    (x : (Fib p s₁) _⦋0⦌) (y : (Fib p s₂) _⦋0⦌)
    (fT gT : X.carrier _⦋1⦌) (σ₁ : X.carrier _⦋2⦌)
    (hpσ₁ : p.hom.app (op ⦋2⦌) σ₁ = σb)
    (hσ₁2 : X.carrier.δ 2 σ₁ = fT) (hσ₁0 : X.carrier.δ 0 σ₁ = gT)
    (hσ₁1 : X.carrier.δ 1 σ₁ = X.carrier.σ 0 x.1)
    (τf : X.carrier _⦋2⦌) (hpτf : p.hom.app (op ⦋2⦌) τf = S.carrier.σ 0 fBar)
    (hτf0 : X.carrier.δ 0 τf = Cf.cart y) (hτf1 : X.carrier.δ 1 τf = fT)
    (u : (Fib p s₁) _⦋1⦌) (hus : (Fib p s₁).δ 1 u = x) (hut : (Fib p s₁).δ 0 u = Cf.obj y)
    (hu_eq : u.1 = X.carrier.δ 2 τf)
    (τg : X.carrier _⦋2⦌) (hpτg : p.hom.app (op ⦋2⦌) τg = S.carrier.σ 0 gBar)
    (hτg0 : X.carrier.δ 0 τg = Cg.cart x) (hτg1 : X.carrier.δ 1 τg = gT)
    (v : (Fib p s₂) _⦋1⦌) (hvs : (Fib p s₂).δ 1 v = y) (hvt : (Fib p s₂).δ 0 v = Cg.obj x)
    (hv_eq : v.1 = X.carrier.δ 2 τg)
    {η : (have _ := p_fib_qcat hp s₁; have _ := p_fib_qcat hp s₂;
      pbFunctor hp Cg ⋙ pbFunctor hp Cf ≅ 𝟭 (QHo (Fib p s₁)))}
    (hη : ∀ (a : (Fib p s₁) _⦋0⦌) (μ : X.carrier _⦋2⦌),
      p.hom.app (op ⦋2⦌) μ = σb →
      X.carrier.δ 2 μ = Cf.cart (Cg.obj a) →
      X.carrier.δ 0 μ = Cg.cart a →
      have _ := p_fib_qcat hp s₁
      ∃ (c : (Fib p s₁) _⦋1⦌) (hcs : (Fib p s₁).δ 1 c = Cf.obj (Cg.obj a))
        (hct : (Fib p s₁).δ 0 c = a),
        c.1 = X.carrier.δ 1 μ ∧ η.hom.app (qObj a) = qHom c hcs hct) :
    have _ : Quasicategory (Fib p s₁) := p_fib_qcat hp s₁
    have _ : Quasicategory (Fib p s₂) := p_fib_qcat hp s₂
    qHom u hus hut ≫ (pbFunctor hp Cf).map (qHom v hvs hvt) ≫ η.hom.app (qObj x) =
      𝟙 (qObj x) := by
  have _ : Quasicategory (Fib p s₁) := p_fib_qcat hp s₁
  have _ : Quasicategory (Fib p s₂) := p_fib_qcat hp s₂
  rcases isPbSq_exists hp fBar hf1 hf2 (Cf.cart y) (Cf.cart (Cg.obj x))
    (Cf.cart_p y) (Cf.cart_p _) (Cf.cart_marked _) v
    ((congr_arg Subtype.val hvs).trans (Cf.cart_tgt y).symm)
    ((congr_arg Subtype.val hvt).trans (Cf.cart_tgt _).symm)
    with ⟨v₁, hv1s, hv1t, ⟨hv, αv, βv, hαvp, hαv2, hαv0, hαv1, hβvp, hβv2, hβv0, hβv1⟩⟩
  have hv1s' : (Fib p s₁).δ 1 v₁ = Cf.obj y := Subtype.ext (hv1s.trans (Cf.cart_src y))
  have hv1t' : (Fib p s₁).δ 0 v₁ = Cf.obj (Cg.obj x) := Subtype.ext (hv1t.trans (Cf.cart_src _))
  have hmv := pbFunctor_map_spec hp Cf v hvs hvt v₁ hv1s' hv1t'
    ⟨hv, αv, βv, hαvp, hαv2, hαv0, hαv1, hβvp, hβv2, hβv0, hβv1⟩
  change qHom u hus hut ≫ ((pbFunctor hp Cf).map (qHom v hvs hvt) ≫ η.hom.app (qObj x)) = _
  refine (congr_arg (fun k => qHom u hus hut ≫ (k ≫ η.hom.app (qObj x))) hmv).trans ?_
  rcases p_lift21 hp (Cf.cart (Cg.obj x)) (Cg.cart x)
    ((Cf.cart_tgt _).trans (Cg.cart_src x).symm) σb
    (hσ2.trans (Cf.cart_p _).symm) (hσ0.trans (Cg.cart_p x).symm)
    with ⟨μ, hμp, hμ2, hμ0⟩
  rcases hη x μ hμp hμ2 hμ0 with ⟨c₁, hc1s, hc1t, hc1μ, hηeq⟩
  rw [hηeq]
  rcases qcat_fill21 (X := Fib p s₁) v₁ c₁ (hv1t'.trans hc1s.symm) with ⟨ξ, hξ2, hξ0⟩
  let w := (Fib p s₁).δ 1 ξ
  have hws : (Fib p s₁).δ 1 w = Cf.obj y :=
    (((Fib p s₁).δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) ξ).symm.trans
      (congr_arg ((Fib p s₁).δ 1) hξ2)).trans hv1s'
  have hwt : (Fib p s₁).δ 0 w = x :=
    (((Fib p s₁).δ_comp_δ_apply (n := 0) (i := 0) (j := 0) (by simp) ξ).trans
      (congr_arg ((Fib p s₁).δ 0) hξ0)).trans hc1t
  refine (congr_arg (qHom u hus hut ≫ ·)
    (qHom_comp_of_simplex hv1s' hv1t' hc1s hc1t hws hwt ξ hξ2 hξ0 rfl)).trans ?_
  have hpξ : p.hom.app (op ⦋2⦌) ξ.1 = S.carrier.σ 0 (S.carrier.σ 0 s₁) := fib2_p p ξ
  rcases p_lift31 hp μ ξ.1 βv
    ((congr_arg Subtype.val hξ0).trans hc1μ)
    (hβv0.trans hμ2.symm)
    (hβv2.trans (congr_arg Subtype.val hξ2).symm)
    (S.carrier.σ 0 σb)
    ((S.carrier.δ_comp_σ_self_apply (0 : Fin 3) σb).trans hμp.symm)
    ((sset_δ_σ_gt (Q := S.carrier) (1 : Fin 3) (0 : Fin 2) (by simp) σb).trans
      ((congr_arg (S.carrier.σ 0) hσ1).trans hpξ.symm))
    ((sset_δ_σ_gt (Q := S.carrier) (2 : Fin 3) (0 : Fin 2) (by simp) σb).trans
      ((congr_arg (S.carrier.σ 0) hσ2).trans hβvp.symm))
    with ⟨ρ₁, hρ1p, hρ12, hρ10, hρ11⟩
  have hρ1p' : p.hom.app (op ⦋2⦌) ρ₁ = σb :=
    hρ1p.trans (S.carrier.δ_comp_σ_succ_apply (0 : Fin 3) σb)
  rcases p_lift32 hp τg ρ₁ αv
    (hρ10.trans (hμ0.trans hτg0.symm))
    (hαv0.trans hv_eq)
    (hαv1.trans (hρ12.trans hβv1).symm)
    (S.carrier.σ 1 σb)
    ((sset_δ_σ_le (Q := S.carrier) (0 : Fin 3) (0 : Fin 2) (by simp) σb).trans
      ((congr_arg (S.carrier.σ 0) hσ0).trans hpτg.symm))
    ((S.carrier.δ_comp_σ_self_apply (1 : Fin 3) σb).trans hρ1p'.symm)
    ((sset_δ_σ_gt (Q := S.carrier) (2 : Fin 3) (1 : Fin 2) (by simp) σb).trans
      ((congr_arg (S.carrier.σ 1) hσ2).trans hαvp.symm))
    with ⟨ρ₂, hρ2p, hρ22, hρ20, hρ21⟩
  have hρ2p' : p.hom.app (op ⦋2⦌) ρ₂ = σb :=
    hρ2p.trans (S.carrier.δ_comp_σ_succ_apply (1 : Fin 3) σb)
  rcases p_lift32 hp ρ₂ σ₁ τf
    (hσ₁0.trans (hρ20.trans hτg1).symm)
    (hτf0.trans (hρ22.trans hαv2).symm)
    (hτf1.trans hσ₁2.symm)
    (S.carrier.σ 0 σb)
    ((S.carrier.δ_comp_σ_self_apply (0 : Fin 3) σb).trans hρ2p'.symm)
    ((S.carrier.δ_comp_σ_succ_apply (0 : Fin 3) σb).trans hpσ₁.symm)
    ((sset_δ_σ_gt (Q := S.carrier) (2 : Fin 3) (0 : Fin 2) (by simp) σb).trans
      ((congr_arg (S.carrier.σ 0) hσ2).trans hpτf.symm))
    with ⟨ρ₃, hρ3p, hρ32, hρ30, hρ31⟩
  have hρ3_fib : p.hom.app (op ⦋2⦌) ρ₃ = S.carrier.σ 0 (S.carrier.σ 0 s₁) :=
    hρ3p.trans
      ((sset_δ_σ_gt (Q := S.carrier) (1 : Fin 3) (0 : Fin 2) (by simp) σb).trans
        (congr_arg (S.carrier.σ 0) hσ1))
  rw [← qHom_id x]
  exact qHom_comp_of_simplex hus hut hws hwt _ _ ⟨ρ₃, fib2_of_p p hρ3_fib⟩
    (Subtype.ext (hρ32.trans hu_eq.symm))
    (Subtype.ext (hρ30.trans (hρ21.trans hρ11)))
    (Subtype.ext (hρ31.trans hσ₁1))

lemma kF_marked_of_rlp {X S : MarkedSSet.{u}} {p : X ⟶ S} (hp : redGen.{u}.rlp p)
    (ψ : twoSimplexEquiv.{u} ⟶ X.carrier)
    (hfBar : p.hom.app (op ⦋1⦌) (ψ.app (op ⦋1⦌) kF.{u}) ∈ S.marked)
    (hgBar : p.hom.app (op ⦋1⦌) (ψ.app (op ⦋1⦌) kG.{u}) ∈ S.marked) :
    ψ.app (op ⦋1⦌) kF.{u} ∈ X.marked := by
  have hk1 : twoSimplexEquiv.{u}.δ 2 kSigma1.{u} = kF.{u} := by
    apply ULift.ext; apply Subtype.ext; funext i; fin_cases i <;> rfl
  have hk11 : twoSimplexEquiv.{u}.δ 1 kSigma1.{u} = twoSimplexEquiv.{u}.σ 0 kV0.{u} := by
    apply ULift.ext; apply Subtype.ext; funext i; fin_cases i <;> rfl
  have hk10 : twoSimplexEquiv.{u}.δ 0 kSigma1.{u} = kG.{u} := by
    apply ULift.ext; apply Subtype.ext; funext i; fin_cases i <;> rfl
  have hk22 : twoSimplexEquiv.{u}.δ 2 kSigma2.{u} = kG.{u} := by
    apply ULift.ext; apply Subtype.ext; funext i; fin_cases i <;> rfl
  have hk21 : twoSimplexEquiv.{u}.δ 1 kSigma2.{u} = twoSimplexEquiv.{u}.σ 0 kV1.{u} := by
    apply ULift.ext; apply Subtype.ext; funext i; fin_cases i <;> rfl
  have hk20 : twoSimplexEquiv.{u}.δ 0 kSigma2.{u} = kF.{u} := by
    apply ULift.ext; apply Subtype.ext; funext i; fin_cases i <;> rfl
  have hkf1 : twoSimplexEquiv.{u}.δ 1 kF.{u} = kV0.{u} := by
    apply ULift.ext; apply Subtype.ext; funext i; fin_cases i; rfl
  have hkf0 : twoSimplexEquiv.{u}.δ 0 kF.{u} = kV1.{u} := by
    apply ULift.ext; apply Subtype.ext; funext i; fin_cases i; rfl
  have hkg1 : twoSimplexEquiv.{u}.δ 1 kG.{u} = kV1.{u} := by
    apply ULift.ext; apply Subtype.ext; funext i; fin_cases i; rfl
  have hkg0 : twoSimplexEquiv.{u}.δ 0 kG.{u} = kV0.{u} := by
    apply ULift.ext; apply Subtype.ext; funext i; fin_cases i; rfl
  let x₀ := ψ.app (op ⦋0⦌) kV0.{u}
  let y₀ := ψ.app (op ⦋0⦌) kV1.{u}
  let fT := ψ.app (op ⦋1⦌) kF.{u}
  let gT := ψ.app (op ⦋1⦌) kG.{u}
  let σ₁ := ψ.app (op ⦋2⦌) kSigma1.{u}
  let σ₂ := ψ.app (op ⦋2⦌) kSigma2.{u}
  let s₁ := p.hom.app (op ⦋0⦌) x₀
  let s₂ := p.hom.app (op ⦋0⦌) y₀
  let fBar := p.hom.app (op ⦋1⦌) fT
  let gBar := p.hom.app (op ⦋1⦌) gT
  let σb₁ := p.hom.app (op ⦋2⦌) σ₁
  let σb₂ := p.hom.app (op ⦋2⦌) σ₂
  have map_δ : ∀ {m : ℕ} (G : twoSimplexEquiv.{u} ⟶ X.carrier) (j : Fin (m + 2))
      (z : twoSimplexEquiv.{u} _⦋m + 1⦌),
      X.carrier.δ j (G.app (op ⦋m + 1⦌) z) = G.app (op ⦋m⦌) (twoSimplexEquiv.{u}.δ j z) :=
    fun G j z => (ConcreteCategory.congr_hom (G.naturality (SimplexCategory.δ j).op) z).symm
  have map_σ0 : ∀ (G : twoSimplexEquiv.{u} ⟶ X.carrier) (z : twoSimplexEquiv.{u} _⦋0⦌),
      X.carrier.σ 0 (G.app (op ⦋0⦌) z) = G.app (op ⦋1⦌) (twoSimplexEquiv.{u}.σ 0 z) :=
    fun G z => (ConcreteCategory.congr_hom (G.naturality (SimplexCategory.σ (n := 0) 0).op) z).symm
  have p_δ : ∀ {m : ℕ} (j : Fin (m + 2)) (z : X.carrier _⦋m + 1⦌),
      S.carrier.δ j (p.hom.app (op ⦋m + 1⦌) z) = p.hom.app (op ⦋m⦌) (X.carrier.δ j z) :=
    fun j z => (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.δ j).op) z).symm
  have p_σ0 : ∀ (z : X.carrier _⦋0⦌),
      S.carrier.σ 0 (p.hom.app (op ⦋0⦌) z) = p.hom.app (op ⦋1⦌) (X.carrier.σ 0 z) :=
    fun z => (ConcreteCategory.congr_hom (p.hom.naturality (SimplexCategory.σ (n :=
      0) 0).op) z).symm
  have hfT1 : X.carrier.δ 1 fT = x₀ := (map_δ ψ 1 kF).trans (congr_arg _ hkf1)
  have hfT0 : X.carrier.δ 0 fT = y₀ := (map_δ ψ 0 kF).trans (congr_arg _ hkf0)
  have hgT1 : X.carrier.δ 1 gT = y₀ := (map_δ ψ 1 kG).trans (congr_arg _ hkg1)
  have hgT0 : X.carrier.δ 0 gT = x₀ := (map_δ ψ 0 kG).trans (congr_arg _ hkg0)
  have hσ₁2 : X.carrier.δ 2 σ₁ = fT := (map_δ ψ 2 kSigma1).trans (congr_arg _ hk1)
  have hσ₁1 : X.carrier.δ 1 σ₁ = X.carrier.σ 0 x₀ :=
    ((map_δ ψ 1 kSigma1).trans (congr_arg _ hk11)).trans (map_σ0 ψ kV0).symm
  have hσ₁0 : X.carrier.δ 0 σ₁ = gT := (map_δ ψ 0 kSigma1).trans (congr_arg _ hk10)
  have hσ₂2 : X.carrier.δ 2 σ₂ = gT := (map_δ ψ 2 kSigma2).trans (congr_arg _ hk22)
  have hσ₂1 : X.carrier.δ 1 σ₂ = X.carrier.σ 0 y₀ :=
    ((map_δ ψ 1 kSigma2).trans (congr_arg _ hk21)).trans (map_σ0 ψ kV1).symm
  have hσ₂0 : X.carrier.δ 0 σ₂ = fT := (map_δ ψ 0 kSigma2).trans (congr_arg _ hk20)
  have hf1 : S.carrier.δ 1 fBar = s₁ := (p_δ 1 fT).trans (congr_arg _ hfT1)
  have hf2 : S.carrier.δ 0 fBar = s₂ := (p_δ 0 fT).trans (congr_arg _ hfT0)
  have hg1 : S.carrier.δ 1 gBar = s₂ := (p_δ 1 gT).trans (congr_arg _ hgT1)
  have hg2 : S.carrier.δ 0 gBar = s₁ := (p_δ 0 gT).trans (congr_arg _ hgT0)
  have hσb₁2 : S.carrier.δ 2 σb₁ = fBar := (p_δ 2 σ₁).trans (congr_arg _ hσ₁2)
  have hσb₁0 : S.carrier.δ 0 σb₁ = gBar := (p_δ 0 σ₁).trans (congr_arg _ hσ₁0)
  have hσb₁1 : S.carrier.δ 1 σb₁ = S.carrier.σ 0 s₁ :=
    ((p_δ 1 σ₁).trans (congr_arg _ hσ₁1)).trans (p_σ0 x₀).symm
  have hσb₂2 : S.carrier.δ 2 σb₂ = gBar := (p_δ 2 σ₂).trans (congr_arg _ hσ₂2)
  have hσb₂0 : S.carrier.δ 0 σb₂ = fBar := (p_δ 0 σ₂).trans (congr_arg _ hσ₂0)
  have hσb₂1 : S.carrier.δ 1 σb₂ = S.carrier.σ 0 s₂ :=
    ((p_δ 1 σ₂).trans (congr_arg _ hσ₂1)).trans (p_σ0 y₀).symm
  let Cf := mkCartChoice hp fBar hfBar hf1 hf2
  let Cg := mkCartChoice hp gBar hgBar hg1 hg2
  let x : (Fib p s₁) _⦋0⦌ := fibMk0 p x₀ rfl
  let y : (Fib p s₂) _⦋0⦌ := fibMk0 p y₀ rfl
  have _ : Quasicategory (Fib p s₁) := p_fib_qcat hp s₁
  have _ : Quasicategory (Fib p s₂) := p_fib_qcat hp s₂
  rcases p_div2 hp (Cf.cart y) fT (Cf.cart_marked y) (hfT0.trans (Cf.cart_tgt y).symm)
    (S.carrier.σ 0 fBar)
    ((S.carrier.δ_comp_σ_self_apply (0 : Fin 2) fBar).trans (Cf.cart_p y).symm)
    (S.carrier.δ_comp_σ_succ_apply (0 : Fin 2) fBar)
    with ⟨τf, hpτf, hτf0, hτf1⟩
  have hpu : p.hom.app (op ⦋1⦌) (X.carrier.δ 2 τf) = S.carrier.σ 0 s₁ :=
    (p_δ 2 τf).symm.trans
      ((congr_arg (S.carrier.δ 2) hpτf).trans
        ((sset_δ_σ_gt (Q := S.carrier) (1 : Fin 2) (0 : Fin 1) (by simp) fBar).trans
          (congr_arg (S.carrier.σ 0) hf1)))
  let u : (Fib p s₁) _⦋1⦌ := ⟨X.carrier.δ 2 τf, fib1_of_p p hpu⟩
  have hus : (Fib p s₁).δ 1 u = x := Subtype.ext
    (((X.carrier.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) τf).trans
      (congr_arg (X.carrier.δ 1) hτf1)).trans hfT1)
  have hut : (Fib p s₁).δ 0 u = Cf.obj y := Subtype.ext
    (((X.carrier.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by simp) τf).trans
      (congr_arg (X.carrier.δ 1) hτf0)).trans (Cf.cart_src y))
  rcases p_div2 hp (Cg.cart x) gT (Cg.cart_marked x) (hgT0.trans (Cg.cart_tgt x).symm)
    (S.carrier.σ 0 gBar)
    ((S.carrier.δ_comp_σ_self_apply (0 : Fin 2) gBar).trans (Cg.cart_p x).symm)
    (S.carrier.δ_comp_σ_succ_apply (0 : Fin 2) gBar)
    with ⟨τg, hpτg, hτg0, hτg1⟩
  have hpv : p.hom.app (op ⦋1⦌) (X.carrier.δ 2 τg) = S.carrier.σ 0 s₂ :=
    (p_δ 2 τg).symm.trans
      ((congr_arg (S.carrier.δ 2) hpτg).trans
        ((sset_δ_σ_gt (Q := S.carrier) (1 : Fin 2) (0 : Fin 1) (by simp) gBar).trans
          (congr_arg (S.carrier.σ 0) hg1)))
  let v : (Fib p s₂) _⦋1⦌ := ⟨X.carrier.δ 2 τg, fib1_of_p p hpv⟩
  have hvs : (Fib p s₂).δ 1 v = y := Subtype.ext
    (((X.carrier.δ_comp_δ_apply (n := 0) (i := 1) (j := 1) (by simp) τg).trans
      (congr_arg (X.carrier.δ 1) hτg1)).trans hgT1)
  have hvt : (Fib p s₂).δ 0 v = Cg.obj x := Subtype.ext
    (((X.carrier.δ_comp_δ_apply (n := 0) (i := 0) (j := 1) (by simp) τg).trans
      (congr_arg (X.carrier.δ 1) hτg0)).trans (Cg.cart_src x))
  rcases pbLoopNatIso hp Cf Cg σb₁ hσb₁2 hσb₁0 hσb₁1 with ⟨η₁, hη₁⟩
  rcases pbLoopNatIso hp Cg Cf σb₂ hσb₂2 hσb₂0 hσb₂1 with ⟨η₂, hη₂⟩
  have hloop1 := loop_left_inv hp Cf Cg σb₁ hσb₁2 hσb₁0 hσb₁1 x y fT gT σ₁ rfl hσ₁2 hσ₁0 hσ₁1
    τf hpτf hτf0 hτf1 u hus hut rfl τg hpτg hτg0 hτg1 v hvs hvt rfl hη₁
  have hloop2 := loop_left_inv hp Cg Cf σb₂ hσb₂2 hσb₂0 hσb₂1 y x gT fT σ₂ rfl hσ₂2 hσ₂0 hσ₂1
    τg hpτg hτg0 hτg1 v hvs hvt rfl τf hpτf hτf0 hτf1 u hus hut rfl hη₂
  let U := qHom u hus hut
  let V := qHom v hvs hvt
  let Ff : QHo (Fib p s₂) ⥤ QHo (Fib p s₁) := pbFunctor hp Cf
  let Fg : QHo (Fib p s₁) ⥤ QHo (Fib p s₂) := pbFunctor hp Cg
  let W : qObj (Cf.obj y) ⟶ qObj x := Ff.map V ≫ η₁.hom.app (qObj x)
  have hUW : U ≫ W = 𝟙 (qObj x) := hloop1
  have hVgu : V ≫ Fg.map U = η₂.inv.app (qObj y) := by
    have h0 : (V ≫ Fg.map U ≫ η₂.hom.app (qObj y)) ≫ η₂.inv.app (qObj y) =
        𝟙 (qObj y) ≫ η₂.inv.app (qObj y) := congr_arg (· ≫ η₂.inv.app (qObj y)) hloop2
    have h1 : (V ≫ Fg.map U) ≫ (η₂.hom.app (qObj y) ≫ η₂.inv.app (qObj y)) =
        η₂.inv.app (qObj y) := by
      calc (V ≫ Fg.map U) ≫ (η₂.hom.app (qObj y) ≫ η₂.inv.app (qObj y))
          = V ≫ (Fg.map U ≫ (η₂.hom.app (qObj y) ≫ η₂.inv.app (qObj y))) :=
            Category.assoc _ _ _
        _ = V ≫ ((Fg.map U ≫ η₂.hom.app (qObj y)) ≫ η₂.inv.app (qObj y)) :=
            congr_arg (V ≫ ·) (Category.assoc _ _ _).symm
        _ = (V ≫ Fg.map U ≫ η₂.hom.app (qObj y)) ≫ η₂.inv.app (qObj y) :=
            (Category.assoc _ _ _).symm
        _ = 𝟙 (qObj y) ≫ η₂.inv.app (qObj y) := h0
        _ = η₂.inv.app (qObj y) := Category.id_comp _
    have h2 : η₂.hom.app (qObj y) ≫ η₂.inv.app (qObj y) = 𝟙 (Fg.obj (Ff.obj (qObj y))) :=
      η₂.hom_inv_id_app (qObj y)
    exact (Category.comp_id (V ≫ Fg.map U)).symm.trans
      ((congr_arg ((V ≫ Fg.map U) ≫ ·) h2.symm).trans h1)
  have hWU : W ≫ U = Ff.map (η₂.inv.app (qObj y)) ≫ η₁.hom.app (qObj (Cf.obj y)) := by
    have hnat : η₁.hom.app (qObj x) ≫ U =
        Ff.map (Fg.map U) ≫ η₁.hom.app (qObj (Cf.obj y)) :=
      (η₁.hom.naturality U).symm
    exact (Category.assoc (Ff.map V) (η₁.hom.app (qObj x)) U).trans
      ((congr_arg (Ff.map V ≫ ·) hnat).trans
        ((Category.assoc (Ff.map V) (Ff.map (Fg.map U))
            (η₁.hom.app (qObj (Cf.obj y)))).symm.trans
          (congr_arg (· ≫ η₁.hom.app (qObj (Cf.obj y)))
            ((Ff.map_comp V (Fg.map U)).symm.trans (congr_arg Ff.map hVgu)))))
  have hiso : IsIso (Ff.map (η₂.inv.app (qObj y)) ≫ η₁.hom.app (qObj (Cf.obj y))) := by
    let g1 : qObj (Cf.obj y) ⟶ Ff.obj (Fg.obj (qObj (Cf.obj y))) := Ff.map (η₂.inv.app (qObj y))
    let g2 : Ff.obj (Fg.obj (qObj (Cf.obj y))) ⟶ qObj (Cf.obj y) := η₁.hom.app (qObj (Cf.obj y))
    let h1 : Ff.obj (Fg.obj (qObj (Cf.obj y))) ⟶ qObj (Cf.obj y) := Ff.map (η₂.hom.app (qObj y))
    let h2 : qObj (Cf.obj y) ⟶ Ff.obj (Fg.obj (qObj (Cf.obj y))) := η₁.inv.app (qObj (Cf.obj y))
    have hg2h2 : g2 ≫ h2 = 𝟙 _ := η₁.hom_inv_id_app (qObj (Cf.obj y))
    have hh2g2 : h2 ≫ g2 = 𝟙 _ := η₁.inv_hom_id_app (qObj (Cf.obj y))
    have hg1h1 : g1 ≫ h1 = 𝟙 _ :=
      (Ff.map_comp _ _).symm.trans
        ((congr_arg Ff.map (η₂.inv_hom_id_app (qObj y))).trans (Ff.map_id _))
    have hh1g1 : h1 ≫ g1 = 𝟙 _ :=
      (Ff.map_comp _ _).symm.trans
        ((congr_arg Ff.map (η₂.hom_inv_id_app (qObj y))).trans (Ff.map_id _))
    exact ⟨⟨h2 ≫ h1,
      (Category.assoc g1 g2 (h2 ≫ h1)).trans
        ((congr_arg (g1 ≫ ·) ((Category.assoc g2 h2 h1).symm.trans
          ((congr_arg (· ≫ h1) hg2h2).trans (Category.id_comp h1)))).trans hg1h1),
      (Category.assoc h2 h1 (g1 ≫ g2)).trans
        ((congr_arg (h2 ≫ ·) ((Category.assoc h1 g1 g2).symm.trans
          ((congr_arg (· ≫ g2) hh1g1).trans (Category.id_comp g2)))).trans hh2g2)⟩⟩
  have _ : IsIso (W ≫ U) := hWU.symm ▸ hiso
  let Uinv : qObj (Cf.obj y) ⟶ qObj x := inv (W ≫ U) ≫ W
  have hleft : Uinv ≫ U = 𝟙 (qObj (Cf.obj y)) :=
    (Category.assoc (inv (W ≫ U)) W U).trans (IsIso.inv_hom_id (W ≫ U))
  have hUinvW : Uinv = W :=
    (Category.comp_id Uinv).symm.trans
      ((congr_arg (Uinv ≫ ·) hUW.symm).trans
        ((Category.assoc Uinv U W).symm.trans
          ((congr_arg (· ≫ W) hleft).trans (Category.id_comp W))))
  have hU_iso : IsIso U := ⟨⟨W, hUW, hUinvW ▸ hleft⟩⟩
  have hu_marked : u.1 ∈ X.marked :=
    p_fib_iso_marked hp s₁ u ((hasTwoSidedInv_iff_isIso u hus hut).mpr hU_iso)
  have h1b : S.carrier.δ 1 (p.hom.app (op ⦋2⦌) τf) ∈ S.marked := by
    have heq : S.carrier.δ 1 (p.hom.app (op ⦋2⦌) τf) = fBar :=
      (congr_arg (S.carrier.δ 1) hpτf).trans
        (S.carrier.δ_comp_σ_succ_apply (0 : Fin 2) fBar)
    exact heq.symm ▸ hfBar
  have hfT_marked : X.carrier.δ 1 τf ∈ X.marked :=
    p_comp_marked hp τf hu_marked (hτf0.symm ▸ Cf.cart_marked y) h1b
  rwa [hτf1] at hfT_marked

lemma flatToSharp_twoSimplexEquiv_llp :
    redGen.{u}.rlp.llp (flatToSharp twoSimplexEquiv.{u}) := by
  intro X S p hp
  refine ⟨fun {topM botM} hsq => ?_⟩
  have hcomm : topM.hom ≫ p.hom = botM.hom :=
    (congr_arg MarkedHom.hom hsq.w).trans (Category.id_comp botM.hom)
  have hfBar : p.hom.app (op ⦋1⦌) (topM.hom.app (op ⦋1⦌) kF.{u}) ∈ S.marked := by
    change (topM.hom ≫ p.hom).app (op ⦋1⦌) kF.{u} ∈ S.marked
    rw [hcomm]; exact botM.map_marked (Set.mem_univ _)
  have hgBar : p.hom.app (op ⦋1⦌) (topM.hom.app (op ⦋1⦌) kG.{u}) ∈ S.marked := by
    change (topM.hom ≫ p.hom).app (op ⦋1⦌) kG.{u} ∈ S.marked
    rw [hcomm]; exact botM.map_marked (Set.mem_univ _)
  have hfM : topM.hom.app (op ⦋1⦌) kF.{u} ∈ X.marked :=
    kF_marked_of_rlp hp topM.hom hfBar hgBar
  have hgM : topM.hom.app (op ⦋1⦌) kG.{u} ∈ X.marked := by
    have hswF : (kSwap.{u} ≫ topM.hom).app (op ⦋1⦌) kF.{u} = topM.hom.app (op ⦋1⦌) kG.{u} :=
      congr_arg (topM.hom.app (op ⦋1⦌)) kSwap_kF.{u}
    have hswG : (kSwap.{u} ≫ topM.hom).app (op ⦋1⦌) kG.{u} = topM.hom.app (op ⦋1⦌) kF.{u} := by
      have : kSwap.{u}.app (op ⦋1⦌) kG.{u} = kF.{u} := by
        apply ULift.ext; apply Subtype.ext; funext i; fin_cases i <;> rfl
      exact congr_arg (topM.hom.app (op ⦋1⦌)) this
    have := kF_marked_of_rlp hp (kSwap.{u} ≫ topM.hom) (hswF.symm ▸ hgBar) (hswG.symm ▸ hfBar)
    rwa [hswF] at this
  let liftM : sharp twoSimplexEquiv.{u} ⟶ X :=
    { hom := topM.hom
      map_marked := fun e _ => by
        rcases kEdges.{u} e with rfl | rfl | rfl | rfl
        · exact topM.map_marked ⟨kV0.{u}, rfl⟩
        · exact topM.map_marked ⟨kV1.{u}, rfl⟩
        · exact hfM
        · exact hgM }
  exact ⟨⟨{ l := liftM
            fac_left := markedHom_ext (Category.id_comp topM.hom)
            fac_right := markedHom_ext hcomm }⟩⟩

lemma single_le_isMarkedAnodyne : IsMarkedAnodyneSingle.{u} ≤ IsMarkedAnodyne.{u} := by
  have hK : IsMarkedAnodyne.{u} (flatToSharp twoSimplexEquiv.{u}) :=
    redGen_llp_rlp_le_isMarkedAnodyne _ flatToSharp_twoSimplexEquiv_llp
  refine le_sInf ?_
  rintro W ⟨hW, hgen⟩
  have : W.RespectsIso := isWeaklySaturated_respectsIso hW
  have hle : IsMarkedAnodyne.{u} ≤ W := sInf_le ⟨hW, hgen⟩
  refine sInf_le ⟨hW, ?_⟩
  rintro A B g (hg | hg | hg | hmk)
  · exact hgen g (Or.inl hg)
  · exact hgen g (Or.inr (Or.inl hg))
  · exact hgen g (Or.inr (Or.inr (Or.inl hg)))
  · exact (W.arrow_mk_iso_iff (eqToIso hmk)).mpr (hle _ hK)

end MarkedFibrationPullback

end OMA.Mo220084

theorem OMA.solution : type_of% @OMA.S_mo_220084.main :=
  le_antisymm OMA.Mo220084.isMarkedAnodyne_le_single.{_}
    OMA.Mo220084.single_le_isMarkedAnodyne.{_}
