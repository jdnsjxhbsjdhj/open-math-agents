import OMAStatements.S_mo_377136
import Mathlib.Init

open OMA.S_mo_377136

/-! ## Helper Lemmas for 2-Categories, 2-Functors, and Casts -/

private theorem twoFunctor_ext {C D : TwoCat} {F G : TwoFunctor C D}
    (hobj : ∀ X, F.obj X = G.obj X)
    (hmap1 : ∀ {X Y} (f : C.Hom X Y), homCast (hobj X) (hobj Y) (F.map1 f) = G.map1 f)
    (hmap2 : ∀ {X Y} {f g : C.Hom X Y} (α : C.TwoCell f g),
      twoCellCast (hobj X) (hobj Y) (hmap1 f) (hmap1 g) (F.map2 α) = G.map2 α) :
    F = G := by
  cases F with
  | mk Fo Fm1 Fm1i Fm1c Fm2 Fm2i Fm2v Fm2h =>
    cases G with
    | mk Go Gm1 Gm1i Gm1c Gm2 Gm2i Gm2v Gm2h =>
      have hobj' : Fo = Go := funext hobj
      subst hobj'
      have hmap1' : @Fm1 = @Gm1 := by
        funext X Y f
        exact hmap1 f
      subst hmap1'
      have hmap2' : @Fm2 = @Gm2 := by
        funext X Y f g α
        exact hmap2 α
      subst hmap2'
      rfl

private theorem twoFunctor_eq_obj {C D : TwoCat} {F G : TwoFunctor C D} (h : F = G) (X : C.Obj) :
    F.obj X = G.obj X :=
  congrFun (congrArg TwoFunctor.obj h) X

private theorem twoFunctor_eq_map1 {C D : TwoCat} {F G : TwoFunctor C D} (h : F = G)
    {X Y : C.Obj} (f : C.Hom X Y) :
    homCast (twoFunctor_eq_obj h X) (twoFunctor_eq_obj h Y) (F.map1 f) = G.map1 f := by
  subst h; rfl

private theorem twoFunctor_eq_map2 {C D : TwoCat} {F G : TwoFunctor C D} (h : F = G)
    {X Y : C.Obj} {f g : C.Hom X Y} (α : C.TwoCell f g) :
    twoCellCast (twoFunctor_eq_obj h X) (twoFunctor_eq_obj h Y)
      (twoFunctor_eq_map1 h f) (twoFunctor_eq_map1 h g) (F.map2 α) = G.map2 α := by
  subst h; rfl

private theorem homCast_trans {C : TwoCat} {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (hX1 : X₁ = X₂) (hX2 : X₂ = X₃) (hY1 : Y₁ = Y₂) (hY2 : Y₂ = Y₃)
    (f : C.Hom X₁ Y₁) :
    homCast hX2 hY2 (homCast hX1 hY1 f) = homCast (hX1.trans hX2) (hY1.trans hY2) f := by
  subst hX1; subst hX2; subst hY1; subst hY2; rfl

private theorem homCast_symm_eq {C : TwoCat} {X₁ X₂ Y₁ Y₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (f : C.Hom X₁ Y₁) (g : C.Hom X₂ Y₂) :
    homCast hX hY f = g → homCast hX.symm hY.symm g = f := by
  subst hX; subst hY; intro h; exact h.symm

private theorem twoCellCast_trans {C : TwoCat} {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    {f₁ g₁ : C.Hom X₁ Y₁} {f₂ g₂ : C.Hom X₂ Y₂} {f₃ g₃ : C.Hom X₃ Y₃}
    (hX1 : X₁ = X₂) (hX2 : X₂ = X₃) (hY1 : Y₁ = Y₂) (hY2 : Y₂ = Y₃)
    (hf1 : homCast hX1 hY1 f₁ = f₂) (hg1 : homCast hX1 hY1 g₁ = g₂)
    (hf2 : homCast hX2 hY2 f₂ = f₃) (hg2 : homCast hX2 hY2 g₂ = g₃)
    (hf12 : homCast (hX1.trans hX2) (hY1.trans hY2) f₁ = f₃)
    (hg12 : homCast (hX1.trans hX2) (hY1.trans hY2) g₁ = g₃)
    (α : C.TwoCell f₁ g₁) :
    twoCellCast hX2 hY2 hf2 hg2 (twoCellCast hX1 hY1 hf1 hg1 α) =
      twoCellCast (hX1.trans hX2) (hY1.trans hY2) hf12 hg12 α := by
  subst hX1; subst hX2; subst hY1; subst hY2
  subst hf1; subst hg1; subst hf2; subst hg2; rfl

private theorem homCast_trans_eq {C : TwoCat} {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    (hX1 : X₁ = X₂) (hX2 : X₂ = X₃) (hY1 : Y₁ = Y₂) (hY2 : Y₂ = Y₃)
    (f : C.Hom X₁ Y₁) (g : C.Hom X₃ Y₃)
    (h : homCast (hX1.trans hX2) (hY1.trans hY2) f = g) :
    homCast hX2 hY2 (homCast hX1 hY1 f) = g := by
  subst hX1; subst hX2; subst hY1; subst hY2; exact h

private theorem twoCellCast_trans_eq {C : TwoCat} {X₁ X₂ X₃ Y₁ Y₂ Y₃ : C.Obj}
    {f₁ g₁ : C.Hom X₁ Y₁} {f₂ g₂ : C.Hom X₂ Y₂} {f₃ g₃ : C.Hom X₃ Y₃}
    (hX1 : X₁ = X₂) (hX2 : X₂ = X₃) (hY1 : Y₁ = Y₂) (hY2 : Y₂ = Y₃)
    (hf1 : homCast hX1 hY1 f₁ = f₂) (hg1 : homCast hX1 hY1 g₁ = g₂)
    (hf2 : homCast hX2 hY2 f₂ = f₃) (hg2 : homCast hX2 hY2 g₂ = g₃)
    (hf12 : homCast (hX1.trans hX2) (hY1.trans hY2) f₁ = f₃)
    (hg12 : homCast (hX1.trans hX2) (hY1.trans hY2) g₁ = g₃)
    (α : C.TwoCell f₁ g₁) (β : C.TwoCell f₃ g₃)
    (h : twoCellCast (hX1.trans hX2) (hY1.trans hY2) hf12 hg12 α = β) :
    twoCellCast hX2 hY2 hf2 hg2 (twoCellCast hX1 hY1 hf1 hg1 α) = β := by
  subst hX1; subst hX2; subst hY1; subst hY2
  subst hf1; subst hg1; subst hf2; subst hg2; exact h

private theorem map2_twoCellCast {C D : TwoCat} (F : TwoFunctor C D)
    {X₁ X₂ Y₁ Y₂ : C.Obj} {f₁ g₁ : C.Hom X₁ Y₁} {f₂ g₂ : C.Hom X₂ Y₂}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (hf : homCast hX hY f₁ = f₂) (hg : homCast hX hY g₁ = g₂)
    (hFX : F.obj X₁ = F.obj X₂) (hFY : F.obj Y₁ = F.obj Y₂)
    (hFf : homCast hFX hFY (F.map1 f₁) = F.map1 f₂)
    (hFg : homCast hFX hFY (F.map1 g₁) = F.map1 g₂)
    (α : C.TwoCell f₁ g₁) :
    F.map2 (twoCellCast hX hY hf hg α) = twoCellCast hFX hFY hFf hFg (F.map2 α) := by
  subst hX; subst hY; subst hf; subst hg; rfl

private theorem laxSliceObj_ext {C D : TwoCat} {F : TwoFunctor C D} {d : D.Obj}
    {x y : LaxSliceObj F d}
    (hsrc : x.src = y.src)
    (harr : homCast (congrArg F.obj hsrc) rfl x.arr = y.arr) :
    x = y := by
  cases x; cases y; dsimp only at hsrc harr; subst hsrc; dsimp only [homCast] at harr; subst harr; rfl

private theorem laxSliceHom_ext {C D : TwoCat} {F : TwoFunctor C D} {d : D.Obj}
    {x y : LaxSliceObj F d} {u v : LaxSliceHom x y}
    (hmap : u.map = v.map)
    (hcell : twoCellCast rfl rfl rfl (congrArg (fun m => D.comp y.arr (F.map1 m)) hmap) u.cell = v.cell) :
    u = v := by
  cases u; cases v; dsimp only at hmap hcell; subst hmap; dsimp only [twoCellCast] at hcell; subst hcell; rfl

private theorem laxSliceTwoCell_ext {C D : TwoCat} {F : TwoFunctor C D} {d : D.Obj}
    {x y : LaxSliceObj F d} {u v : LaxSliceHom x y} {α β : LaxSliceTwoCell u v}
    (hcell : α.cell = β.cell) : α = β := by
  cases α; cases β; dsimp only at hcell; subst hcell; rfl

private theorem fixedHom_ext {G : Grp} {C : TwoCat} {actC : TwoCatAction G C} {H : Subgroup G}
    {X Y : FixedObj actC H} {f g : FixedHom X Y} (h : f.val = g.val) : f = g := by
  cases f; cases g; dsimp only at h; subst h; rfl

private theorem fixedTwoCell_ext {G : Grp} {C : TwoCat} {actC : TwoCatAction G C} {H : Subgroup G}
    {X Y : FixedObj actC H} {f g : FixedHom X Y} {α β : FixedTwoCell f g}
    (h : α.val = β.val) : α = β := by
  cases α; cases β; dsimp only at h; subst h; rfl

/-! ## Part 1: Strict H-Action on the Lax Slice 2-Category and Fixed-Point Identification -/

private def laxSliceActObj {G : Grp} {C D : TwoCat} {actC : TwoCatAction G C}
    {actD : TwoCatAction G D} (F : EquivTwoFunctor G actC actD) (H : Subgroup G)
    (d : FixedObj actD H) (h : (subgroupGrp G H).Carrier)
    (x : LaxSliceObj F.toTwoFunctor d.val) : LaxSliceObj F.toTwoFunctor d.val where
  src := (actC.act h.val).obj x.src
  arr := homCast (twoFunctor_eq_obj (F.equiv h.val) x.src).symm (d.fixed h.val h.property)
    ((actD.act h.val).map1 x.arr)

private theorem laxSliceAct_target_eq {G : Grp} {C D : TwoCat} {actC : TwoCatAction G C}
    {actD : TwoCatAction G D} (F : EquivTwoFunctor G actC actD) (H : Subgroup G)
    (d : FixedObj actD H) (h : (subgroupGrp G H).Carrier)
    {x y : LaxSliceObj F.toTwoFunctor d.val} (f : C.Hom x.src y.src) :
    homCast (twoFunctor_eq_obj (F.equiv h.val) x.src).symm (d.fixed h.val h.property)
      ((actD.act h.val).map1 (D.comp y.arr (F.toTwoFunctor.map1 f))) =
    D.comp (laxSliceActObj F H d h y).arr (F.toTwoFunctor.map1 ((actC.act h.val).map1 f)) := by
  rw [(actD.act h.val).map1_comp y.arr (F.toTwoFunctor.map1 f)]
  have haux : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : D.Obj}
      (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
      (g : D.Hom B₁ C₁) (f₁ : D.Hom A₁ B₁) (f₂ : D.Hom A₂ B₂),
      homCast hA.symm hB.symm f₂ = f₁ →
      homCast hA hC (D.comp g f₁) = D.comp (homCast hB hC g) f₂ := by
    intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC g f₁ f₂ hf
    subst hA; subst hB; subst hC; subst hf; rfl
  exact haux (twoFunctor_eq_obj (F.equiv h.val) x.src).symm
    (twoFunctor_eq_obj (F.equiv h.val) y.src).symm (d.fixed h.val h.property)
    ((actD.act h.val).map1 y.arr) ((actD.act h.val).map1 (F.toTwoFunctor.map1 f))
    (F.toTwoFunctor.map1 ((actC.act h.val).map1 f))
    (twoFunctor_eq_map1 (F.equiv h.val) f)

private def laxSliceActHom {G : Grp} {C D : TwoCat} {actC : TwoCatAction G C}
    {actD : TwoCatAction G D} (F : EquivTwoFunctor G actC actD) (H : Subgroup G)
    (d : FixedObj actD H) (h : (subgroupGrp G H).Carrier)
    {x y : LaxSliceObj F.toTwoFunctor d.val} (u : LaxSliceHom x y) :
    LaxSliceHom (laxSliceActObj F H d h x) (laxSliceActObj F H d h y) where
  map := (actC.act h.val).map1 u.map
  cell :=
    twoCellCast (twoFunctor_eq_obj (F.equiv h.val) x.src).symm (d.fixed h.val h.property)
      rfl (laxSliceAct_target_eq F H d h u.map)
      ((actD.act h.val).map2 u.cell)

private def laxSliceActFunctor {G : Grp} {C D : TwoCat} {actC : TwoCatAction G C}
    {actD : TwoCatAction G D} (F : EquivTwoFunctor G actC actD) (H : Subgroup G)
    (d : FixedObj actD H) (h : (subgroupGrp G H).Carrier) :
    TwoFunctor (laxSlice F.toTwoFunctor d.val) (laxSlice F.toTwoFunctor d.val) where
  obj := laxSliceActObj F H d h
  map1 := laxSliceActHom F H d h
  map1_id := fun x => by
    refine laxSliceHom_ext ((actC.act h.val).map1_id x.src) ?_
    dsimp only [laxSliceActHom, laxSlice]
    have hstep : ∀ {A₁ A₂ B₁ B₂ : D.Obj} (hA : A₁ = A₂) (hB : B₁ = B₂)
        (a₁ b₁ : D.Hom A₁ B₁) (hab : a₁ = b₁)
        (a₂ b₂ c₂ : D.Hom A₂ B₂)
        (ha : homCast hA hB a₁ = a₂) (hb : homCast hA hB b₁ = b₂)
        (hbc : b₂ = c₂) (hac : a₂ = c₂),
        twoCellCast rfl rfl rfl hbc
          (twoCellCast hA hB ha hb (twoCellCast rfl rfl rfl hab (D.vid a₁))) =
        twoCellCast rfl rfl rfl hac (D.vid a₂) := by
      intro A₁ A₂ B₁ B₂ hA hB a₁ b₁ hab a₂ b₂ c₂ ha hb hbc hac
      subst hA; subst hB; subst hab; subst ha; subst hb; subst hbc; rfl
    rw [map2_twoCellCast (actD.act h.val) rfl rfl rfl _ rfl rfl rfl
      (by rw [(actD.act h.val).map1_comp, F.toTwoFunctor.map1_id, (actD.act h.val).map1_id, D.comp_id])]
    rw [(actD.act h.val).map2_vid]
    exact hstep _ _ _ _ _ _ _ _ rfl _ _ _
  map1_comp := fun {x y z} v u => by
    refine laxSliceHom_ext ((actC.act h.val).map1_comp v.map u.map) ?_
    dsimp only [laxSliceActHom, laxSlice, laxSliceComp]
    have hmap_eq1 :
        (actD.act h.val).map1 (D.comp (D.comp z.arr (F.toTwoFunctor.map1 v.map)) (F.toTwoFunctor.map1 u.map)) =
          (actD.act h.val).map1 (D.comp z.arr (D.comp (F.toTwoFunctor.map1 v.map) (F.toTwoFunctor.map1 u.map))) :=
      congrArg (actD.act h.val).map1 (D.assoc z.arr (F.toTwoFunctor.map1 v.map) (F.toTwoFunctor.map1 u.map))
    have hmap_eq2 :
        (actD.act h.val).map1 (D.comp z.arr (D.comp (F.toTwoFunctor.map1 v.map) (F.toTwoFunctor.map1 u.map))) =
          (actD.act h.val).map1 (D.comp z.arr (F.toTwoFunctor.map1 (C.comp v.map u.map))) :=
      congrArg (actD.act h.val).map1 (congrArg (D.comp z.arr) (F.toTwoFunctor.map1_comp v.map u.map).symm)
    rw [map2_twoCellCast (actD.act h.val) rfl rfl rfl _ rfl rfl rfl hmap_eq2]
    rw [map2_twoCellCast (actD.act h.val) rfl rfl rfl _ rfl rfl rfl hmap_eq1]
    rw [(actD.act h.val).map2_vcomp]
    have hact_hcomp := (actD.act h.val).map2_hcomp v.cell (D.vid (F.toTwoFunctor.map1 u.map))
    rw [(actD.act h.val).map2_vid] at hact_hcomp
    have hfin : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : D.Obj}
        (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
        (a₁ : D.Hom A₁ C₁) (b₁ : D.Hom B₁ C₁) (c₁ : D.Hom B₁ C₁)
        (m₁ : D.Hom A₁ B₁) (bm₁ k₁ k₂ k₃ : D.Hom A₁ C₁)
        (hbm : bm₁ = D.comp b₁ m₁) (hk1 : k₁ = D.comp c₁ m₁)
        (hk2 : k₁ = k₂) (hk3 : k₂ = k₃)
        (a₂ : D.Hom A₂ C₂) (b₂ : D.Hom B₂ C₂) (c₂ : D.Hom B₂ C₂) (m₂ : D.Hom A₂ B₂)
        (k₃' k₄' k₅' : D.Hom A₂ C₂)
        (ha : homCast hA hC a₁ = a₂) (hb : homCast hB hC b₁ = b₂)
        (hc : homCast hB hC c₁ = c₂) (hm : homCast hA hB m₁ = m₂)
        (hk3' : homCast hA hC k₃ = k₃') (h34 : k₃' = k₄')
        (hcm : D.comp c₂ m₂ = k₅') (h54 : k₅' = k₄')
        (hcomp1 : homCast hA hC bm₁ = D.comp b₂ m₂)
        (γ₁ : D.TwoCell a₁ bm₁) (γ₂ : D.TwoCell b₁ c₁) (γ₃ : D.TwoCell bm₁ k₁),
        twoCellCast rfl rfl hbm hk1 γ₃ = D.hcomp γ₂ (D.vid m₁) →
        twoCellCast rfl rfl rfl h34
          (twoCellCast hA hC ha hk3'
            (twoCellCast rfl rfl rfl hk3
              (twoCellCast rfl rfl rfl hk2 (D.vcomp γ₃ γ₁)))) =
        twoCellCast rfl rfl rfl h54
          (twoCellCast rfl rfl rfl hcm
            (D.vcomp
              (D.hcomp (twoCellCast hB hC hb hc γ₂) (D.vid m₂))
              (twoCellCast hA hC ha hcomp1 γ₁))) := by
      intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC a₁ b₁ c₁ m₁ bm₁ k₁ k₂ k₃ hbm hk1 hk2 hk3
        a₂ b₂ c₂ m₂ k₃' k₄' k₅' ha hb hc hm hk3' h34 hcm h54 hcomp1 γ₁ γ₂ γ₃ hγ
      subst hA; subst hB; subst hC; subst hbm; subst hk1; subst hk2; subst hk3
      subst ha; subst hb; subst hc; subst hm; subst hk3'; subst h34; subst hcm; subst hγ; rfl
    exact hfin
      (twoFunctor_eq_obj (F.equiv h.val) x.src).symm
      (twoFunctor_eq_obj (F.equiv h.val) y.src).symm
      (d.fixed h.val h.property)
      ((actD.act h.val).map1 x.arr)
      ((actD.act h.val).map1 y.arr)
      ((actD.act h.val).map1 (D.comp z.arr (F.toTwoFunctor.map1 v.map)))
      ((actD.act h.val).map1 (F.toTwoFunctor.map1 u.map))
      ((actD.act h.val).map1 (D.comp y.arr (F.toTwoFunctor.map1 u.map)))
      ((actD.act h.val).map1 (D.comp (D.comp z.arr (F.toTwoFunctor.map1 v.map)) (F.toTwoFunctor.map1 u.map)))
      ((actD.act h.val).map1 (D.comp z.arr (D.comp (F.toTwoFunctor.map1 v.map) (F.toTwoFunctor.map1 u.map))))
      ((actD.act h.val).map1 (D.comp z.arr (F.toTwoFunctor.map1 (C.comp v.map u.map))))
      ((actD.act h.val).map1_comp _ _)
      ((actD.act h.val).map1_comp _ _)
      hmap_eq1 hmap_eq2
      (laxSliceActObj F H d h x).arr
      (laxSliceActObj F H d h y).arr
      (D.comp (laxSliceActObj F H d h z).arr (F.toTwoFunctor.map1 ((actC.act h.val).map1 v.map)))
      (F.toTwoFunctor.map1 ((actC.act h.val).map1 u.map))
      (D.comp (laxSliceActObj F H d h z).arr (F.toTwoFunctor.map1 ((actC.act h.val).map1 (C.comp v.map u.map))))
      (D.comp (laxSliceActObj F H d h z).arr (F.toTwoFunctor.map1 (C.comp ((actC.act h.val).map1 v.map) ((actC.act h.val).map1 u.map))))
      (D.comp (laxSliceActObj F H d h z).arr (D.comp (F.toTwoFunctor.map1 ((actC.act h.val).map1 v.map)) (F.toTwoFunctor.map1 ((actC.act h.val).map1 u.map))))
      rfl rfl
      (laxSliceAct_target_eq F H d h v.map)
      (homCast_symm_eq (twoFunctor_eq_obj (F.equiv h.val) x.src) (twoFunctor_eq_obj (F.equiv h.val) y.src) _ _ (twoFunctor_eq_map1 (F.equiv h.val) u.map))
      (laxSliceAct_target_eq F H d h (C.comp v.map u.map))
      (congrArg (fun m => D.comp (laxSliceActObj F H d h z).arr (F.toTwoFunctor.map1 m)) ((actC.act h.val).map1_comp v.map u.map))
      (D.assoc _ _ _)
      (congrArg (D.comp (laxSliceActObj F H d h z).arr) (F.toTwoFunctor.map1_comp _ _).symm)
      (laxSliceAct_target_eq F H d h u.map)
      ((actD.act h.val).map2 u.cell)
      ((actD.act h.val).map2 v.cell)
      ((actD.act h.val).map2 (D.hcomp v.cell (D.vid (F.toTwoFunctor.map1 u.map))))
      hact_hcomp
  map2 := fun {x y} {u v} α =>
    { cell := (actC.act h.val).map2 α.cell
      coh := by
        dsimp only [laxSliceActHom]
        have hcoh := congrArg (actD.act h.val).map2 α.coh
        rw [(actD.act h.val).map2_vcomp] at hcoh
        have hhc := (actD.act h.val).map2_hcomp (D.vid y.arr) (F.toTwoFunctor.map2 α.cell)
        rw [(actD.act h.val).map2_vid] at hhc
        have heq2 := twoFunctor_eq_map2 (F.equiv h.val) α.cell
        have haux : ∀ {A₁ A₂ B₁ B₂ C₁ C₂ : D.Obj}
            (hA : A₁ = A₂) (hB : B₁ = B₂) (hC : C₁ = C₂)
            (a₁ : D.Hom A₁ C₁) (b₁ : D.Hom B₁ C₁)
            (m₁ n₁ : D.Hom A₁ B₁) (p₁ q₁ : D.Hom A₁ C₁)
            (hp1 : p₁ = D.comp b₁ m₁) (hq1 : q₁ = D.comp b₁ n₁)
            (a₂ : D.Hom A₂ C₂) (b₂ : D.Hom B₂ C₂) (m₂ n₂ : D.Hom A₂ B₂)
            (ha : homCast hA hC a₁ = a₂) (hb : homCast hB hC b₁ = b₂)
            (hm : homCast hA hB m₁ = m₂) (hn : homCast hA hB n₁ = n₂)
            (hp : homCast hA hC p₁ = D.comp b₂ m₂) (hq : homCast hA hC q₁ = D.comp b₂ n₂)
            (cu : D.TwoCell a₁ p₁) (cv : D.TwoCell a₁ q₁)
            (k : D.TwoCell p₁ q₁) (θ₁ : D.TwoCell m₁ n₁) (θ₂ : D.TwoCell m₂ n₂),
            D.vcomp k cu = cv →
            twoCellCast rfl rfl hp1 hq1 k = D.hcomp (D.vid b₁) θ₁ →
            twoCellCast hA.symm hB.symm (homCast_symm_eq hA hB m₁ m₂ hm) (homCast_symm_eq hA hB n₁ n₂ hn) θ₂ = θ₁ →
            D.vcomp (D.hcomp (D.vid b₂) θ₂) (twoCellCast hA hC ha hp cu) =
              twoCellCast hA hC ha hq cv := by
          intro A₁ A₂ B₁ B₂ C₁ C₂ hA hB hC a₁ b₁ m₁ n₁ p₁ q₁ hp1 hq1 a₂ b₂ m₂ n₂
            ha hb hm hn hp hq cu cv k θ₁ θ₂ hvc hk hθ
          subst hA; subst hB; subst hC; subst hp1; subst hq1
          subst ha; subst hb; subst hm; subst hn; subst hθ; subst hk; exact hvc
        exact haux
          (twoFunctor_eq_obj (F.equiv h.val) x.src).symm
          (twoFunctor_eq_obj (F.equiv h.val) y.src).symm
          (d.fixed h.val h.property)
          ((actD.act h.val).map1 x.arr)
          ((actD.act h.val).map1 y.arr)
          ((actD.act h.val).map1 (F.toTwoFunctor.map1 u.map))
          ((actD.act h.val).map1 (F.toTwoFunctor.map1 v.map))
          ((actD.act h.val).map1 (D.comp y.arr (F.toTwoFunctor.map1 u.map)))
          ((actD.act h.val).map1 (D.comp y.arr (F.toTwoFunctor.map1 v.map)))
          ((actD.act h.val).map1_comp _ _)
          ((actD.act h.val).map1_comp _ _)
          (laxSliceActObj F H d h x).arr
          (laxSliceActObj F H d h y).arr
          (F.toTwoFunctor.map1 ((actC.act h.val).map1 u.map))
          (F.toTwoFunctor.map1 ((actC.act h.val).map1 v.map))
          rfl rfl
          (homCast_symm_eq (twoFunctor_eq_obj (F.equiv h.val) x.src) (twoFunctor_eq_obj (F.equiv h.val) y.src) _ _ (twoFunctor_eq_map1 (F.equiv h.val) u.map))
          (homCast_symm_eq (twoFunctor_eq_obj (F.equiv h.val) x.src) (twoFunctor_eq_obj (F.equiv h.val) y.src) _ _ (twoFunctor_eq_map1 (F.equiv h.val) v.map))
          (laxSliceAct_target_eq F H d h u.map)
          (laxSliceAct_target_eq F H d h v.map)
          ((actD.act h.val).map2 u.cell)
          ((actD.act h.val).map2 v.cell)
          ((actD.act h.val).map2 (D.hcomp (D.vid y.arr) (F.toTwoFunctor.map2 α.cell)))
          ((actD.act h.val).map2 (F.toTwoFunctor.map2 α.cell))
          (F.toTwoFunctor.map2 ((actC.act h.val).map2 α.cell))
          hcoh hhc heq2 }
  map2_vid := fun u => laxSliceTwoCell_ext ((actC.act h.val).map2_vid u.map)
  map2_vcomp := fun β α => laxSliceTwoCell_ext ((actC.act h.val).map2_vcomp β.cell α.cell)
  map2_hcomp := fun {x y z} {v₁ v₂} {u₁ u₂} β α => by
    have haux : ∀ {A B : LaxSliceObj F.toTwoFunctor d.val} (p₁ p₂ q₁ q₂ : LaxSliceHom A B)
        (hp : p₁ = p₂) (hq : q₁ = q₂)
        (γ : LaxSliceTwoCell p₁ q₁) (δ : LaxSliceTwoCell p₂ q₂),
        twoCellCast rfl rfl (congrArg LaxSliceHom.map hp) (congrArg LaxSliceHom.map hq) γ.cell = δ.cell →
        @twoCellCast (laxSlice F.toTwoFunctor d.val) A A B B p₁ q₁ p₂ q₂ rfl rfl hp hq γ = δ := by
      intro A B p₁ p₂ q₁ q₂ hp hq γ δ hval
      subst hp; subst hq; exact laxSliceTwoCell_ext hval
    exact haux _ _ _ _ _ _ _ _ ((actC.act h.val).map2_hcomp β.cell α.cell)

private def laxSliceAction {G : Grp} {C D : TwoCat} {actC : TwoCatAction G C}
    {actD : TwoCatAction G D} (F : EquivTwoFunctor G actC actD) (H : Subgroup G)
    (d : FixedObj actD H) : TwoCatAction (subgroupGrp G H) (laxSlice F.toTwoFunctor d.val) where
  act := laxSliceActFunctor F H d
  act_one := by
    have hobj : ∀ x : (laxSlice F.toTwoFunctor d.val).Obj,
        (laxSliceActFunctor F H d (subgroupGrp G H).one).obj x = x := fun x => by
      dsimp only [laxSlice] at x
      refine laxSliceObj_ext (twoFunctor_eq_obj actC.act_one x.src) ?_
      exact homCast_trans_eq _ _ _ _ _ _ (twoFunctor_eq_map1 actD.act_one x.arr)
    refine twoFunctor_ext hobj (fun {x y} u => ?_) (fun {x y} {u v} α => ?_)
    · have haux : ∀ {A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val}
          (hA : A₁ = A₂) (hB : B₁ = B₂) (u₁ : LaxSliceHom A₁ B₁) (u₂ : LaxSliceHom A₂ B₂),
          homCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB) u₁.map = u₂.map →
          (∀ (hF : F.toTwoFunctor.obj A₁.src = F.toTwoFunctor.obj A₂.src)
             (ha : homCast hF rfl A₁.arr = A₂.arr)
             (hb : homCast hF rfl (D.comp B₁.arr (F.toTwoFunctor.map1 u₁.map)) =
               D.comp B₂.arr (F.toTwoFunctor.map1 u₂.map)),
             twoCellCast hF rfl ha hb u₁.cell = u₂.cell) →
          @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB u₁ = u₂ := by
        intro A₁ A₂ B₁ B₂ hA hB u₁ u₂ hm hc
        subst hA; subst hB; refine laxSliceHom_ext hm (hc rfl rfl _)
      refine haux (hobj x) (hobj y) _ _ (twoFunctor_eq_map1 actC.act_one u.map) ?_
      intro hF ha hb
      exact twoCellCast_trans_eq _ _ _ _ _ _ _ _ _ _ _ _ (twoFunctor_eq_map2 actD.act_one u.cell)
    · have haux : ∀ {A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val}
          (hA : A₁ = A₂) (hB : B₁ = B₂)
          {u₁ v₁ : LaxSliceHom A₁ B₁} {u₂ v₂ : LaxSliceHom A₂ B₂}
          (hu : @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB u₁ = u₂)
          (hv : @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB v₁ = v₂)
          (γ : LaxSliceTwoCell u₁ v₁) (δ : LaxSliceTwoCell u₂ v₂),
          twoCellCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB)
            (by subst hA; subst hB; exact congrArg LaxSliceHom.map hu)
            (by subst hA; subst hB; exact congrArg LaxSliceHom.map hv) γ.cell = δ.cell →
          @twoCellCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ u₁ v₁ u₂ v₂ hA hB hu hv γ = δ := by
        intro A₁ A₂ B₁ B₂ hA hB u₁ v₁ u₂ v₂ hu hv γ δ hval
        subst hA; subst hB; subst hu; subst hv; exact laxSliceTwoCell_ext hval
      exact haux (hobj x) (hobj y) _ _ _ _ (twoFunctor_eq_map2 actC.act_one α.cell)
  act_mul := fun g h => by
    have hobj : ∀ x : (laxSlice F.toTwoFunctor d.val).Obj,
        (laxSliceActFunctor F H d ((subgroupGrp G H).mul g h)).obj x =
          (TwoFunctor.comp (laxSliceActFunctor F H d g) (laxSliceActFunctor F H d h)).obj x := fun x => by
      refine laxSliceObj_ext (twoFunctor_eq_obj (actC.act_mul g.val h.val) x.src) ?_
      have h1 := twoFunctor_eq_map1 (actD.act_mul g.val h.val) x.arr
      have hfin2 : ∀ {A₁ A₂ A₄ B₁ B₂ B₄ P₁ P₂ Q₁ Q₂ : D.Obj}
          (hA1 : A₁ = A₂) (hA2 : A₂ = A₄) (hB1 : B₁ = B₂) (hB2 : B₂ = B₄)
          (hP : P₁ = P₂) (hQ : Q₁ = Q₂)
          (eA : (actD.act g.val).obj P₂ = A₄) (eB : (actD.act g.val).obj Q₂ = B₄)
          (h13 : A₁ = (actD.act g.val).obj P₁) (hB13 : B₁ = (actD.act g.val).obj Q₁)
          (f₁ : D.Hom A₁ B₁) (f₂ : D.Hom P₁ Q₁),
          homCast h13 hB13 f₁ = (actD.act g.val).map1 f₂ →
          homCast hA2 hB2 (homCast hA1 hB1 f₁) =
            homCast eA eB ((actD.act g.val).map1 (homCast hP hQ f₂)) := by
        intro A₁ A₂ A₄ B₁ B₂ B₄ P₁ P₂ Q₁ Q₂ hA1 hA2 hB1 hB2 hP hQ eA eB h13 hB13 f₁ f₂ hf
        subst hP; subst hQ; subst hA1; subst hA2; subst hB1; subst hB2; subst h13; subst hB13; exact hf
      exact hfin2 _ _ _ _ _ _ _ _ _ _ _ _ h1
    refine twoFunctor_ext hobj (fun {x y} u => ?_) (fun {x y} {u v} α => ?_)
    · have haux : ∀ {A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val}
          (hA : A₁ = A₂) (hB : B₁ = B₂) (u₁ : LaxSliceHom A₁ B₁) (u₂ : LaxSliceHom A₂ B₂),
          homCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB) u₁.map = u₂.map →
          (∀ (hF : F.toTwoFunctor.obj A₁.src = F.toTwoFunctor.obj A₂.src)
             (ha : homCast hF rfl A₁.arr = A₂.arr)
             (hb : homCast hF rfl (D.comp B₁.arr (F.toTwoFunctor.map1 u₁.map)) =
               D.comp B₂.arr (F.toTwoFunctor.map1 u₂.map)),
             twoCellCast hF rfl ha hb u₁.cell = u₂.cell) →
          @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB u₁ = u₂ := by
        intro A₁ A₂ B₁ B₂ hA hB u₁ u₂ hm hc
        subst hA; subst hB; refine laxSliceHom_ext hm (hc rfl rfl _)
      refine haux (hobj x) (hobj y) _ _ (twoFunctor_eq_map1 (actC.act_mul g.val h.val) u.map) ?_
      intro hF ha hb
      have hmul2 := twoFunctor_eq_map2 (actD.act_mul g.val h.val) u.cell
      have hfin2 : ∀ {A₁ A₂ A₄ B₁ B₂ B₄ P₁ P₂ Q₁ Q₂ : D.Obj}
          (hA1 : A₁ = A₂) (hA2 : A₂ = A₄) (hB1 : B₁ = B₂) (hB2 : B₂ = B₄)
          (hP : P₁ = P₂) (hQ : Q₁ = Q₂)
          (eA : (actD.act g.val).obj P₂ = A₄) (eB : (actD.act g.val).obj Q₂ = B₄)
          (h13 : A₁ = (actD.act g.val).obj P₁) (hB13 : B₁ = (actD.act g.val).obj Q₁)
          {p₁ q₁ : D.Hom A₁ B₁} {p₂ q₂ : D.Hom A₂ B₂} {p₄ q₄ : D.Hom A₄ B₄}
          {r₁ s₁ : D.Hom P₁ Q₁} {r₂ s₂ : D.Hom P₂ Q₂}
          (hp1 : homCast hA1 hB1 p₁ = p₂) (hq1 : homCast hA1 hB1 q₁ = q₂)
          (hp2 : homCast hA2 hB2 p₂ = p₄) (hq2 : homCast hA2 hB2 q₂ = q₄)
          (hr : homCast hP hQ r₁ = r₂) (hs : homCast hP hQ s₁ = s₂)
          (her : homCast eA eB ((actD.act g.val).map1 r₂) = p₄)
          (hes : homCast eA eB ((actD.act g.val).map1 s₂) = q₄)
          (hpr : homCast h13 hB13 p₁ = (actD.act g.val).map1 r₁)
          (hqs : homCast h13 hB13 q₁ = (actD.act g.val).map1 s₁)
          (c₁ : D.TwoCell p₁ q₁) (c₂ : D.TwoCell r₁ s₁),
          twoCellCast h13 hB13 hpr hqs c₁ = (actD.act g.val).map2 c₂ →
          twoCellCast hA2 hB2 hp2 hq2 (twoCellCast hA1 hB1 hp1 hq1 c₁) =
            twoCellCast eA eB her hes ((actD.act g.val).map2 (twoCellCast hP hQ hr hs c₂)) := by
        intro A₁ A₂ A₄ B₁ B₂ B₄ P₁ P₂ Q₁ Q₂ hA1 hA2 hB1 hB2 hP hQ eA eB h13 hB13
          p₁ q₁ p₂ q₂ p₄ q₄ r₁ s₁ r₂ s₂ hp1 hq1 hp2 hq2 hr hs her hes hpr hqs c₁ c₂ hc
        subst hP; subst hQ; subst h13; subst hB13; subst hA1; subst hA2; subst hB1; subst hB2
        dsimp only [homCast] at hr hs hp1 hq1 hp2 hq2 hpr hqs her hes
        subst hr; subst hs; subst hp1; subst hq1; subst hp2; subst hq2; subst hpr; subst hqs; exact hc
      exact hfin2 _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ hmul2
    · have haux : ∀ {A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val}
          (hA : A₁ = A₂) (hB : B₁ = B₂)
          {u₁ v₁ : LaxSliceHom A₁ B₁} {u₂ v₂ : LaxSliceHom A₂ B₂}
          (hu : @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB u₁ = u₂)
          (hv : @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB v₁ = v₂)
          (γ : LaxSliceTwoCell u₁ v₁) (δ : LaxSliceTwoCell u₂ v₂),
          twoCellCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB)
            (by subst hA; subst hB; exact congrArg LaxSliceHom.map hu)
            (by subst hA; subst hB; exact congrArg LaxSliceHom.map hv) γ.cell = δ.cell →
          @twoCellCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ u₁ v₁ u₂ v₂ hA hB hu hv γ = δ := by
        intro A₁ A₂ B₁ B₂ hA hB u₁ v₁ u₂ v₂ hu hv γ δ hval
        subst hA; subst hB; subst hu; subst hv; exact laxSliceTwoCell_ext hval
      exact haux (hobj x) (hobj y) _ _ _ _ (twoFunctor_eq_map2 (actC.act_mul g.val h.val) α.cell)

private theorem laxSliceHom_ext_same {C D : TwoCat} {F : TwoFunctor C D} {d : D.Obj}
    {x y : LaxSliceObj F d} {f : C.Hom x.src y.src}
    {c₁ c₂ : D.TwoCell x.arr (D.comp y.arr (F.map1 f))}
    (hc : c₁ = c₂) :
    (⟨f, c₁⟩ : LaxSliceHom x y) = ⟨f, c₂⟩ := by
  subst hc; rfl

private theorem fixedTwoCell_val_cast_eq {G : Grp} {C : TwoCat} {act : TwoCatAction G C}
    {H : Subgroup G} {X Y : FixedObj act H} {f₁ f₂ g₁ g₂ : FixedHom X Y}
    (hf : f₁ = f₂) (hg : g₁ = g₂) (α : FixedTwoCell f₁ g₁)
    (hf' : f₁.val = f₂.val) (hg' : g₁.val = g₂.val) :
    (@twoCellCast (fixedTwoCat act H) X X Y Y f₁ g₁ f₂ g₂ rfl rfl hf hg α).val =
      twoCellCast rfl rfl hf' hg' α.val := by
  subst hf; subst hg; rfl

private theorem fixedTwoCell_val_cast2_eq {G : Grp} {C : TwoCat} {act : TwoCatAction G C}
    {H : Subgroup G} {X Y : FixedObj act H} {f₁ f₂ f₃ g₁ g₂ g₃ : FixedHom X Y}
    (hf1 : f₁ = f₂) (hg1 : g₁ = g₂) (hf2 : f₂ = f₃) (hg2 : g₂ = g₃) (α : FixedTwoCell f₁ g₁)
    (hf1' : f₁.val = f₂.val) (hg1' : g₁.val = g₂.val)
    (hf2' : f₂.val = f₃.val) (hg2' : g₂.val = g₃.val) :
    (@twoCellCast (fixedTwoCat act H) X X Y Y f₂ g₂ f₃ g₃ rfl rfl hf2 hg2
      (@twoCellCast (fixedTwoCat act H) X X Y Y f₁ g₁ f₂ g₂ rfl rfl hf1 hg1 α)).val =
      twoCellCast rfl rfl hf2' hg2' (twoCellCast rfl rfl hf1' hg1' α.val) := by
  subst hf1; subst hg1; subst hf2; subst hg2; rfl

private def fixedLaxSliceToFun {G : Grp} {C D : TwoCat} {actC : TwoCatAction G C}
    {actD : TwoCatAction G D} (F : EquivTwoFunctor G actC actD) (H : Subgroup G)
    (d : FixedObj actD H) :
    TwoFunctor
      (fixedTwoCat (laxSliceAction F H d) (topSubgroup (subgroupGrp G H)))
      (laxSlice (fixedFunctor F H) d) where
  obj := fun X =>
    { src :=
        { val := X.val.src
          fixed := fun h hh => congrArg LaxSliceObj.src (X.fixed ⟨h, hh⟩ trivial) }
      arr :=
        { val := X.val.arr
          fixed := fun h hh => by
            have hX := X.fixed ⟨h, hh⟩ trivial
            have harr : ∀ (a b : LaxSliceObj F.toTwoFunctor d.val) (hab : a = b),
                homCast (congrArg F.toTwoFunctor.obj (congrArg LaxSliceObj.src hab)) rfl a.arr = b.arr := by
              intro a b hab; subst hab; rfl
            have h1 := harr _ _ hX
            exact (homCast_trans _ _ _ _ _).symm.trans h1 } }
  map1 := fun {X Y} u =>
    { map :=
        { val := u.val.map
          fixed := fun h hh => by
            have hu := u.fixed ⟨h, hh⟩ trivial
            have haux : ∀ {A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val}
                (hA : A₁ = A₂) (hB : B₁ = B₂) (p : LaxSliceHom A₁ B₁) (q : LaxSliceHom A₂ B₂),
                @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB p = q →
                homCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB) p.map = q.map := by
              intro A₁ A₂ B₁ B₂ hA hB p q hp; subst hA; subst hB; exact congrArg LaxSliceHom.map hp
            exact haux _ _ _ _ hu }
      cell :=
        { val := u.val.cell
          fixed := fun h hh => by
            have hu := u.fixed ⟨h, hh⟩ trivial
            have haux : ∀ {A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val}
                (hA : A₁ = A₂) (hB : B₁ = B₂) (p : LaxSliceHom A₁ B₁) (q : LaxSliceHom A₂ B₂),
                @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB p = q →
                ∃ (ha : homCast (congrArg F.toTwoFunctor.obj (congrArg LaxSliceObj.src hA)) rfl A₁.arr = A₂.arr)
                  (hb : homCast (congrArg F.toTwoFunctor.obj (congrArg LaxSliceObj.src hA)) rfl
                    (D.comp B₁.arr (F.toTwoFunctor.map1 p.map)) =
                    D.comp B₂.arr (F.toTwoFunctor.map1 q.map)),
                  twoCellCast (congrArg F.toTwoFunctor.obj (congrArg LaxSliceObj.src hA)) rfl ha hb p.cell = q.cell := by
              intro A₁ A₂ B₁ B₂ hA hB p q hp; subst hA; subst hB; subst hp; exact ⟨rfl, rfl, rfl⟩
            obtain ⟨ha, hb, h1⟩ := haux (X.fixed ⟨h, hh⟩ trivial) (Y.fixed ⟨h, hh⟩ trivial) _ _ hu
            exact (twoCellCast_trans _ _ _ _ _ _ _ _ _ _ _).symm.trans h1 } }
  map1_id := fun _ => laxSliceHom_ext_same (fixedTwoCell_ext (by
    dsimp only [laxSlice]
    symm
    exact fixedTwoCell_val_cast_eq _ _ _ rfl _))
  map1_comp := fun _ _ => laxSliceHom_ext_same (fixedTwoCell_ext (by
    dsimp only [laxSlice, laxSliceComp]
    symm
    exact fixedTwoCell_val_cast2_eq _ _ _ _ _ rfl _ rfl _))
  map2 := fun {X Y} {u v} α =>
    { cell :=
        { val := α.val.cell
          fixed := fun h hh => by
            have hα := α.fixed ⟨h, hh⟩ trivial
            have haux : ∀ {A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val}
                (hA : A₁ = A₂) (hB : B₁ = B₂)
                {p₁ q₁ : LaxSliceHom A₁ B₁} {p₂ q₂ : LaxSliceHom A₂ B₂}
                (hp : @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB p₁ = p₂)
                (hq : @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB q₁ = q₂)
                (γ : LaxSliceTwoCell p₁ q₁) (δ : LaxSliceTwoCell p₂ q₂),
                @twoCellCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ p₁ q₁ p₂ q₂ hA hB hp hq γ = δ →
                twoCellCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB)
                  (by subst hA; subst hB; exact congrArg LaxSliceHom.map hp)
                  (by subst hA; subst hB; exact congrArg LaxSliceHom.map hq) γ.cell = δ.cell := by
              intro A₁ A₂ B₁ B₂ hA hB p₁ q₁ p₂ q₂ hp hq γ δ hγ
              subst hA; subst hB; subst hp; subst hq; exact congrArg LaxSliceTwoCell.cell hγ
            exact haux _ _ _ _ _ _ hα }
      coh := fixedTwoCell_ext α.val.coh }
  map2_vid := fun _ => laxSliceTwoCell_ext (fixedTwoCell_ext rfl)
  map2_vcomp := fun _ _ => laxSliceTwoCell_ext (fixedTwoCell_ext rfl)
  map2_hcomp := fun _ _ => by
    have haux : ∀ {A B : LaxSliceObj (fixedFunctor F H) d} (p₁ p₂ q₁ q₂ : LaxSliceHom A B)
        (hp : p₁ = p₂) (hq : q₁ = q₂)
        (γ : LaxSliceTwoCell p₁ q₁) (δ : LaxSliceTwoCell p₂ q₂),
        twoCellCast rfl rfl (congrArg LaxSliceHom.map hp) (congrArg LaxSliceHom.map hq) γ.cell = δ.cell →
        @twoCellCast (laxSlice (fixedFunctor F H) d) A A B B p₁ q₁ p₂ q₂ rfl rfl hp hq γ = δ := by
      intro A B p₁ p₂ q₁ q₂ hp hq γ δ hval
      subst hp; subst hq; exact laxSliceTwoCell_ext hval
    refine haux _ _ _ _ _ _ _ _ ?_
    have haux2 : ∀ {A B : FixedObj actC H} (p₁ p₂ q₁ q₂ : FixedHom A B)
        (hp : p₁ = p₂) (hq : q₁ = q₂) (γ : FixedTwoCell p₁ q₁) (δ : FixedTwoCell p₂ q₂),
        twoCellCast rfl rfl (congrArg FixedHom.val hp) (congrArg FixedHom.val hq) γ.val = δ.val →
        @twoCellCast (fixedTwoCat actC H) A A B B p₁ q₁ p₂ q₂ rfl rfl hp hq γ = δ := by
      intro A B p₁ p₂ q₁ q₂ hp hq γ δ hval
      subst hp; subst hq; exact fixedTwoCell_ext hval
    exact haux2 _ _ _ _ _ _ _ _ rfl

private def fixedLaxSliceInvFun {G : Grp} {C D : TwoCat} {actC : TwoCatAction G C}
    {actD : TwoCatAction G D} (F : EquivTwoFunctor G actC actD) (H : Subgroup G)
    (d : FixedObj actD H) :
    TwoFunctor
      (laxSlice (fixedFunctor F H) d)
      (fixedTwoCat (laxSliceAction F H d) (topSubgroup (subgroupGrp G H))) where
  obj := fun x =>
    { val := { src := x.src.val, arr := x.arr.val }
      fixed := fun h _ => by
        refine laxSliceObj_ext (x.src.fixed h.val h.property) ?_
        exact homCast_trans_eq _ _ _ _ _ _ (x.arr.fixed h.val h.property) }
  map1 := fun {x y} u =>
    { val := { map := u.map.val, cell := u.cell.val }
      fixed := fun h _ => by
        have haux : ∀ {A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val}
            (hA : A₁ = A₂) (hB : B₁ = B₂) (u₁ : LaxSliceHom A₁ B₁) (u₂ : LaxSliceHom A₂ B₂),
            homCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB) u₁.map = u₂.map →
            (∀ (hF : F.toTwoFunctor.obj A₁.src = F.toTwoFunctor.obj A₂.src)
               (ha : homCast hF rfl A₁.arr = A₂.arr)
               (hb : homCast hF rfl (D.comp B₁.arr (F.toTwoFunctor.map1 u₁.map)) =
                 D.comp B₂.arr (F.toTwoFunctor.map1 u₂.map)),
               twoCellCast hF rfl ha hb u₁.cell = u₂.cell) →
            @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB u₁ = u₂ := by
          intro A₁ A₂ B₁ B₂ hA hB u₁ u₂ hm hc
          subst hA; subst hB; refine laxSliceHom_ext hm (hc rfl rfl _)
        refine haux _ _ _ _ (u.map.fixed h.val h.property) ?_
        intro hF ha hb
        exact twoCellCast_trans_eq _ _ _ _ _ _ _ _ _ _ _ _ (u.cell.fixed h.val h.property) }
  map1_id := fun _ => fixedHom_ext (laxSliceHom_ext_same (by
    dsimp only [laxSlice]
    exact fixedTwoCell_val_cast_eq _ _ _ rfl _))
  map1_comp := fun _ _ => fixedHom_ext (laxSliceHom_ext_same (by
    dsimp only [laxSlice, laxSliceComp]
    exact fixedTwoCell_val_cast2_eq _ _ _ _ _ rfl _ rfl _))
  map2 := fun {x y} {u v} α =>
    { val := { cell := α.cell.val, coh := congrArg FixedTwoCell.val α.coh }
      fixed := fun h _ => by
        have haux : ∀ {A₁ A₂ B₁ B₂ : LaxSliceObj F.toTwoFunctor d.val}
            (hA : A₁ = A₂) (hB : B₁ = B₂)
            {p₁ q₁ : LaxSliceHom A₁ B₁} {p₂ q₂ : LaxSliceHom A₂ B₂}
            (hp : @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB p₁ = p₂)
            (hq : @homCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ hA hB q₁ = q₂)
            (γ : LaxSliceTwoCell p₁ q₁) (δ : LaxSliceTwoCell p₂ q₂),
            twoCellCast (congrArg LaxSliceObj.src hA) (congrArg LaxSliceObj.src hB)
              (by subst hA; subst hB; exact congrArg LaxSliceHom.map hp)
              (by subst hA; subst hB; exact congrArg LaxSliceHom.map hq) γ.cell = δ.cell →
            @twoCellCast (laxSlice F.toTwoFunctor d.val) A₁ A₂ B₁ B₂ p₁ q₁ p₂ q₂ hA hB hp hq γ = δ := by
          intro A₁ A₂ B₁ B₂ hA hB p₁ q₁ p₂ q₂ hp hq γ δ hval
          subst hA; subst hB; subst hp; subst hq; exact laxSliceTwoCell_ext hval
        exact haux _ _ _ _ _ _ (α.cell.fixed h.val h.property) }
  map2_vid := fun _ => fixedTwoCell_ext (laxSliceTwoCell_ext rfl)
  map2_vcomp := fun _ _ => fixedTwoCell_ext (laxSliceTwoCell_ext rfl)
  map2_hcomp := fun _ _ => by
    have haux : ∀ {A B : FixedObj (laxSliceAction F H d) (topSubgroup (subgroupGrp G H))}
        (p₁ p₂ q₁ q₂ : FixedHom A B) (hp : p₁ = p₂) (hq : q₁ = q₂)
        (γ : FixedTwoCell p₁ q₁) (δ : FixedTwoCell p₂ q₂),
        twoCellCast rfl rfl (congrArg FixedHom.val hp) (congrArg FixedHom.val hq) γ.val = δ.val →
        @twoCellCast (fixedTwoCat (laxSliceAction F H d) (topSubgroup (subgroupGrp G H)))
          A A B B p₁ q₁ p₂ q₂ rfl rfl hp hq γ = δ := by
      intro A B p₁ p₂ q₁ q₂ hp hq γ δ hval
      subst hp; subst hq; exact fixedTwoCell_ext hval
    refine haux _ _ _ _ _ _ _ _ ?_
    have haux2 : ∀ {A B : LaxSliceObj F.toTwoFunctor d.val} (p₁ p₂ q₁ q₂ : LaxSliceHom A B)
        (hp : p₁ = p₂) (hq : q₁ = q₂) (γ : LaxSliceTwoCell p₁ q₁) (δ : LaxSliceTwoCell p₂ q₂),
        twoCellCast rfl rfl (congrArg LaxSliceHom.map hp) (congrArg LaxSliceHom.map hq) γ.cell = δ.cell →
        @twoCellCast (laxSlice F.toTwoFunctor d.val) A A B B p₁ q₁ p₂ q₂ rfl rfl hp hq γ = δ := by
      intro A B p₁ p₂ q₁ q₂ hp hq γ δ hval
      subst hp; subst hq; exact laxSliceTwoCell_ext hval
    exact haux2 _ _ _ _ _ _ _ _ rfl

private def fixedLaxSliceIso {G : Grp} {C D : TwoCat} {actC : TwoCatAction G C}
    {actD : TwoCatAction G D} (F : EquivTwoFunctor G actC actD) (H : Subgroup G)
    (d : FixedObj actD H) :
    TwoCatIso
      (fixedTwoCat (laxSliceAction F H d) (topSubgroup (subgroupGrp G H)))
      (laxSlice (fixedFunctor F H) d) where
  toFun := fixedLaxSliceToFun F H d
  invFun := fixedLaxSliceInvFun F H d
  left_inv := twoFunctor_ext
    (fun _ => rfl)
    (fun _ => rfl)
    (fun _ => rfl)
  right_inv := twoFunctor_ext
    (fun _ => rfl)
    (fun _ => rfl)
    (fun _ => laxSliceTwoCell_ext (fixedTwoCell_ext rfl))

private theorem part1_fixed_lax_slice :
    ∀ (G : Grp) (C D : TwoCat) (actC : TwoCatAction G C) (actD : TwoCatAction G D)
      (F : EquivTwoFunctor G actC actD) (H : Subgroup G) (d : FixedObj actD H),
      ∃ actSlice : TwoCatAction (subgroupGrp G H) (laxSlice F.toTwoFunctor d.val),
        (∀ (h : (subgroupGrp G H).Carrier) (x : LaxSliceObj F.toTwoFunctor d.val),
          ((actSlice.act h).obj x).src = (actC.act h.val).obj x.src) ∧
        Nonempty (TwoCatIso
          (fixedTwoCat actSlice (topSubgroup (subgroupGrp G H)))
          (laxSlice (fixedFunctor F H) d)) := fun _ _ _ _ _ F H d =>
  ⟨laxSliceAction F H d, fun _ _ => rfl, ⟨fixedLaxSliceIso F H d⟩⟩

/-! ## Part 2 & Part 3: Natural Transformations, Prism Homotopies, and Quillen's Theorem A -/

private structure NatTrans {C D : Cat} (F G : Functor C D) where
  app : ∀ X : C.Obj, D.Hom (F.obj X) (G.obj X)
  naturality : ∀ {X Y : C.Obj} (f : C.Hom X Y),
    D.comp (app Y) (F.map f) = D.comp (G.map f) (app X)

private def Functor.id (C : Cat) : Functor C C where
  obj := fun X => X
  map := fun f => f
  map_id := fun _ => rfl
  map_comp := fun _ _ => rfl

private def Functor.comp {C D E : Cat} (G : Functor D E) (F : Functor C D) : Functor C E where
  obj := fun X => G.obj (F.obj X)
  map := fun f => G.map (F.map f)
  map_id := fun X => by rw [F.map_id, G.map_id]
  map_comp := fun g f => by rw [F.map_comp, G.map_comp]

private theorem simpMap_ext {X Y : SimpSet} {f g : SimpMap X Y}
    (h : ∀ n x, f.fn n x = g.fn n x) : f = g := by
  cases f; cases g; congr; funext n x; exact h n x

private theorem nerveMap_id (C : Cat) : nerveMap (Functor.id C) = SimpMap.id (nerve C) :=
  simpMap_ext (fun _ _ => rfl)

private theorem nerveMap_comp {C D E : Cat} (G : Functor D E) (F : Functor C D) :
    nerveMap (Functor.comp G F) = SimpMap.comp (nerveMap G) (nerveMap F) :=
  simpMap_ext (fun _ _ => rfl)

private theorem codegenFin_val {n : Nat} (j : Fin (n + 1)) (k : Fin (n + 2)) :
    (codegenFin j k).val = if k.val ≤ j.val then k.val else k.val - 1 := by
  unfold codegenFin; split <;> rfl

private theorem cofaceFin_val {n : Nat} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (cofaceFin i k).val = if k.val < i.val then k.val else k.val + 1 := by
  unfold cofaceFin; split <;> rfl

private theorem codegenFin_mono {n : Nat} (j : Fin (n + 1)) {a b : Fin (n + 2)} (hab : a.val ≤ b.val) :
    (codegenFin j a).val ≤ (codegenFin j b).val := by
  rw [codegenFin_val, codegenFin_val]
  repeat (any_goals split)
  all_goals omega

private theorem cofaceFin_mono {n : Nat} (i : Fin (n + 2)) {a b : Fin (n + 1)} (hab : a.val ≤ b.val) :
    (cofaceFin i a).val ≤ (cofaceFin i b).val := by
  rw [cofaceFin_val, cofaceFin_val]
  repeat (any_goals split)
  all_goals omega

private abbrev catHomCast {C : Cat} {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
    (f : C.Hom X₁ Y₁) : C.Hom X₂ Y₂ :=
  hX ▸ hY ▸ f

private theorem catHomCast_id {C : Cat} {X₁ X₂ : C.Obj} (hX : X₁ = X₂) :
    catHomCast hX hX (C.id X₁) = C.id X₂ := by
  subst hX; rfl

private theorem catHomCast_comp {C : Cat} {X₁ X₂ Y₁ Y₂ Z₁ Z₂ : C.Obj}
    (hX : X₁ = X₂) (hY : Y₁ = Y₂) (hZ : Z₁ = Z₂)
    (g : C.Hom Y₁ Z₁) (f : C.Hom X₁ Y₁) :
    C.comp (catHomCast hY hZ g) (catHomCast hX hY f) = catHomCast hX hZ (C.comp g f) := by
  subst hX; subst hY; subst hZ; rfl

private def prismVert {C D : Cat} (F G : Functor C D) {n : Nat} (j : Fin (n + 1))
    (σ : NerveSimplex C n) (a : Fin (n + 2)) : D.Obj :=
  if a.val ≤ j.val then F.obj (σ.vert (codegenFin j a)) else G.obj (σ.vert (codegenFin j a))

private theorem prismVert_pos {C D : Cat} (F G : Functor C D) {n : Nat} (j : Fin (n + 1))
    (σ : NerveSimplex C n) (a : Fin (n + 2)) (ha : a.val ≤ j.val) :
    F.obj (σ.vert (codegenFin j a)) = prismVert F G j σ a :=
  (if_pos ha).symm

private theorem prismVert_neg {C D : Cat} (F G : Functor C D) {n : Nat} (j : Fin (n + 1))
    (σ : NerveSimplex C n) (a : Fin (n + 2)) (ha : ¬ a.val ≤ j.val) :
    G.obj (σ.vert (codegenFin j a)) = prismVert F G j σ a :=
  (if_neg ha).symm

private def prismArr {C D : Cat} {F G : Functor C D} (τ : NatTrans F G) {n : Nat}
    (j : Fin (n + 1)) (σ : NerveSimplex C n) (a b : Fin (n + 2)) (hab : a.val ≤ b.val) :
    D.Hom (prismVert F G j σ a) (prismVert F G j σ b) :=
  if ha : a.val ≤ j.val then
    if hb : b.val ≤ j.val then
      catHomCast (prismVert_pos F G j σ a ha) (prismVert_pos F G j σ b hb)
        (F.map (σ.arr (codegenFin j a) (codegenFin j b) (codegenFin_mono j hab)))
    else
      catHomCast (prismVert_pos F G j σ a ha) (prismVert_neg F G j σ b hb)
        (D.comp (G.map (σ.arr (codegenFin j a) (codegenFin j b) (codegenFin_mono j hab)))
          (τ.app (σ.vert (codegenFin j a))))
  else
    catHomCast (prismVert_neg F G j σ a ha) (prismVert_neg F G j σ b (by omega))
      (G.map (σ.arr (codegenFin j a) (codegenFin j b) (codegenFin_mono j hab)))

private def prismSimplex {C D : Cat} {F G : Functor C D} (τ : NatTrans F G) (n : Nat)
    (j : Fin (n + 1)) (σ : NerveSimplex C n) : NerveSimplex D (n + 1) where
  vert := prismVert F G j σ
  arr := prismArr τ j σ
  arr_id := fun a => by
    unfold prismArr
    by_cases ha : a.val ≤ j.val
    · simp only [dif_pos ha, σ.arr_id, F.map_id]
      exact catHomCast_id _
    · simp only [dif_neg ha, σ.arr_id, G.map_id]
      exact catHomCast_id _
  arr_comp := fun a b c hab hbc => by
    unfold prismArr
    by_cases ha : a.val ≤ j.val
    · by_cases hb : b.val ≤ j.val
      · by_cases hc : c.val ≤ j.val
        · simp only [dif_pos ha, dif_pos hb, dif_pos hc]
          rw [catHomCast_comp, ← F.map_comp, σ.arr_comp]
        · simp only [dif_pos ha, dif_pos hb, dif_neg hc]
          rw [catHomCast_comp, D.assoc, τ.naturality, ← D.assoc, ← G.map_comp, σ.arr_comp]
      · have hc : ¬ c.val ≤ j.val := by omega
        simp only [dif_pos ha, dif_neg hb, dif_neg hc]
        rw [catHomCast_comp, ← D.assoc, ← G.map_comp, σ.arr_comp]
    · have hb : ¬ b.val ≤ j.val := by omega
      have hc : ¬ c.val ≤ j.val := by omega
      simp only [dif_neg ha, dif_neg hb, dif_neg hc]
      rw [catHomCast_comp, ← G.map_comp, σ.arr_comp]

private theorem nerveSimplex_ext {C : Cat} {n : Nat} {σ₁ σ₂ : NerveSimplex C n}
    (hvert : ∀ i : Fin (n + 1), σ₁.vert i = σ₂.vert i)
    (harr : ∀ (i j : Fin (n + 1)) (hij : i.val ≤ j.val),
      (hvert i) ▸ (hvert j) ▸ σ₁.arr i j hij = σ₂.arr i j hij) :
    σ₁ = σ₂ := by
  cases σ₁ with
  | mk v₁ a₁ i₁ c₁ =>
    cases σ₂ with
    | mk v₂ a₂ i₂ c₂ =>
      have hv : v₁ = v₂ := funext hvert
      subst hv
      have ha : a₁ = a₂ := by
        funext i j hij
        exact harr i j hij
      subst ha
      rfl

private theorem prism_eq_general {C D : Cat} {F G : Functor C D} (τ : NatTrans F G)
    {m n₁ n₂ : Nat} (j₁ : Fin (n₁ + 1)) (j₂ : Fin (n₂ + 1))
    (σ₁ : NerveSimplex C n₁) (σ₂ : NerveSimplex C n₂)
    (φ₁ : Fin (m + 1) → Fin (n₁ + 2)) (φ₂ : Fin (m + 1) → Fin (n₂ + 2))
    (hφ₁ : ∀ a b, a.val ≤ b.val → (φ₁ a).val ≤ (φ₁ b).val)
    (hφ₂ : ∀ a b, a.val ≤ b.val → (φ₂ a).val ≤ (φ₂ b).val)
    (hside : ∀ a : Fin (m + 1), ((φ₁ a).val ≤ j₁.val ↔ (φ₂ a).val ≤ j₂.val))
    (hvert : ∀ a : Fin (m + 1), σ₁.vert (codegenFin j₁ (φ₁ a)) = σ₂.vert (codegenFin j₂ (φ₂ a)))
    (harr : ∀ (a b : Fin (m + 1)) (hab : a.val ≤ b.val),
      (hvert a) ▸ (hvert b) ▸ σ₁.arr (codegenFin j₁ (φ₁ a)) (codegenFin j₁ (φ₁ b)) (codegenFin_mono j₁ (hφ₁ a b hab)) =
        σ₂.arr (codegenFin j₂ (φ₂ a)) (codegenFin j₂ (φ₂ b)) (codegenFin_mono j₂ (hφ₂ a b hab))) :
    NerveSimplex.reindex φ₁ hφ₁ (prismSimplex τ n₁ j₁ σ₁) =
      NerveSimplex.reindex φ₂ hφ₂ (prismSimplex τ n₂ j₂ σ₂) := by
  have hobj : ∀ a : Fin (m + 1),
      prismVert F G j₁ σ₁ (φ₁ a) = prismVert F G j₂ σ₂ (φ₂ a) := fun a => by
    unfold prismVert
    by_cases h1 : (φ₁ a).val ≤ j₁.val
    · have h2 : (φ₂ a).val ≤ j₂.val := (hside a).mp h1
      rw [if_pos h1, if_pos h2, hvert a]
    · have h2 : ¬ (φ₂ a).val ≤ j₂.val := fun h => h1 ((hside a).mpr h)
      rw [if_neg h1, if_neg h2, hvert a]
  refine nerveSimplex_ext hobj (fun a b hab => ?_)
  dsimp only [NerveSimplex.reindex, prismSimplex]
  have htransport : ∀ {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
      (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂),
      hX ▸ hY ▸ f₁ = f₂ →
      (congrArg F.obj hX) ▸ (congrArg F.obj hY) ▸ F.map f₁ = F.map f₂ := by
    intro X₁ X₂ Y₁ Y₂ hX hY f₁ f₂ hf; subst hX; subst hY; subst hf; rfl
  have htransportG : ∀ {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
      (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂),
      hX ▸ hY ▸ f₁ = f₂ →
      (congrArg G.obj hX) ▸ (congrArg G.obj hY) ▸ G.map f₁ = G.map f₂ := by
    intro X₁ X₂ Y₁ Y₂ hX hY f₁ f₂ hf; subst hX; subst hY; subst hf; rfl
  have htransportFG : ∀ {X₁ X₂ Y₁ Y₂ : C.Obj} (hX : X₁ = X₂) (hY : Y₁ = Y₂)
      (f₁ : C.Hom X₁ Y₁) (f₂ : C.Hom X₂ Y₂),
      hX ▸ hY ▸ f₁ = f₂ →
      (congrArg F.obj hX) ▸ (congrArg G.obj hY) ▸ D.comp (G.map f₁) (τ.app X₁) =
        D.comp (G.map f₂) (τ.app X₂) := by
    intro X₁ X₂ Y₁ Y₂ hX hY f₁ f₂ hf; subst hX; subst hY; subst hf; rfl
  have hca := hside a
  have hcb := hside b
  unfold prismArr
  by_cases ha1 : (φ₁ a).val ≤ j₁.val
  · have ha2 : (φ₂ a).val ≤ j₂.val := hca.mp ha1
    by_cases hb1 : (φ₁ b).val ≤ j₁.val
    · have hb2 : (φ₂ b).val ≤ j₂.val := hcb.mp hb1
      simp only [dif_pos ha1, dif_pos hb1, dif_pos ha2, dif_pos hb2]
      have hcast : ∀ {a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ : D.Obj}
          (ha : a₁ = a₂) (hb : b₁ = b₂) (hp : p₁ = p₂) (hq : q₁ = q₂)
          (e1 : a₁ = p₁) (e2 : b₁ = q₁) (e3 : a₂ = p₂) (e4 : b₂ = q₂)
          (u : D.Hom a₁ b₁) (v : D.Hom a₂ b₂),
          ha ▸ hb ▸ u = v →
          hp ▸ hq ▸ (catHomCast e1 e2 u) = (catHomCast e3 e4 v) := by
        intro a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ ha hb hp hq e1 e2 e3 e4 u v huv
        subst ha; subst hb; subst hp; subst hq; subst e1; subst e2; exact huv
      exact hcast _ _ _ _ _ _ _ _ _ _ (htransport (hvert a) (hvert b) _ _ (harr a b hab))
    · have hb2 : ¬ (φ₂ b).val ≤ j₂.val := fun h => hb1 (hcb.mpr h)
      simp only [dif_pos ha1, dif_neg hb1, dif_pos ha2, dif_neg hb2]
      have hcast : ∀ {a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ : D.Obj}
          (ha : a₁ = a₂) (hb : b₁ = b₂) (hp : p₁ = p₂) (hq : q₁ = q₂)
          (e1 : a₁ = p₁) (e2 : b₁ = q₁) (e3 : a₂ = p₂) (e4 : b₂ = q₂)
          (u : D.Hom a₁ b₁) (v : D.Hom a₂ b₂),
          ha ▸ hb ▸ u = v →
          hp ▸ hq ▸ (catHomCast e1 e2 u) = (catHomCast e3 e4 v) := by
        intro a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ ha hb hp hq e1 e2 e3 e4 u v huv
        subst ha; subst hb; subst hp; subst hq; subst e1; subst e2; exact huv
      exact hcast _ _ _ _ _ _ _ _ _ _ (htransportFG (hvert a) (hvert b) _ _ (harr a b hab))
  · have ha2 : ¬ (φ₂ a).val ≤ j₂.val := fun h => ha1 (hca.mpr h)
    have hb1 : ¬ (φ₁ b).val ≤ j₁.val := by
      have := hφ₁ a b hab; omega
    have hb2 : ¬ (φ₂ b).val ≤ j₂.val := fun h => hb1 (hcb.mpr h)
    simp only [dif_neg ha1, dif_neg ha2]
    have hcast : ∀ {a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ : D.Obj}
        (ha : a₁ = a₂) (hb : b₁ = b₂) (hp : p₁ = p₂) (hq : q₁ = q₂)
        (e1 : a₁ = p₁) (e2 : b₁ = q₁) (e3 : a₂ = p₂) (e4 : b₂ = q₂)
        (u : D.Hom a₁ b₁) (v : D.Hom a₂ b₂),
        ha ▸ hb ▸ u = v →
        hp ▸ hq ▸ (catHomCast e1 e2 u) = (catHomCast e3 e4 v) := by
      intro a₁ a₂ b₁ b₂ p₁ p₂ q₁ q₂ ha hb hp hq e1 e2 e3 e4 u v huv
      subst ha; subst hb; subst hp; subst hq; subst e1; subst e2; exact huv
    exact hcast _ _ _ _ _ _ _ _ _ _ (htransportG (hvert a) (hvert b) _ _ (harr a b hab))

private def natTransHomotopy {C D : Cat} {F G : Functor C D} (τ : NatTrans F G) :
    SimpHomotopy (nerveMap G) (nerveMap F) where
  h := prismSimplex τ
  d0_h0 := fun n σ => by
    have hvert : ∀ a : Fin (n + 1),
        prismVert F G ⟨0, by omega⟩ σ (cofaceFin ⟨0, by omega⟩ a) = G.obj (σ.vert a) := fun a => by
      unfold prismVert
      have hcf : (cofaceFin ⟨0, by omega⟩ a).val = a.val + 1 := by
        simp only [cofaceFin_val]; split <;> omega
      have hneg : ¬ (cofaceFin ⟨0, by omega⟩ a).val ≤ 0 := by omega
      rw [if_neg hneg]
      have hcg : codegenFin ⟨0, by omega⟩ (cofaceFin ⟨0, by omega⟩ a) = a := by
        apply Fin.ext; simp only [codegenFin_val, hcf]; split <;> omega
      rw [hcg]
    refine nerveSimplex_ext hvert (fun a b hab => ?_)
    dsimp only [nerve, NerveSimplex.reindex, prismSimplex, nerveMap]
    have hcf : ∀ k : Fin (n + 1), (cofaceFin ⟨0, by omega⟩ k).val = k.val + 1 := fun k => by
      simp only [cofaceFin_val]; split <;> omega
    have hcg : ∀ k : Fin (n + 1), codegenFin ⟨0, by omega⟩ (cofaceFin ⟨0, by omega⟩ k) = k := fun k => by
      apply Fin.ext; simp only [codegenFin_val, hcf k]; split <;> omega
    have ha : ¬ (cofaceFin ⟨0, by omega⟩ a).val ≤ 0 := by rw [hcf]; omega
    unfold prismArr
    simp only [dif_neg ha]
    have haux : ∀ (x₁ x₂ : Fin (n + 1)) (hx : x₁ = a) (hy : x₂ = b) (hxy : x₁.val ≤ x₂.val)
        (e1 : G.obj (σ.vert x₁) = G.obj (σ.vert a)) (e2 : G.obj (σ.vert x₂) = G.obj (σ.vert b)),
        catHomCast e1 e2 (G.map (σ.arr x₁ x₂ hxy)) = G.map (σ.arr a b hab) := by
      intro x₁ x₂ hx hy hxy e1 e2; subst hx; subst hy; rfl
    exact haux _ _ (hcg a) (hcg b) _ _ _
  dlast_hlast := fun n σ => by
    have hvert : ∀ a : Fin (n + 1),
        prismVert F G ⟨n, by omega⟩ σ (cofaceFin ⟨n + 1, by omega⟩ a) = F.obj (σ.vert a) := fun a => by
      unfold prismVert
      have hcf : (cofaceFin ⟨n + 1, by omega⟩ a).val = a.val := by
        simp only [cofaceFin_val]; split <;> omega
      have hpos : (cofaceFin ⟨n + 1, by omega⟩ a).val ≤ n := by omega
      rw [if_pos hpos]
      have hcg : codegenFin ⟨n, by omega⟩ (cofaceFin ⟨n + 1, by omega⟩ a) = a := by
        apply Fin.ext; simp only [codegenFin_val, hcf]; split <;> omega
      rw [hcg]
    refine nerveSimplex_ext hvert (fun a b hab => ?_)
    dsimp only [nerve, NerveSimplex.reindex, prismSimplex, nerveMap]
    have hcf : ∀ k : Fin (n + 1), (cofaceFin ⟨n + 1, by omega⟩ k).val = k.val := fun k => by
      simp only [cofaceFin_val]; split <;> omega
    have hcg : ∀ k : Fin (n + 1), codegenFin ⟨n, by omega⟩ (cofaceFin ⟨n + 1, by omega⟩ k) = k := fun k => by
      apply Fin.ext; simp only [codegenFin_val, hcf k]; split <;> omega
    have ha : (cofaceFin ⟨n + 1, by omega⟩ a).val ≤ n := by rw [hcf]; omega
    have hb : (cofaceFin ⟨n + 1, by omega⟩ b).val ≤ n := by rw [hcf]; omega
    unfold prismArr
    simp only [dif_pos ha, dif_pos hb]
    have haux : ∀ (x₁ x₂ : Fin (n + 1)) (hx : x₁ = a) (hy : x₂ = b) (hxy : x₁.val ≤ x₂.val)
        (p₁ q₁ : D.Obj) (hp : p₁ = F.obj (σ.vert a)) (hq : q₁ = F.obj (σ.vert b))
        (e1 : F.obj (σ.vert x₁) = p₁) (e2 : F.obj (σ.vert x₂) = q₁),
        hp ▸ hq ▸ (catHomCast e1 e2 (F.map (σ.arr x₁ x₂ hxy))) = F.map (σ.arr a b hab) := by
      intro x₁ x₂ hx hy hxy p₁ q₁ hp hq e1 e2
      subst hx; subst hy; subst hp; subst hq; rfl
    exact haux _ _ (hcg a) (hcg b) _ _ _ _ _ _ _
  face_lt := fun n i j hij σ => by
    have hidx : ∀ a : Fin (n + 2),
        codegenFin j (cofaceFin i a) =
          cofaceFin ⟨i.val, by omega⟩ (codegenFin ⟨j.val - 1, by omega⟩ a) := fun a => by
      apply Fin.ext; simp only [codegenFin_val, cofaceFin_val]
      repeat (any_goals split)
      all_goals omega
    have hside : ∀ a : Fin (n + 2),
        ((cofaceFin i a).val ≤ j.val ↔ a.val ≤ j.val - 1) := fun a => by
      simp only [cofaceFin_val]; split <;> omega
    have hres := prism_eq_general τ j ⟨j.val - 1, by omega⟩ σ
      (NerveSimplex.reindex (cofaceFin ⟨i.val, by omega⟩) (fun _ _ hab => cofaceFin_mono _ hab) σ)
      (cofaceFin i) (fun a => a)
      (fun _ _ hab => cofaceFin_mono _ hab)
      (fun _ _ hab => hab)
      hside
      (fun a => congrArg σ.vert (hidx a))
      (fun a b hab => by
        have haux : ∀ {x₁ x₂ y₁ y₂ : Fin (n + 2)} (hx : x₁ = x₂) (hy : y₁ = y₂)
            (h1 : x₁.val ≤ y₁.val) (h2 : x₂.val ≤ y₂.val),
            (congrArg σ.vert hx) ▸ (congrArg σ.vert hy) ▸ σ.arr x₁ y₁ h1 = σ.arr x₂ y₂ h2 := by
          intro x₁ x₂ y₁ y₂ hx hy h1 h2; subst hx; subst hy; rfl
        exact haux (hidx a) (hidx b) _ _)
    have hid_re : NerveSimplex.reindex (fun a : Fin (n + 2) => a) (fun _ _ hab => hab)
        (prismSimplex τ n ⟨j.val - 1, by omega⟩
          ((nerve C).face n ⟨i.val, by omega⟩ σ)) =
        prismSimplex τ n ⟨j.val - 1, by omega⟩ ((nerve C).face n ⟨i.val, by omega⟩ σ) := by
      rfl
    exact hres.trans hid_re
  face_eq := fun n j σ => by
    have hidx : ∀ a : Fin (n + 2),
        codegenFin ⟨j.val + 1, by omega⟩ (cofaceFin ⟨j.val + 1, by omega⟩ a) =
          codegenFin ⟨j.val, by omega⟩ (cofaceFin ⟨j.val + 1, by omega⟩ a) := fun a => by
      apply Fin.ext; simp only [codegenFin_val, cofaceFin_val]
      repeat (any_goals split)
      all_goals omega
    have hside : ∀ a : Fin (n + 2),
        ((cofaceFin ⟨j.val + 1, by omega⟩ a).val ≤ j.val + 1 ↔
          (cofaceFin ⟨j.val + 1, by omega⟩ a).val ≤ j.val) := fun a => by
      simp only [cofaceFin_val]; split <;> omega
    exact prism_eq_general τ ⟨j.val + 1, by omega⟩ ⟨j.val, by omega⟩ σ σ
      (cofaceFin ⟨j.val + 1, by omega⟩) (cofaceFin ⟨j.val + 1, by omega⟩)
      (fun _ _ hab => cofaceFin_mono _ hab)
      (fun _ _ hab => cofaceFin_mono _ hab)
      hside
      (fun a => congrArg σ.vert (hidx a))
      (fun a b hab => by
        have haux : ∀ {x₁ x₂ y₁ y₂ : Fin (n + 2)} (hx : x₁ = x₂) (hy : y₁ = y₂)
            (h1 : x₁.val ≤ y₁.val) (h2 : x₂.val ≤ y₂.val),
            (congrArg σ.vert hx) ▸ (congrArg σ.vert hy) ▸ σ.arr x₁ y₁ h1 = σ.arr x₂ y₂ h2 := by
          intro x₁ x₂ y₁ y₂ hx hy h1 h2; subst hx; subst hy; rfl
        exact haux (hidx a) (hidx b) _ _)
  face_gt := fun n i j hij σ => by
    have hidx : ∀ a : Fin (n + 2),
        codegenFin j (cofaceFin i a) =
          cofaceFin ⟨i.val - 1, by omega⟩ (codegenFin ⟨j.val, by omega⟩ a) := fun a => by
      apply Fin.ext; simp only [codegenFin_val, cofaceFin_val]
      repeat (any_goals split)
      all_goals omega
    have hside : ∀ a : Fin (n + 2),
        ((cofaceFin i a).val ≤ j.val ↔ a.val ≤ j.val) := fun a => by
      simp only [cofaceFin_val]; split <;> omega
    have hres := prism_eq_general τ j ⟨j.val, by omega⟩ σ
      (NerveSimplex.reindex (cofaceFin ⟨i.val - 1, by omega⟩) (fun _ _ hab => cofaceFin_mono _ hab) σ)
      (cofaceFin i) (fun a => a)
      (fun _ _ hab => cofaceFin_mono _ hab)
      (fun _ _ hab => hab)
      hside
      (fun a => congrArg σ.vert (hidx a))
      (fun a b hab => by
        have haux : ∀ {x₁ x₂ y₁ y₂ : Fin (n + 2)} (hx : x₁ = x₂) (hy : y₁ = y₂)
            (h1 : x₁.val ≤ y₁.val) (h2 : x₂.val ≤ y₂.val),
            (congrArg σ.vert hx) ▸ (congrArg σ.vert hy) ▸ σ.arr x₁ y₁ h1 = σ.arr x₂ y₂ h2 := by
          intro x₁ x₂ y₁ y₂ hx hy h1 h2; subst hx; subst hy; rfl
        exact haux (hidx a) (hidx b) _ _)
    exact hres
  degen_le := fun n i j hij σ => by
    have hidx : ∀ a : Fin (n + 3),
        codegenFin j (codegenFin i a) =
          codegenFin ⟨i.val, by omega⟩ (codegenFin ⟨j.val + 1, by omega⟩ a) := fun a => by
      apply Fin.ext; simp only [codegenFin_val]
      repeat (any_goals split)
      all_goals omega
    have hside : ∀ a : Fin (n + 3),
        ((codegenFin i a).val ≤ j.val ↔ a.val ≤ j.val + 1) := fun a => by
      rw [codegenFin_val]; split <;> omega
    exact prism_eq_general τ j ⟨j.val + 1, by omega⟩ σ
      (NerveSimplex.reindex (codegenFin ⟨i.val, by omega⟩) (fun a b hab => codegenFin_mono _ hab) σ)
      (codegenFin i) (fun a => a)
      (fun a b hab => codegenFin_mono i hab)
      (fun _ _ hab => hab)
      hside
      (fun a => congrArg σ.vert (hidx a))
      (fun a b hab => by
        have haux : ∀ {x₁ x₂ y₁ y₂ : Fin (n + 1)} (hx : x₁ = x₂) (hy : y₁ = y₂)
            (h1 : x₁.val ≤ y₁.val) (h2 : x₂.val ≤ y₂.val),
            (congrArg σ.vert hx) ▸ (congrArg σ.vert hy) ▸ σ.arr x₁ y₁ h1 = σ.arr x₂ y₂ h2 := by
          intro x₁ x₂ y₁ y₂ hx hy h1 h2; subst hx; subst hy; rfl
        exact haux (hidx a) (hidx b) _ _)
  degen_gt := fun n i j hij σ => by
    have hidx : ∀ a : Fin (n + 3),
        codegenFin j (codegenFin i a) =
          codegenFin ⟨i.val - 1, by omega⟩ (codegenFin ⟨j.val, by omega⟩ a) := fun a => by
      apply Fin.ext; simp only [codegenFin_val]
      repeat (any_goals split)
      all_goals omega
    have hside : ∀ a : Fin (n + 3),
        ((codegenFin i a).val ≤ j.val ↔ a.val ≤ j.val) := fun a => by
      rw [codegenFin_val]; split <;> omega
    exact prism_eq_general τ j ⟨j.val, by omega⟩ σ
      (NerveSimplex.reindex (codegenFin ⟨i.val - 1, by omega⟩) (fun a b hab => codegenFin_mono _ hab) σ)
      (codegenFin i) (fun a => a)
      (fun a b hab => codegenFin_mono i hab)
      (fun _ _ hab => hab)
      hside
      (fun a => congrArg σ.vert (hidx a))
      (fun a b hab => by
        have haux : ∀ {x₁ x₂ y₁ y₂ : Fin (n + 1)} (hx : x₁ = x₂) (hy : y₁ = y₂)
            (h1 : x₁.val ≤ y₁.val) (h2 : x₂.val ≤ y₂.val),
            (congrArg σ.vert hx) ▸ (congrArg σ.vert hy) ▸ σ.arr x₁ y₁ h1 = σ.arr x₂ y₂ h2 := by
          intro x₁ x₂ y₁ y₂ hx hy h1 h2; subst hx; subst hy; rfl
        exact haux (hidx a) (hidx b) _ _)

private theorem part2_terminal_contractible :
    ∀ E : TwoCat, HasTerminal1 E →
      IsSimpHomotopyEquiv (toPointSimpMap (nerve (ho1Cat E))) := fun E hterm => by
  obtain ⟨t, ht⟩ := hterm
  let constF : Functor (ho1Cat E) (ho1Cat E) :=
    { obj := fun _ => t
      map := fun _ => Quot.mk _ (E.id t)
      map_id := fun _ => rfl
      map_comp := fun _ _ => (congrArg (Quot.mk _) (E.id_comp (E.id t))).symm }
  let incl : SimpMap pointSimpSet (nerve (ho1Cat E)) :=
    { fn := fun _ _ =>
        { vert := fun _ => t
          arr := fun _ _ _ => Quot.mk _ (E.id t)
          arr_id := fun _ => rfl
          arr_comp := fun _ _ _ _ _ => congrArg (Quot.mk _) (E.id_comp (E.id t)) }
      map_face := fun _ _ _ => rfl
      map_degen := fun _ _ _ => rfl }
  refine ⟨incl, ?_, ?_⟩
  · have hcomp : SimpMap.comp incl (toPointSimpMap (nerve (ho1Cat E))) = nerveMap constF :=
      simpMap_ext (fun _ _ => rfl)
    let τ : NatTrans (Functor.id (ho1Cat E)) constF :=
      { app := fun x => Quot.mk _ (Classical.choose (ht x))
        naturality := fun {x y} qf => by
          induction qf using Quot.ind with
          | _ f =>
            dsimp only [ho1Cat, Functor.id, constF]
            have hu := Classical.choose_spec (ht x)
            have h1 : E.comp (Classical.choose (ht y)) f = Classical.choose (ht x) := hu _
            have h2 : E.comp (E.id t) (Classical.choose (ht x)) = Classical.choose (ht x) :=
              E.id_comp _
            exact congrArg (Quot.mk _) (h1.trans h2.symm) }
    rw [hcomp, ← nerveMap_id (ho1Cat E)]
    exact SimpHomotopic.step (natTransHomotopy τ)
  · have hcomp : SimpMap.comp (toPointSimpMap (nerve (ho1Cat E))) incl = SimpMap.id pointSimpSet := by
      rfl
    rw [hcomp]
    exact SimpHomotopic.refl _

private theorem quillen_theorem_A_twoCat {C D : TwoCat} (F : TwoFunctor C D)
    (hterm : ∀ d : D.Obj, HasTerminal1 (laxSlice F d)) :
    IsSimpHomotopyEquiv (nerveMap (ho1Functor F)) := by
  -- For each d : D.Obj, pick a strict 1-terminal object T d = (R d, ε_d) of laxSlice F d.
  let T : ∀ d : D.Obj, LaxSliceObj F d := fun d => Classical.choose (hterm d)
  have hT : ∀ (d : D.Obj) (x : LaxSliceObj F d),
      ∃ u : LaxSliceHom x (T d), ∀ v : LaxSliceHom x (T d), v = u :=
    fun d => Classical.choose_spec (hterm d)
  let uniqHom : ∀ {d : D.Obj} (x : LaxSliceObj F d), LaxSliceHom x (T d) :=
    fun {d} x => Classical.choose (hT d x)
  have huniq : ∀ {d : D.Obj} (x : LaxSliceObj F d) (v : LaxSliceHom x (T d)),
      v = uniqHom x := fun {d} x => Classical.choose_spec (hT d x)
  -- For g : d₁ → d₂, push T d₁ into laxSlice F d₂ as (R d₁, g ∘ ε_{d₁}).
  let pushObj : ∀ {d₁ d₂ : D.Obj}, D.Hom d₁ d₂ → LaxSliceObj F d₂ :=
    fun g => { src := (T _).src, arr := D.comp g (T _).arr }
  let Rmap1 : ∀ {d₁ d₂ : D.Obj}, D.Hom d₁ d₂ → C.Hom (T d₁).src (T d₂).src :=
    fun g => (uniqHom (pushObj g)).map
  -- Key 2-categorical rigidity: any 2-cell β : g₁ ⇒ g₂ in D forces Rmap1 g₁ = Rmap1 g₂ literally!
  have hRmap1_2cell : ∀ {d₁ d₂ : D.Obj} {g₁ g₂ : D.Hom d₁ d₂},
      D.TwoCell g₁ g₂ → Rmap1 g₁ = Rmap1 g₂ := by
    intro d₁ d₂ g₁ g₂ β
    let u₂ : LaxSliceHom (pushObj g₂) (T d₂) := uniqHom (pushObj g₂)
    let u₁' : LaxSliceHom (pushObj g₁) (T d₂) :=
      { map := u₂.map
        cell := D.vcomp u₂.cell (D.hcomp β (D.vid (T d₁).arr)) }
    have heq : u₁' = uniqHom (pushObj g₁) := huniq (pushObj g₁) u₁'
    exact (congrArg LaxSliceHom.map heq).symm
  -- Rmap1 preserves identities strictly.
  have hRmap1_id : ∀ d : D.Obj, Rmap1 (D.id d) = C.id (T d).src := fun d => by
    let u_id : LaxSliceHom (pushObj (D.id d)) (T d) :=
      { map := C.id (T d).src
        cell := twoCellCast rfl rfl (D.id_comp (T d).arr).symm
          (by rw [F.map1_id, D.comp_id]) (D.vid (T d).arr) }
    have heq : u_id = uniqHom (pushObj (D.id d)) := huniq (pushObj (D.id d)) u_id
    exact (congrArg LaxSliceHom.map heq).symm
  -- Rmap1 preserves composition strictly.
  have hRmap1_comp : ∀ {d₁ d₂ d₃ : D.Obj} (g : D.Hom d₂ d₃) (f : D.Hom d₁ d₂),
      Rmap1 (D.comp g f) = C.comp (Rmap1 g) (Rmap1 f) := fun {d₁ d₂ d₃} g f => by
    let uf := uniqHom (pushObj f)
    let ug := uniqHom (pushObj g)
    let ucomp : LaxSliceHom (pushObj (D.comp g f)) (T d₃) :=
      { map := C.comp ug.map uf.map
        cell :=
          let c1 : D.TwoCell (D.comp g (D.comp f (T d₁).arr))
              (D.comp g (D.comp (T d₂).arr (F.map1 uf.map))) :=
            D.hcomp (D.vid g) uf.cell
          let c2 : D.TwoCell (D.comp (D.comp g (T d₂).arr) (F.map1 uf.map))
              (D.comp (D.comp (T d₃).arr (F.map1 ug.map)) (F.map1 uf.map)) :=
            D.hcomp ug.cell (D.vid (F.map1 uf.map))
          let c1' := twoCellCast rfl rfl (D.assoc g f (T d₁).arr).symm
            (D.assoc g (T d₂).arr (F.map1 uf.map)).symm c1
          let c12 := D.vcomp c2 c1'
          twoCellCast rfl rfl rfl
            (by rw [D.assoc, ← F.map1_comp]) c12 }
    have heq : ucomp = uniqHom (pushObj (D.comp g f)) := huniq (pushObj (D.comp g f)) ucomp
    exact (congrArg LaxSliceHom.map heq).symm
  -- Descend R to a 1-functor Ho₁(D) → Ho₁(C).
  let R : Functor (ho1Cat D) (ho1Cat C) :=
    { obj := fun d => (T d).src
      map := Quot.lift (fun g => Quot.mk _ (Rmap1 g))
        (fun _ _ ⟨β⟩ => congrArg (Quot.mk _) (hRmap1_2cell β))
      map_id := fun d => congrArg (Quot.mk _) (hRmap1_id d)
      map_comp := fun qg qf => by
        induction qg using Quot.ind with
        | _ g =>
          induction qf using Quot.ind with
          | _ f => exact congrArg (Quot.mk _) (hRmap1_comp g f) }
  -- Unit natural transformation η : id_{Ho₁(C)} ⇒ R ∘ Ho₁(F).
  let idSlice : ∀ c : C.Obj, LaxSliceObj F (F.obj c) :=
    fun c => { src := c, arr := D.id (F.obj c) }
  let η : NatTrans (Functor.id (ho1Cat C)) (Functor.comp R (ho1Functor F)) :=
    { app := fun c => Quot.mk _ (uniqHom (idSlice c)).map
      naturality := fun {c₁ c₂} qf => by
        induction qf using Quot.ind with
        | _ f =>
          dsimp only [ho1Cat] at c₁ c₂ f
          dsimp only [ho1Cat, Functor.id, Functor.comp, ho1Functor, R]
          let u₁ := uniqHom (idSlice c₁)
          let u₂ := uniqHom (idSlice c₂)
          let uf := uniqHom (pushObj (F.map1 f))
          let lhsHom : LaxSliceHom { src := c₁, arr := F.map1 f } (T (F.obj c₂)) :=
            { map := C.comp u₂.map f
              cell := twoCellCast rfl rfl (D.id_comp (F.map1 f))
                (by rw [D.assoc, ← F.map1_comp])
                (D.hcomp u₂.cell (D.vid (F.map1 f))) }
          let rhsHom : LaxSliceHom { src := c₁, arr := F.map1 f } (T (F.obj c₂)) :=
            { map := C.comp uf.map u₁.map
              cell :=
                let c1 := D.hcomp (D.vid (F.map1 f)) u₁.cell
                let c2 := D.hcomp uf.cell (D.vid (F.map1 u₁.map))
                let c1' := twoCellCast rfl rfl (D.comp_id (F.map1 f))
                  (D.assoc (F.map1 f) (T (F.obj c₁)).arr (F.map1 u₁.map)).symm c1
                twoCellCast rfl rfl rfl (by rw [D.assoc, ← F.map1_comp]) (D.vcomp c2 c1') }
          have hl : lhsHom = uniqHom { src := c₁, arr := F.map1 f } := huniq _ lhsHom
          have hr : rhsHom = uniqHom { src := c₁, arr := F.map1 f } := huniq _ rhsHom
          exact congrArg (Quot.mk _) (congrArg LaxSliceHom.map (hl.trans hr.symm)) }
  -- Counit natural transformation ε : Ho₁(F) ∘ R ⇒ id_{Ho₁(D)}.
  let ε : NatTrans (Functor.comp (ho1Functor F) R) (Functor.id (ho1Cat D)) :=
    { app := fun d => Quot.mk _ (T d).arr
      naturality := fun {d₁ d₂} qg => by
        induction qg using Quot.ind with
        | _ g =>
          dsimp only [ho1Cat, Functor.id, Functor.comp, ho1Functor, R]
          exact (Quot.sound ⟨(uniqHom (pushObj g)).cell⟩).symm }
  refine ⟨nerveMap R, ?_, ?_⟩
  · rw [← nerveMap_comp, ← nerveMap_id (ho1Cat C)]
    exact SimpHomotopic.step (natTransHomotopy η)
  · rw [← nerveMap_comp, ← nerveMap_id (ho1Cat D)]
    exact SimpHomotopic.symm (SimpHomotopic.step (natTransHomotopy ε))

private theorem part3_equivariant_quillen_A :
    ∀ (G : Grp) (C D : TwoCat) (actC : TwoCatAction G C) (actD : TwoCatAction G D)
      (F : EquivTwoFunctor G actC actD),
      (∀ (H : Subgroup G) (d : FixedObj actD H),
        HasTerminal1 (laxSlice (fixedFunctor F H) d)) →
      ∀ H : Subgroup G,
        IsSimpHomotopyEquiv (nerveMap (ho1Functor (fixedFunctor F H))) :=
  fun _ _ _ _ _ F hterm H => quillen_theorem_A_twoCat (fixedFunctor F H) (hterm H)

/-! ## Part 4: Non-Trivial ℤ/2-Equivariant 2-Categorical Witness -/

private inductive WitObj : Type where
  | bot : WitObj
  | left : WitObj
  | right : WitObj
  | apex : WitObj

private def WitHom : WitObj → WitObj → Type
  | .bot, .bot => PUnit
  | .bot, .left => Bool
  | .bot, .right => Bool
  | .bot, .apex => PUnit
  | .left, .left => PUnit
  | .left, .apex => PUnit
  | .right, .right => PUnit
  | .right, .apex => PUnit
  | .apex, .apex => PUnit
  | _, _ => Empty

private def witId : ∀ x : WitObj, WitHom x x
  | .bot => PUnit.unit
  | .left => PUnit.unit
  | .right => PUnit.unit
  | .apex => PUnit.unit

private def witComp : ∀ {x y z : WitObj}, WitHom y z → WitHom x y → WitHom x z
  | .bot, .bot, .bot, _, _ => PUnit.unit
  | .bot, .bot, .left, g, _ => g
  | .bot, .bot, .right, g, _ => g
  | .bot, .bot, .apex, _, _ => PUnit.unit
  | .bot, .left, .left, _, f => f
  | .bot, .left, .apex, _, _ => PUnit.unit
  | .bot, .right, .right, _, f => f
  | .bot, .right, .apex, _, _ => PUnit.unit
  | .bot, .apex, .apex, _, _ => PUnit.unit
  | .left, .left, .left, _, _ => PUnit.unit
  | .left, .left, .apex, _, _ => PUnit.unit
  | .left, .apex, .apex, _, _ => PUnit.unit
  | .right, .right, .right, _, _ => PUnit.unit
  | .right, .right, .apex, _, _ => PUnit.unit
  | .right, .apex, .apex, _, _ => PUnit.unit
  | .apex, .apex, .apex, _, _ => PUnit.unit
  | .bot, .left, .bot, g, _ => nomatch g
  | .bot, .left, .right, g, _ => nomatch g
  | .bot, .right, .bot, g, _ => nomatch g
  | .bot, .right, .left, g, _ => nomatch g
  | .bot, .apex, .bot, g, _ => nomatch g
  | .bot, .apex, .left, g, _ => nomatch g
  | .bot, .apex, .right, g, _ => nomatch g
  | .left, .bot, _, _, f => nomatch f
  | .left, .left, .bot, g, _ => nomatch g
  | .left, .left, .right, g, _ => nomatch g
  | .left, .right, _, _, f => nomatch f
  | .left, .apex, .bot, g, _ => nomatch g
  | .left, .apex, .left, g, _ => nomatch g
  | .left, .apex, .right, g, _ => nomatch g
  | .right, .bot, _, _, f => nomatch f
  | .right, .left, _, _, f => nomatch f
  | .right, .right, .bot, g, _ => nomatch g
  | .right, .right, .left, g, _ => nomatch g
  | .right, .apex, .bot, g, _ => nomatch g
  | .right, .apex, .left, g, _ => nomatch g
  | .right, .apex, .right, g, _ => nomatch g
  | .apex, .bot, _, _, f => nomatch f
  | .apex, .left, _, _, f => nomatch f
  | .apex, .right, _, _, f => nomatch f
  | .apex, .apex, .bot, g, _ => nomatch g
  | .apex, .apex, .left, g, _ => nomatch g
  | .apex, .apex, .right, g, _ => nomatch g

private def WitTwoCell : ∀ {x y : WitObj}, WitHom x y → WitHom x y → Type
  | .bot, .left, f, g => PLift (f = true → g = true)
  | .bot, .right, f, g => PLift (f = true → g = true)
  | _, _, _, _ => PUnit

private def witVid : ∀ {x y : WitObj} (f : WitHom x y), WitTwoCell f f
  | .bot, .left, _ => PLift.up (fun h => h)
  | .bot, .right, _ => PLift.up (fun h => h)
  | .bot, .bot, _ => PUnit.unit
  | .bot, .apex, _ => PUnit.unit
  | .left, .bot, _ => PUnit.unit
  | .left, .left, _ => PUnit.unit
  | .left, .right, _ => PUnit.unit
  | .left, .apex, _ => PUnit.unit
  | .right, .bot, _ => PUnit.unit
  | .right, .left, _ => PUnit.unit
  | .right, .right, _ => PUnit.unit
  | .right, .apex, _ => PUnit.unit
  | .apex, .bot, _ => PUnit.unit
  | .apex, .left, _ => PUnit.unit
  | .apex, .right, _ => PUnit.unit
  | .apex, .apex, _ => PUnit.unit

private def witVcomp : ∀ {x y : WitObj} {f g h : WitHom x y},
    WitTwoCell g h → WitTwoCell f g → WitTwoCell f h
  | .bot, .left, _, _, _, β, α => PLift.up (fun hf => β.down (α.down hf))
  | .bot, .right, _, _, _, β, α => PLift.up (fun hf => β.down (α.down hf))
  | .bot, .bot, _, _, _, _, _ => PUnit.unit
  | .bot, .apex, _, _, _, _, _ => PUnit.unit
  | .left, .bot, _, _, _, _, _ => PUnit.unit
  | .left, .left, _, _, _, _, _ => PUnit.unit
  | .left, .right, _, _, _, _, _ => PUnit.unit
  | .left, .apex, _, _, _, _, _ => PUnit.unit
  | .right, .bot, _, _, _, _, _ => PUnit.unit
  | .right, .left, _, _, _, _, _ => PUnit.unit
  | .right, .right, _, _, _, _, _ => PUnit.unit
  | .right, .apex, _, _, _, _, _ => PUnit.unit
  | .apex, .bot, _, _, _, _, _ => PUnit.unit
  | .apex, .left, _, _, _, _, _ => PUnit.unit
  | .apex, .right, _, _, _, _, _ => PUnit.unit
  | .apex, .apex, _, _, _, _, _ => PUnit.unit

private theorem witTwoCell_subsingleton {x y : WitObj} {f g : WitHom x y}
    (α β : WitTwoCell f g) : α = β := by
  cases x <;> cases y <;> cases α <;> cases β <;> rfl

private def witHcomp : ∀ {x y z : WitObj} {g₁ g₂ : WitHom y z} {f₁ f₂ : WitHom x y},
    WitTwoCell g₁ g₂ → WitTwoCell f₁ f₂ → WitTwoCell (witComp g₁ f₁) (witComp g₂ f₂)
  | .bot, .bot, .left, _, _, _, _, β, _ => β
  | .bot, .bot, .right, _, _, _, _, β, _ => β
  | .bot, .left, .left, _, _, _, _, _, α => α
  | .bot, .right, .right, _, _, _, _, _, α => α
  | .bot, .left, .right, g₁, _, _, _, _, _ => nomatch g₁
  | .bot, .right, .left, g₁, _, _, _, _, _ => nomatch g₁
  | .bot, .apex, .left, g₁, _, _, _, _, _ => nomatch g₁
  | .bot, .apex, .right, g₁, _, _, _, _, _ => nomatch g₁
  | .bot, _, .bot, _, _, _, _, _, _ => PUnit.unit
  | .bot, _, .apex, _, _, _, _, _, _ => PUnit.unit
  | .left, _, _, _, _, _, _, _, _ => PUnit.unit
  | .right, _, _, _, _, _, _, _, _ => PUnit.unit
  | .apex, _, _, _, _, _, _, _, _ => PUnit.unit

private def witTwoCat : TwoCat where
  Obj := WitObj
  Hom := WitHom
  id := witId
  comp := witComp
  id_comp := fun {x y} f => by cases x <;> cases y <;> cases f <;> rfl
  comp_id := fun {x y} f => by cases x <;> cases y <;> cases f <;> rfl
  assoc := fun {w x y z} h g f => by
    cases w <;> cases x <;> cases y <;> cases z <;> cases h <;> cases g <;> cases f <;> rfl
  TwoCell := WitTwoCell
  vid := witVid
  vcomp := witVcomp
  vid_vcomp := fun α => witTwoCell_subsingleton _ _
  vcomp_vid := fun α => witTwoCell_subsingleton _ _
  vassoc := fun _ _ _ => witTwoCell_subsingleton _ _
  hcomp := witHcomp
  hcomp_vid := fun _ _ => witTwoCell_subsingleton _ _
  interchange := fun _ _ _ _ => witTwoCell_subsingleton _ _
  hcomp_id_left := fun _ => witTwoCell_subsingleton _ _
  hcomp_id_right := fun _ => witTwoCell_subsingleton _ _
  hcomp_assoc := fun _ _ _ => witTwoCell_subsingleton _ _

private def witSwapObj : WitObj → WitObj
  | .bot => .bot
  | .left => .right
  | .right => .left
  | .apex => .apex

private def witSwapHom : ∀ {x y : WitObj}, WitHom x y → WitHom (witSwapObj x) (witSwapObj y)
  | .bot, .bot, u => u
  | .bot, .left, b => b
  | .bot, .right, b => b
  | .bot, .apex, u => u
  | .left, .left, u => u
  | .left, .apex, u => u
  | .right, .right, u => u
  | .right, .apex, u => u
  | .apex, .apex, u => u
  | .left, .bot, e => nomatch e
  | .left, .right, e => nomatch e
  | .right, .bot, e => nomatch e
  | .right, .left, e => nomatch e
  | .apex, .bot, e => nomatch e
  | .apex, .left, e => nomatch e
  | .apex, .right, e => nomatch e

private def witSwapCell : ∀ {x y : WitObj} {f g : WitHom x y},
    WitTwoCell f g → WitTwoCell (witSwapHom f) (witSwapHom g)
  | .bot, .left, _, _, α => α
  | .bot, .right, _, _, α => α
  | .bot, .bot, _, _, _ => PUnit.unit
  | .bot, .apex, _, _, _ => PUnit.unit
  | .left, .bot, _, _, _ => PUnit.unit
  | .left, .left, _, _, _ => PUnit.unit
  | .left, .right, _, _, _ => PUnit.unit
  | .left, .apex, _, _, _ => PUnit.unit
  | .right, .bot, _, _, _ => PUnit.unit
  | .right, .left, _, _, _ => PUnit.unit
  | .right, .right, _, _, _ => PUnit.unit
  | .right, .apex, _, _, _ => PUnit.unit
  | .apex, .bot, _, _, _ => PUnit.unit
  | .apex, .left, _, _, _ => PUnit.unit
  | .apex, .right, _, _, _ => PUnit.unit
  | .apex, .apex, _, _, _ => PUnit.unit

private def witSwapFunctor : TwoFunctor witTwoCat witTwoCat where
  obj := witSwapObj
  map1 := witSwapHom
  map1_id := fun x => by cases x <;> rfl
  map1_comp := fun {x y z} g f => by
    cases x <;> cases y <;> cases z <;> cases g <;> cases f <;> rfl
  map2 := witSwapCell
  map2_vid := fun _ => witTwoCell_subsingleton _ _
  map2_vcomp := fun _ _ => witTwoCell_subsingleton _ _
  map2_hcomp := fun _ _ => witTwoCell_subsingleton _ _

private theorem witHom_apex_subsingleton (x : WitObj) (u v : WitHom x .apex) : u = v := by
  cases x <;> cases u <;> cases v <;> rfl

private def witAction : TwoCatAction z2Grp witTwoCat where
  act := fun b => match b with
    | true => witSwapFunctor
    | false => TwoFunctor.id witTwoCat
  act_one := rfl
  act_mul := fun a b => by
    cases a <;> cases b
    · rfl
    · rfl
    · rfl
    · refine twoFunctor_ext (fun x => by cases x <;> rfl) (fun {x y} f => ?_) (fun {x y} {f g} α => ?_)
      · cases x <;> cases y <;> cases f <;> rfl
      · cases x <;> cases y <;> cases α <;> rfl

private def unitTwoCat : TwoCat where
  Obj := PUnit
  Hom := fun _ _ => PUnit
  id := fun _ => PUnit.unit
  comp := fun _ _ => PUnit.unit
  id_comp := fun _ => rfl
  comp_id := fun _ => rfl
  assoc := fun _ _ _ => rfl
  TwoCell := fun _ _ => PUnit
  vid := fun _ => PUnit.unit
  vcomp := fun _ _ => PUnit.unit
  vid_vcomp := fun _ => rfl
  vcomp_vid := fun _ => rfl
  vassoc := fun _ _ _ => rfl
  hcomp := fun _ _ => PUnit.unit
  hcomp_vid := fun _ _ => rfl
  interchange := fun _ _ _ _ => rfl
  hcomp_id_left := fun _ => rfl
  hcomp_id_right := fun _ => rfl
  hcomp_assoc := fun _ _ _ => rfl

private def unitAction : TwoCatAction z2Grp unitTwoCat where
  act := fun _ => TwoFunctor.id unitTwoCat
  act_one := rfl
  act_mul := fun _ _ => rfl

private def witToUnit : EquivTwoFunctor z2Grp witAction unitAction where
  toTwoFunctor :=
    { obj := fun _ => PUnit.unit
      map1 := fun _ => PUnit.unit
      map1_id := fun _ => rfl
      map1_comp := fun _ _ => rfl
      map2 := fun _ => PUnit.unit
      map2_vid := fun _ => rfl
      map2_vcomp := fun _ _ => rfl
      map2_hcomp := fun _ _ => rfl }
  equiv := fun g => by
    cases g <;> exact twoFunctor_ext (fun _ => rfl) (fun _ => rfl) (fun _ => rfl)

private theorem part4_witness :
    ∃ (C D : TwoCat) (actC : TwoCatAction z2Grp C) (actD : TwoCatAction z2Grp D)
      (F : EquivTwoFunctor z2Grp actC actD),
      (∃ x : C.Obj, (actC.act true).obj x ≠ x) ∧
      (∃ (x y : C.Obj) (f g : C.Hom x y), f ≠ g ∧ Nonempty (C.TwoCell f g)) ∧
      (∀ (H : Subgroup z2Grp) (d : FixedObj actD H),
        HasTerminal1 (laxSlice (fixedFunctor F H) d)) := by
  refine ⟨witTwoCat, unitTwoCat, witAction, unitAction, witToUnit, ?_, ?_, ?_⟩
  · exact ⟨WitObj.left, fun h => by cases h⟩
  · exact ⟨WitObj.bot, WitObj.left, false, true, fun h => Bool.noConfusion h,
      ⟨PLift.up (fun h => by cases h)⟩⟩
  · intro H d
    let apexFixed : FixedObj witAction H :=
      { val := WitObj.apex
        fixed := fun h _ => by cases h <;> rfl }
    let t : LaxSliceObj (fixedFunctor witToUnit H) d :=
      { src := apexFixed
        arr :=
          { val := PUnit.unit
            fixed := fun h _ => by cases h <;> rfl } }
    refine ⟨t, fun x => ?_⟩
    let toApex : FixedHom x.src apexFixed :=
      { val := match x.src.val with
          | .bot => PUnit.unit
          | .left => PUnit.unit
          | .right => PUnit.unit
          | .apex => PUnit.unit
        fixed := fun h _ => witHom_apex_subsingleton x.src.val _ _ }
    let u : LaxSliceHom x t :=
      { map := toApex
        cell :=
          { val := PUnit.unit
            fixed := fun _ _ => rfl } }
    refine ⟨u, fun v => ?_⟩
    refine laxSliceHom_ext ?_ (fixedTwoCell_ext rfl)
    exact fixedHom_ext (witHom_apex_subsingleton x.src.val _ _)

/-! ## Complete Solution -/

theorem OMA.solution : type_of% @OMA.S_mo_377136.main :=
  ⟨part1_fixed_lax_slice, part2_terminal_contractible, part3_equivariant_quillen_A, part4_witness⟩
