import OMAStatements.S_mo_127881

open OMA.S_mo_127881 CategoryTheory Opposite

namespace OMA.P127881

variable {P : ObjectProperty TopCat.{0}}

theorem htpic_refl {X Y : P.FullSubcategory} (f : X ⟶ Y) : Htpic f f :=
  ContinuousMap.Homotopic.refl _

theorem htpic_symm {X Y : P.FullSubcategory} {f g : X ⟶ Y} (h : Htpic f g) : Htpic g f :=
  ContinuousMap.Homotopic.symm h

theorem htpic_trans {X Y : P.FullSubcategory} {f g k : X ⟶ Y} (h : Htpic f g) (h' : Htpic g k) :
    Htpic f k :=
  ContinuousMap.Homotopic.trans h h'

theorem htpic_pre {X Y Z : P.FullSubcategory} (u : X ⟶ Y) {f g : Y ⟶ Z} (h : Htpic f g) :
    Htpic (u ≫ f) (u ≫ g) :=
  ContinuousMap.Homotopic.comp h (ContinuousMap.Homotopic.refl u.hom.hom)

/-- Homotopy classes of maps. -/
def hs (X Y : P.FullSubcategory) : Setoid (X ⟶ Y) :=
  ⟨Htpic, htpic_refl, htpic_symm, htpic_trans⟩

theorem iso_of_htpic_id {X : TopCat.{0}} (f : X ⟶ X)
    (h : ContinuousMap.Homotopic f.hom (𝟙 X : X ⟶ X).hom) (n : ℕ) :
    ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).map f = 𝟙 _ := by
  obtain ⟨H⟩ := h
  have H' : TopCat.Homotopy f (𝟙 X) := H
  have := H'.congr_homologyMap_singularChainComplexFunctor (ModuleCat.of ℚ ℚ) n
  refine Eq.trans this ?_
  exact ((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj
      (ModuleCat.of ℚ ℚ)).map_id X

/-- The cylinder on `X`. -/
abbrev Cyl (X : TopCat.{0}) : TopCat.{0} := TopCat.of (unitInterval × X)

def cylPr (X : TopCat.{0}) : Cyl X ⟶ X := TopCat.ofHom ⟨fun p => p.2, continuous_snd⟩

def cylIn (X : TopCat.{0}) (t : unitInterval) : X ⟶ Cyl X :=
  TopCat.ofHom ⟨fun x => (t, x), by fun_prop⟩

theorem cylIn_pr (X : TopCat.{0}) (t : unitInterval) : cylIn X t ≫ cylPr X = 𝟙 X := rfl

theorem cyl_htpic (X : TopCat.{0}) :
    ContinuousMap.Homotopic (cylPr X ≫ cylIn X 0).hom (𝟙 (Cyl X) : Cyl X ⟶ Cyl X).hom :=
  ⟨{ toFun := fun q => (q.1 * q.2.1, q.2.2)
     continuous_toFun := by fun_prop
     map_zero_left := fun q => by
       show ((0 : unitInterval) * q.1, q.2) = ((0 : unitInterval), q.2)
       rw [zero_mul]
     map_one_left := fun q => by
       show ((1 : unitInterval) * q.1, q.2) = q
       rw [one_mul] }⟩

theorem cylPr_rational (X : TopCat.{0}) : IsRationalEquiv (cylPr X) := by
  intro n
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{0} ℚ) n).obj (ModuleCat.of ℚ ℚ)
  refine ⟨F.map (cylIn X 0), ?_, ?_⟩
  · have h := iso_of_htpic_id _ (cyl_htpic X) n
    exact (F.map_comp _ _).symm.trans h
  · refine (F.map_comp _ _).symm.trans ?_
    rw [cylIn_pr]
    exact F.map_id X

theorem cyl_mem (hP : HomotopyClosed P) (X : P.FullSubcategory) : P (Cyl X.obj) := by
  refine hP X.obj _ ⟨⟨(cylIn X.obj 0).hom, (cylPr X.obj).hom, ?_, ?_⟩⟩ X.property
  · exact ContinuousMap.Homotopic.refl _
  · exact cyl_htpic X.obj

section
variable {D : Type 1} [Category.{1} D] (γ : P.FullSubcategory ⥤ D)
  [γ.IsLocalization (rationalEquivs P)]

theorem map_eq_of_htpic (hP : HomotopyClosed P) {X Y : P.FullSubcategory} (f g : X ⟶ Y)
    (h : Htpic f g) : γ.map f = γ.map g := by
  obtain ⟨H⟩ := h
  let C : P.FullSubcategory := ⟨Cyl X.obj, cyl_mem hP X⟩
  let pr : C ⟶ X := ObjectProperty.homMk (cylPr X.obj)
  let i0 : X ⟶ C := ObjectProperty.homMk (cylIn X.obj 0)
  let i1 : X ⟶ C := ObjectProperty.homMk (cylIn X.obj 1)
  let K : C ⟶ Y := ObjectProperty.homMk (TopCat.ofHom H.toContinuousMap)
  have hpr : IsIso (γ.map pr) :=
    Localization.inverts γ (rationalEquivs P) pr (cylPr_rational X.obj)
  have e0 : i0 ≫ pr = 𝟙 X := rfl
  have e1 : i1 ≫ pr = 𝟙 X := rfl
  have e : γ.map i0 = γ.map i1 := by
    rw [← cancel_mono (γ.map pr), ← γ.map_comp, ← γ.map_comp, e0, e1]
  have k0 : i0 ≫ K = f := by
    apply ObjectProperty.hom_ext
    ext x
    exact H.map_zero_left x
  have k1 : i1 ≫ K = g := by
    apply ObjectProperty.hom_ext
    ext x
    exact H.map_one_left x
  rw [← k0, ← k1, γ.map_comp, γ.map_comp, e]

/-- The functor of homotopy classes of maps to `Z`. -/
def cls (Z : P.FullSubcategory) : P.FullSubcategoryᵒᵖ ⥤ Type 1 where
  obj X := ULift.{1} (Quotient (hs X.unop Z))
  map u := TypeCat.ofHom fun a =>
    ⟨Quotient.map (sa := hs _ Z) (sb := hs _ Z) (fun f => u.unop ≫ f)
      (fun _ _ h => htpic_pre u.unop h) a.down⟩
  map_id X := by
    ext ⟨a⟩
    induction a using Quotient.inductionOn with | _ f
    rfl
  map_comp u v := by
    ext ⟨a⟩
    induction a using Quotient.inductionOn with | _ f
    rfl

theorem cls_inverts {Z : P.FullSubcategory} (hZ : IsRationalSpace Z) :
    (rationalEquivs P).op.IsInvertedBy (cls Z) := by
  intro B A w hw
  rw [isIso_iff_bijective]
  obtain ⟨hs1, hi1⟩ := hZ _ _ w.unop hw
  constructor
  · rintro ⟨a⟩ ⟨b⟩ hab
    induction a using Quotient.inductionOn with | _ f
    induction b using Quotient.inductionOn with | _ g
    have h1 := congrArg ULift.down hab
    have h2 : Htpic (w.unop ≫ f) (w.unop ≫ g) := Quotient.exact (s := hs _ Z) h1
    exact congrArg ULift.up (Quotient.sound (s := hs _ Z) (hi1 f g h2))
  · rintro ⟨a⟩
    induction a using Quotient.inductionOn with | _ f
    obtain ⟨b, hb⟩ := hs1 f
    exact ⟨⟨Quotient.mk (hs _ Z) b⟩, congrArg ULift.up (Quotient.sound (s := hs _ Z) hb)⟩

/-- The class of a map. -/
def mkc {X Z : P.FullSubcategory} (f : X ⟶ Z) : (cls Z).obj (op X) := ⟨Quotient.mk (hs X Z) f⟩

theorem mkc_eq {X Z : P.FullSubcategory} {f g : X ⟶ Z} (h : mkc f = mkc g) : Htpic f g :=
  Quotient.exact (s := hs X Z) (congrArg ULift.down h)

theorem cls_map {X Y Z : P.FullSubcategory} (u : X ⟶ Y) (f : Y ⟶ Z) :
    (cls Z).map u.op (mkc f) = mkc (u ≫ f) := rfl

theorem htpic_of_map_eq {Z : P.FullSubcategory} (hZ : IsRationalSpace Z) {X : P.FullSubcategory}
    (f g : X ⟶ Z) (h : γ.map f = γ.map g) : Htpic f g := by
  have h1 : (cls Z).map f.op = (cls Z).map g.op := by
    have h2 : (γ.op ⋙ Localization.lift (cls Z) (cls_inverts hZ) γ.op).map f.op =
        (γ.op ⋙ Localization.lift (cls Z) (cls_inverts hZ) γ.op).map g.op := by
      show (Localization.lift (cls Z) (cls_inverts hZ) γ.op).map (γ.map f).op =
        (Localization.lift (cls Z) (cls_inverts hZ) γ.op).map (γ.map g).op
      rw [h]
    have e := Localization.fac (cls Z) (cls_inverts hZ) γ.op
    rw [← cancel_epi (e.hom.app (op Z)), ← e.hom.naturality, ← e.hom.naturality, h2]
  have h3 : (cls Z).map f.op (mkc (𝟙 Z)) = (cls Z).map g.op (mkc (𝟙 Z)) := by rw [h1]
  rw [cls_map, cls_map, Category.comp_id, Category.comp_id] at h3
  exact mkc_eq h3

/-- The class of a map goes to its image under the localization functor. -/
def toHom (hP : HomotopyClosed P) (Z : P.FullSubcategory) :
    cls Z ⟶ γ.op ⋙ yoneda.obj (γ.obj Z) where
  app X := TypeCat.ofHom fun a =>
    Quotient.lift (s := hs X.unop Z) (fun f => γ.map f)
      (fun f g h => map_eq_of_htpic γ hP f g h) a.down
  naturality X Y u := by
    ext ⟨a⟩
    induction a using Quotient.inductionOn with | _ f
    exact γ.map_comp u.unop f

theorem exists_rep (hP : HomotopyClosed P) {Z : P.FullSubcategory} (hZ : IsRationalSpace Z)
    {X : P.FullSubcategory} (φ : γ.obj X ⟶ γ.obj Z) : ∃ h : X ⟶ Z, φ = γ.map h := by
  let W := (rationalEquivs P).op
  let F' := Localization.lift (cls Z) (cls_inverts hZ) γ.op
  let Y' : Dᵒᵖ ⥤ Type 1 := yoneda.obj (γ.obj Z)
  letI l1 : Localization.Lifting γ.op W (cls Z) F' :=
    Localization.liftingLift (cls Z) (cls_inverts hZ) γ.op
  letI l2 : Localization.Lifting γ.op W (γ.op ⋙ Y') Y' := ⟨Iso.refl _⟩
  let e : γ.op ⋙ F' ≅ cls Z := l1.iso
  let σ : F' ⟶ Y' := Localization.liftNatTrans γ.op W (cls Z) (γ.op ⋙ Y') F' Y' (toHom γ hP Z)
  have hσ : ∀ (X : P.FullSubcategory) (y : F'.obj (op (γ.obj X))),
      σ.app (op (γ.obj X)) y = (toHom γ hP Z).app (op X) (e.hom.app (op X) y) := by
    intro X y
    have h1 : σ.app (op (γ.obj X)) = e.hom.app (op X) ≫ (toHom γ hP Z).app (op X) ≫
        𝟙 ((γ.op ⋙ Y').obj (op X)) :=
      Localization.liftNatTrans_app γ.op W (cls Z) (γ.op ⋙ Y') F' Y' (toHom γ hP Z) (op X)
    rw [h1, Category.comp_id]
    rfl
  let a : F'.obj (op (γ.obj Z)) := e.inv.app (op Z) (mkc (𝟙 Z))
  have ha : σ.app (op (γ.obj Z)) a = 𝟙 (γ.obj Z) := by
    rw [hσ]
    have h2 : e.hom.app (op Z) a = mkc (𝟙 Z) :=
      ConcreteCategory.congr_hom (e.inv_hom_id_app (op Z)) (mkc (𝟙 Z))
    rw [h2]
    exact γ.map_id Z
  have hn : σ.app (op (γ.obj X)) (F'.map φ.op a) = φ := by
    have h3 : σ.app (op (γ.obj X)) (F'.map φ.op a) = Y'.map φ.op (σ.app (op (γ.obj Z)) a) :=
      ConcreteCategory.congr_hom (σ.naturality φ.op) a
    rw [h3, ha]
    exact Category.comp_id φ
  rw [hσ] at hn
  obtain ⟨b, hb⟩ : ∃ b, b = e.hom.app (op X) (F'.map φ.op a) := ⟨_, rfl⟩
  rw [← hb] at hn
  obtain ⟨b⟩ := b
  induction b using Quotient.inductionOn with | _ h
  exact ⟨h, hn.symm⟩

end

end OMA.P127881

open OMA.P127881 in
theorem OMA.solution : type_of% @OMA.S_mo_127881.main := by
  intro P hP D _ γ _
  refine ⟨fun X Y f g h => map_eq_of_htpic γ hP f g h, fun Y Z η hη hZ => ?_⟩
  have hi : IsIso (γ.map η) := Localization.inverts γ (rationalEquivs P) η hη
  refine ⟨fun X f g => ⟨fun h => ?_, fun h => ?_⟩, fun X φ => ⟨exists_rep γ hP hZ _, ?_⟩, hi⟩
  · apply htpic_of_map_eq γ hZ
    rw [γ.map_comp, γ.map_comp, h]
  · have h1 := map_eq_of_htpic γ hP _ _ h
    rw [γ.map_comp, γ.map_comp] at h1
    exact (cancel_mono (γ.map η)).1 h1
  · intro h h' e e'
    exact htpic_of_map_eq γ hZ h h' (e.symm.trans e')
