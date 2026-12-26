import OMAStatements.S_mo_508650

open CategoryTheory Bicategory Pseudofunctor.StrongTrans Opposite Bicategory.Opposite OMA.S_mo_508650

namespace P508650

section laws
variable {A : Type} [Bicategory.{0, 0} A] (F : Pseudofunctor A Cat.{0, 0})

theorem law1 {a b c : A} {f f' : a ⟶ b} (η : f ⟶ f') (g : b ⟶ c) :
    F.map₂ (η ▷ g) ≫ (F.mapComp f' g).hom = (F.mapComp f g).hom ≫ F.map₂ η ▷ F.map g := by
  simp

theorem law2 {a b c : A} (f : a ⟶ b) {g g' : b ⟶ c} (η : g ⟶ g') :
    F.map₂ (f ◁ η) ≫ (F.mapComp f g').hom = (F.mapComp f g).hom ≫ F.map f ◁ F.map₂ η := by
  simp

theorem law3 {a b : A} (f : a ⟶ b) :
    (F.mapComp f (𝟙 b)).hom ≫ F.map f ◁ (F.mapId b).hom =
      F.map₂ (ρ_ f).hom ≫ (ρ_ (F.map f)).inv := by
  simp

theorem law4 {a b c d : A} (f : a ⟶ b) (g : b ⟶ c) (h : c ⟶ d) :
    (F.mapComp f (g ≫ h)).hom ≫ F.map f ◁ (F.mapComp g h).hom =
      F.map₂ (α_ f g h).inv ≫ (F.mapComp (f ≫ g) h).hom ≫ (F.mapComp f g).hom ▷ F.map h ≫
        (α_ (F.map f) (F.map g) (F.map h)).hom := by
  have e := F.map₂_associator f g h
  have j : F.map₂ (α_ f g h).hom ≫ F.map₂ (α_ f g h).inv = 𝟙 _ := by
    rw [← F.map₂_comp, Iso.hom_inv_id, F.map₂_id]
  have hi : IsIso (F.map₂ (α_ f g h).hom) := ⟨F.map₂ (α_ f g h).inv, j, by
    rw [← F.map₂_comp, Iso.inv_hom_id, F.map₂_id]⟩
  rw [← cancel_epi (F.map₂ (α_ f g h).hom), ← Category.assoc (F.map₂ (α_ f g h).hom)
    (F.map₂ (α_ f g h).inv), j, Category.id_comp, e]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [← Bicategory.whiskerLeft_comp, Iso.inv_hom_id, Bicategory.whiskerLeft_id, Category.comp_id]

theorem aux3 {C : Type} [Category.{0} C] {a b : C} (u : a ⟶ b) : u ≫ 𝟙 b = u ≫ 𝟙 b ≫ 𝟙 b := by
  simp

theorem aux4 {C : Type} [Category.{0} C] {a b c d : C} (u : a ⟶ b) (v : b ⟶ c) (w : c ⟶ d) :
    u ≫ v ≫ w ≫ 𝟙 d = u ≫ 𝟙 b ≫ v ≫ 𝟙 c ≫ w ≫ 𝟙 d := by
  simp

end laws

section yoneda
variable {B : Type} [Bicategory.{0, 0} B]

/-- The component functors of the transformation given by an element x. -/
def comp (F : Psh B) {c : B} (x : F.obj (op c)) (a : Bᵒᵖ) : (unop a ⟶ c) ⥤ F.obj a where
  obj f := (F.map f.op).toFunctor.obj x
  map η := (F.map₂ (op2 η)).toNatTrans.app x
  map_id f := congrArg (fun t => t.toNatTrans.app x) (F.map₂_id f.op)
  map_comp f g := congrArg (fun t => t.toNatTrans.app x) (F.map₂_comp (op2 f) (op2 g))

/-- The transformation from a representable presheaf given by an element x. -/
def elt (F : Psh B) {c : B} (x : F.obj (op c)) : yoneda₀ c ⟶ F where
  app a := (comp F x a).toCatHom
  naturality {a b} g := Cat.Hom.isoMk (NatIso.ofComponents
    (fun f => (Cat.Hom.toNatIso (F.mapComp f.op g)).app x) (fun {f f'} η =>
      congrArg (fun t => t.toNatTrans.app x) (law1 F (op2 η) g)))
  naturality_naturality := by
    intro a b g g' η
    ext f
    exact congrArg (fun t => t.toNatTrans.app x) (law2 F (Quiver.Hom.op f) η)
  naturality_id := by
    intro a
    ext f
    refine (congrArg (fun t => t.toNatTrans.app x) (law3 F (Quiver.Hom.op f))).trans ?_
    exact aux3 ((F.map₂ (ρ_ (Quiver.Hom.op f)).hom).toNatTrans.app x)
  naturality_comp := by
    intro a b d g h
    ext f
    refine (congrArg (fun t => t.toNatTrans.app x) (law4 F (Quiver.Hom.op f) g h)).trans ?_
    exact aux4 ((F.map₂ (α_ (Quiver.Hom.op f) g h).inv).toNatTrans.app x)
      ((F.mapComp (Quiver.Hom.op f ≫ g) h).hom.toNatTrans.app x)
      ((F.map h).toFunctor.map ((F.mapComp (Quiver.Hom.op f) g).hom.toNatTrans.app x))

/-- The modification given by an arrow of elements. -/
def eltMap (F : Psh B) {c : B} {x y : F.obj (op c)} (p : x ⟶ y) : elt F x ⟶ elt F y where
  as := {
    app a := NatTrans.toCatHom₂ (F := comp F x a) (G := comp F y a)
      { app := fun f => (F.map f.op).toFunctor.map p
        naturality := fun f g η => ((F.map₂ (op2 η)).toNatTrans.naturality p).symm }
    naturality := by
      intro a b g
      ext f
      exact (F.mapComp (Quiver.Hom.op f) g).hom.toNatTrans.naturality p }

theorem thin (D : Psh B) (hD : IsDiscreteObj D) {c : B} {x y : D.obj (op c)} (p q : x ⟶ y) :
    p = q := by
  have h : eltMap D p = eltMap D q := (hD _ _ _).1.elim _ _
  have h1 : (D.map (𝟙 (op c))).toFunctor.map p = (D.map (𝟙 (op c))).toFunctor.map q :=
    congrArg (fun t => (t.as.app (op c)).toNatTrans.app (𝟙 c)) h
  have n1 := (D.mapId (op c)).hom.toNatTrans.naturality p
  have n2 := (D.mapId (op c)).hom.toNatTrans.naturality q
  rw [h1] at n1
  have n3 := n1.symm.trans n2
  exact (cancel_epi ((Cat.Hom.toNatIso (D.mapId (op c))).app x).hom).1 n3

end yoneda

theorem rep_discrete {C : Type} [Category.{0} C] (c : LocallyDiscrete C) :
    IsDiscreteObj (yoneda₀ c : Psh (LocallyDiscrete C)) := by
  intro X f g
  have key : ∀ (b : (LocallyDiscrete C)ᵒᵖ) (u v : unop b ⟶ c) (p q : u ⟶ v), p = q :=
    fun b u v p q => Subsingleton.elim p q
  have sub : ∀ (f g : X ⟶ (yoneda₀ c : Psh (LocallyDiscrete C))) (a b : f ⟶ g), a = b := by
    intro f g a b
    ext s x
    exact key s _ _ _ _
  refine ⟨⟨sub f g⟩, fun a => ?_⟩
  have inv1 : ∀ (b : (LocallyDiscrete C)ᵒᵖ) (u v : unop b ⟶ c) (_ : u ⟶ v), Nonempty (v ⟶ u) :=
    fun b u v p => ⟨eqToHom (LocallyDiscrete.eq_of_hom p).symm⟩
  let d : g ⟶ f := { as := {
      app := fun b => NatTrans.toCatHom₂ (F := (g.app b).toFunctor) (G := (f.app b).toFunctor)
        { app := fun x => (inv1 b _ _ ((a.as.app b).toNatTrans.app x)).some
          naturality := fun _ _ _ => key b _ _ _ _ }
      naturality := by
        intro s t r
        ext x
        exact key t _ _ _ _ } }
  exact ⟨d, sub _ _ _ _, sub _ _ _ _⟩

theorem part1 (C : Type) [Category.{0} C] : DiscreteDetects (Psh (LocallyDiscrete C)) := by
  intro X Y f g a b h
  ext s x
  obtain ⟨c⟩ := s
  have h0 := h _ (elt X x) (rep_discrete c)
  have h1 : (a.as.app (op c)).toNatTrans.app ((X.map (𝟙 (op c))).toFunctor.obj x) =
      (b.as.app (op c)).toNatTrans.app ((X.map (𝟙 (op c))).toFunctor.obj x) :=
    congrArg (fun t => (t.as.app (op c)).toNatTrans.app (𝟙 c)) h0
  let i := (Cat.Hom.toNatIso (X.mapId (op c))).app x
  have n1 := (a.as.app (op c)).toNatTrans.naturality i.hom
  have n2 := (b.as.app (op c)).toNatTrans.naturality i.hom
  have n3 := n1.trans ((congrArg (fun t => t ≫ (g.app (op c)).toFunctor.map i.hom) h1).trans n2.symm)
  exact (cancel_epi ((f.app (op c)).toFunctor.mapIso i).hom).1 n3

/-- The generating 2-cell. -/
def gen : (Pt.Cell.one : Pt.pt ⟶ Pt.pt) ⟶ (Pt.Cell.one : Pt.pt ⟶ Pt.pt) := (1 : ℕ)

theorem part2 : ¬ DiscreteDetects (Psh Pt) := by
  intro H
  have h := H _ _ _ _ ((postcomposing₂ Pt.pt Pt.pt).map (X := Pt.Cell.one) (Y := Pt.Cell.one) (1 : ℕ))
    ((postcomposing₂ Pt.pt Pt.pt).map (X := Pt.Cell.one) (Y := Pt.Cell.one) (0 : ℕ)) (by
      intro D h hD
      ext s d
      exfalso
      obtain ⟨⟨⟩⟩ := s
      let e := @op2 Pt _ Pt.pt Pt.pt Pt.Cell.one Pt.Cell.one gen
      have n := congrArg (fun t => t.toNatTrans.app d) (h.naturality_naturality e)
      have t : (D.map₂ e).toNatTrans.app d = 𝟙 _ := thin D hD _ _
      let q := @Quiver.Hom.op Pt _ Pt.pt Pt.pt Pt.Cell.one
      let u : ℕ := (h.app (op Pt.pt)).toFunctor.map ((D.map₂ e).toNatTrans.app d)
      let v : ℕ := (h.naturality q).hom.toNatTrans.app d
      have n' : u + v = v + 1 := n
      have z : u = 0 := (congrArg (h.app (op Pt.pt)).toFunctor.map t).trans
        ((h.app (op Pt.pt)).toFunctor.map_id _)
      omega)
  have h1 : (1 : ℕ) = 0 := congrArg (fun t => (t.as.app (op Pt.pt)).toNatTrans.app Pt.Cell.one) h
  exact absurd h1 one_ne_zero

section inv
universe w v u w' v' u'

theorem wl_iso {K : Type u} [Bicategory.{w, v} K] {X Y Z : K} {f f' : X ⟶ Y} (θ : f ≅ f')
    {g g' : Y ⟶ Z} {a b : g ⟶ g'} (h : f ◁ a = f ◁ b) : f' ◁ a = f' ◁ b := by
  rw [← cancel_epi (θ.hom ▷ g), ← whisker_exchange, ← whisker_exchange, h]

theorem wl_id {K : Type u} [Bicategory.{w, v} K] {Y Z : K}
    {g g' : Y ⟶ Z} {a b : g ⟶ g'} (h : 𝟙 Y ◁ a = 𝟙 Y ◁ b) : a = b := by
  simpa using h

theorem wl_eq {K : Type u} [Bicategory.{w, v} K] {X Y Z : K} (e : X ≌ Y)
    {g g' : Y ⟶ Z} {a b : g ⟶ g'} (h : e.hom ◁ a = e.hom ◁ b) : a = b := by
  apply wl_id
  apply wl_iso e.counit
  rw [comp_whiskerLeft, comp_whiskerLeft, h]

theorem wr_eq {K : Type u} [Bicategory.{w, v} K] {X Y Z : K} (e : X ≌ Y)
    {g g' : Z ⟶ X} (a : g ⟶ g') :
    a = (ρ_ g).inv ≫ g ◁ e.unit.hom ≫ (α_ g e.hom e.inv).inv ≫ (a ▷ e.hom) ▷ e.inv ≫
      (α_ g' e.hom e.inv).hom ≫ g' ◁ e.unit.inv ≫ (ρ_ g').hom := by
  have h : (α_ g e.hom e.inv).inv ≫ (a ▷ e.hom) ▷ e.inv ≫ (α_ g' e.hom e.inv).hom =
      a ▷ (e.hom ≫ e.inv) := by simp
  have h2 : g ◁ e.unit.hom ≫ a ▷ (e.hom ≫ e.inv) ≫ g' ◁ e.unit.inv = a ▷ 𝟙 X := by
    rw [whisker_exchange_assoc, ← whiskerLeft_comp, Iso.hom_inv_id, whiskerLeft_id,
      Category.comp_id]
  calc a = (ρ_ g).inv ≫ a ▷ 𝟙 X ≫ (ρ_ g').hom := by simp
    _ = _ := by rw [← h2, ← h]; simp only [Category.assoc]

theorem disc_equiv {K : Type u} [Bicategory.{w, v} K] {X Y : K} (e : X ≌ Y)
    (hY : IsDiscreteObj Y) : IsDiscreteObj X := by
  intro Z f g
  refine ⟨⟨fun a b => ?_⟩, fun a => ?_⟩
  · rw [wr_eq e a, wr_eq e b, (hY _ _ _).1.elim (a ▷ e.hom) (b ▷ e.hom)]
  · have := (hY _ _ _).2 (a ▷ e.hom)
    rw [wr_eq e a]
    infer_instance

theorem part3 (K : Type u) [Bicategory.{w, v} K] (K' : Type u') [Bicategory.{w', v'} K']
    (P : Pseudofunctor K K') (hP : IsBiequivalence P) (H : DiscreteDetects K') :
    DiscreteDetects K := by
  intro X Y f g a b h
  have := hP.1 X Y
  apply (P.mapFunctor X Y).map_injective
  change P.map₂ a = P.map₂ b
  apply H
  intro D' h' hD'
  obtain ⟨D, ⟨e⟩⟩ := hP.2 D'
  have hPD := disc_equiv e hD'
  have hD : IsDiscreteObj D := by
    intro Z u v
    have := hP.1 Z D
    refine ⟨⟨fun s t => (P.mapFunctor Z D).map_injective ((hPD _ _ _).1.elim _ _)⟩, fun s => ?_⟩
    have : IsIso ((P.mapFunctor Z D).map s) := (hPD _ _ _).2 _
    exact isIso_of_reflects_iso s (P.mapFunctor Z D)
  have := hP.1 D X
  let k := (P.mapFunctor D X).objPreimage (e.hom ≫ h')
  let θ : P.map k ≅ e.hom ≫ h' := (P.mapFunctor D X).objObjPreimageIso (e.hom ≫ h')
  have h1 := congrArg P.map₂ (h D k hD)
  have h2 : P.map k ◁ P.map₂ a = P.map k ◁ P.map₂ b := by
    simpa using h1
  have h3 := wl_iso θ h2
  rw [comp_whiskerLeft, comp_whiskerLeft] at h3
  apply wl_eq e
  simpa using h3

end inv

end P508650

theorem OMA.solution : type_of% @OMA.S_mo_508650.main := by
  refine ⟨P508650.part1, P508650.part2, ?_, ?_⟩
  · intro K _ K' _ P hP H
    exact P508650.part3 K K' P hP H
  · rintro C _ ⟨P, hP⟩
    exact P508650.part2 (P508650.part3 _ _ P hP (P508650.part1 C))
