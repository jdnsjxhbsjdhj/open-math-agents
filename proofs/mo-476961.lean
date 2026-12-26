import OMAStatements.S_mo_476961
import Mathlib

open CategoryTheory Limits MonoidalCategory Opposite OMA.S_mo_476961

universe w v₁ v₂ u₁ u₂

namespace A476961

/-- The poset `0 < 1`, as the opposite of a small category. -/
abbrev J : Type w := (ULift.{w} (Fin 2))ᵒᵖ

abbrev K : Type w := J.{w}ᵒᵖ

def q : K.{w} ⥤ Fin 2 := unopUnop _ ⋙ (show Monotone (ULift.down : ULift.{w} (Fin 2) → Fin 2) from
  fun _ _ h => h).functor

def k0 : K.{w} := op (op ⟨0⟩)
def k1 : K.{w} := op (op ⟨1⟩)
def ar : k0.{w} ⟶ k1.{w} :=
  (homOfLE (show (⟨0⟩ : ULift.{w} (Fin 2)) ≤ ⟨1⟩ from by
    change (0 : Fin 2) ≤ 1; decide)).op.op

section Abstract

variable {X : Type u₁} [Category.{v₁} X] {Y : Type u₂} [Category.{v₂} Y]

/-- The diagram of a morphism. -/
def dia {x x' : X} (γ : x ⟶ x') : K.{w} ⥤ X := q ⋙ ComposableArrows.mk₁ γ

lemma dia_ar {x x' : X} (γ : x ⟶ x') : (dia.{w} γ).map ar = γ := rfl

/-- Being an equivalence on maximal subgroupoids. -/
def CoreEq (Φ : X ⥤ Y) : Prop :=
  (∀ y, ∃ x, Nonempty (Φ.obj x ≅ y)) ∧
    (∀ x x' (e : Φ.obj x ≅ Φ.obj x'), ∃ f : x ≅ x', Φ.map f.hom = e.hom) ∧
    ∀ x x' (f g : x ≅ x'), Φ.map f.hom = Φ.map g.hom → f = g

lemma coreEq_of (Φ : X ⥤ Y) (h : Φ.core.IsEquivalence) : CoreEq Φ := by
  refine ⟨fun y => ?_, fun x x' e => ?_, fun x x' f g hfg => ?_⟩
  · obtain ⟨x, ⟨e⟩⟩ := h.essSurj.mem_essImage ⟨y⟩
    exact ⟨x.of, ⟨(Core.inclusion Y).mapIso e⟩⟩
  · obtain ⟨f, hf⟩ := h.full.map_surjective (X := ⟨x⟩) (Y := ⟨x'⟩) ⟨e⟩
    exact ⟨f.iso, congrArg (fun t => t.iso.hom) hf⟩
  · have := h.faithful.map_injective (X := ⟨x⟩) (Y := ⟨x'⟩) (a₁ := ⟨f⟩) (a₂ := ⟨g⟩)
      (congrArg CoreHom.mk (Iso.ext hfg))
    exact congrArg CoreHom.iso this

lemma equiv_of_coreEq (Φ : X ⥤ Y) (h : CoreEq Φ)
    (hK : CoreEq ((Functor.whiskeringRight K.{w} X Y).obj Φ)) : Φ.IsEquivalence := by
  obtain ⟨h1, h2, h3⟩ := h
  obtain ⟨g1, g2, -⟩ := hK
  have hid : ∀ x (f : x ≅ x), Φ.map f.hom = 𝟙 _ → f = Iso.refl _ := fun x f hf =>
    h3 _ _ f (Iso.refl _) (hf.trans (Φ.map_id x).symm)
  have hfaith : Φ.Faithful := by
    refine ⟨fun {x x' γ γ'} hγ => ?_⟩
    let e : ComposableArrows.mk₁ γ ⋙ Φ ≅ ComposableArrows.mk₁ γ' ⋙ Φ :=
      ComposableArrows.isoMk₁ (Iso.refl _) (Iso.refl _) (by
        change Φ.map γ ≫ 𝟙 _ = 𝟙 _ ≫ Φ.map γ'
        rw [Category.comp_id, Category.id_comp, hγ])
    let e' : dia.{w} γ ⋙ Φ ≅ dia.{w} γ' ⋙ Φ := Functor.isoWhiskerLeft q e
    obtain ⟨f, hf⟩ := g2 (dia γ) (dia γ') e'
    have h0 : f.app k0 = Iso.refl _ := hid x (f.app k0) (NatTrans.congr_app hf k0)
    have h1 : f.app k1 = Iso.refl _ := hid x' (f.app k1) (NatTrans.congr_app hf k1)
    have h0' : f.hom.app k0 = 𝟙 _ := congrArg Iso.hom h0
    have h1' : f.hom.app k1 = 𝟙 _ := congrArg Iso.hom h1
    have hn := f.hom.naturality ar.{w}
    rw [h0', h1', dia_ar, dia_ar] at hn
    exact (Category.comp_id _).symm.trans (hn.trans (Category.id_comp _))
  have hfull : Φ.Full := by
    refine ⟨fun {x x'} g => ?_⟩
    obtain ⟨D, ⟨e⟩⟩ := g1 (dia g)
    obtain ⟨f0, hf0⟩ := h2 (D.obj k0) x (e.app k0)
    obtain ⟨f1, hf1⟩ := h2 (D.obj k1) x' (e.app k1)
    refine ⟨f0.inv ≫ D.map ar ≫ f1.hom, ?_⟩
    have hn : Φ.map (D.map ar) ≫ e.hom.app k1 = e.hom.app k0 ≫ g := e.hom.naturality ar.{w}
    rw [Φ.map_comp, Φ.map_comp, hf1]
    refine (congrArg (Φ.map f0.inv ≫ ·) hn).trans ?_
    have key : ∀ z : Φ.obj (D.obj k0) ⟶ Φ.obj x, Φ.map f0.hom = z → ∀ g' : Φ.obj x ⟶ Φ.obj x',
        Φ.map f0.inv ≫ z ≫ g' = g' := by
      rintro _ rfl g'
      rw [← Category.assoc, ← Φ.map_comp, f0.inv_hom_id, Φ.map_id, Category.id_comp]
    exact key _ hf0 g
  exact { faithful := hfaith, full := hfull, essSurj := ⟨fun y => h1 y⟩ }

end Abstract

section Arrow

variable (C : PrSym.{w})

lemma ev_pres {L : Type w} [Category.{w} L] (k : K.{w}) :
    PreservesColimitsOfShape L ((evaluation K.{w} C.carrier).obj k) := by
  obtain ⟨κ, hκ, hC⟩ := IsLocallyPresentable.exists_cardinal.{w} C.carrier
  have : HasColimitsOfSize.{w, w} C.carrier := hC.toHasColimitsOfSize
  infer_instance

lemma ev_jointly {L : Type w} [Category.{w} L] {Z : Type (w + 1)} [Category.{w} Z]
    (G : Z ⥤ K.{w} ⥤ C.carrier)
    (h : ∀ k, PreservesColimitsOfShape L (G ⋙ (evaluation K.{w} C.carrier).obj k)) :
    PreservesColimitsOfShape L G :=
  preservesColimitsOfShape_of_evaluation G L h

lemma arr_left (X : K.{w} ⥤ C.carrier) : PreservesColimitsOfSize.{w, w} (tensorLeft X) := by
  refine ⟨fun {L} _ => ?_⟩
  refine ev_jointly C _ fun k => ?_
  have h1 := ev_pres C (L := L) k
  have h2 : PreservesColimitsOfShape L (tensorLeft (X.obj k)) := inferInstance
  have h3 : PreservesColimitsOfShape L
    ((evaluation K C.carrier).obj k ⋙ tensorLeft (X.obj k)) := comp_preservesColimitsOfShape _ _
  have : tensorLeft X ⋙ (evaluation K C.carrier).obj k ≅
      (evaluation K C.carrier).obj k ⋙ tensorLeft (X.obj k) :=
    NatIso.ofComponents fun _ => Iso.refl _
  exact preservesColimitsOfShape_of_natIso this.symm

lemma arr_right (X : K.{w} ⥤ C.carrier) : PreservesColimitsOfSize.{w, w} (tensorRight X) := by
  refine ⟨fun {L} _ => ?_⟩
  refine ev_jointly C _ fun k => ?_
  have h1 := ev_pres C (L := L) k
  have h2 : PreservesColimitsOfShape L (tensorRight (X.obj k)) := inferInstance
  have h3 : PreservesColimitsOfShape L
    ((evaluation K C.carrier).obj k ⋙ tensorRight (X.obj k)) := comp_preservesColimitsOfShape _ _
  have : tensorRight X ⋙ (evaluation K C.carrier).obj k ≅
      (evaluation K C.carrier).obj k ⋙ tensorRight (X.obj k) :=
    NatIso.ofComponents fun _ => Iso.refl _
  exact preservesColimitsOfShape_of_natIso this.symm

/-- The arrow category with the pointwise tensor product. -/
def arr : PrSym.{w} :=
  { carrier := K.{w} ⥤ C.carrier
    preservesLeft := arr_left C
    preservesRight := arr_right C }

variable {C} {A : PrSym.{w}}

open Functor.LaxMonoidal Functor.OplaxMonoidal

lemma eta_nat {F G : A.carrier ⥤ C.carrier} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G)
    (h : NatTrans.IsMonoidal τ) : τ.app (𝟙_ A.carrier) ≫ η G = η F := by
  rw [← cancel_epi (ε F), ← Category.assoc, NatTrans.IsMonoidal.unit (τ := τ)]
  simp

lemma delta_nat {F G : A.carrier ⥤ C.carrier} [F.Monoidal] [G.Monoidal] (τ : F ⟶ G)
    (h : NatTrans.IsMonoidal τ) (a b : A.carrier) :
    τ.app (a ⊗ b) ≫ δ G a b = δ F a b ≫ (τ.app a ⊗ₘ τ.app b) := by
  rw [← cancel_epi (μ F a b), ← Category.assoc, NatTrans.IsMonoidal.tensor (τ := τ)]
  simp

/-- The functor to the arrow category given by a diagram of functors. -/
def Lfun (D : K.{w} ⥤ SymFunctor A C) : A.carrier ⥤ (K.{w} ⥤ C.carrier) where
  obj a :=
    { obj := fun k => (D.obj k).F.obj a
      map := fun f => (D.map f).1.app a
      map_id := fun k => by rw [D.map_id]; rfl
      map_comp := fun f g => by rw [D.map_comp]; rfl }
  map g :=
    { app := fun k => (D.obj k).F.map g
      naturality := fun _ _ f => ((D.map f).1.naturality g).symm }
  map_id a := by ext k; exact (D.obj k).F.map_id a
  map_comp f g := by ext k; exact (D.obj k).F.map_comp f g

@[simp] lemma Lfun_obj_obj (D : K.{w} ⥤ SymFunctor A C) (a : A.carrier) (k : K.{w}) :
    ((Lfun D).obj a).obj k = (D.obj k).F.obj a := rfl

@[simp] lemma Lfun_obj_map (D : K.{w} ⥤ SymFunctor A C) (a : A.carrier) {k l : K.{w}} (f : k ⟶ l) :
    ((Lfun D).obj a).map f = (D.map f).1.app a := rfl

@[simp] lemma Lfun_map_app (D : K.{w} ⥤ SymFunctor A C) {a b : A.carrier} (g : a ⟶ b) (k : K.{w}) :
    ((Lfun D).map g).app k = (D.obj k).F.map g := rfl

/-- Its monoidal structure. -/
def Lbraided (D : K.{w} ⥤ SymFunctor A C) : (Lfun D).Braided where
  ε := { app := fun k => ε (D.obj k).F
         naturality := fun k l f => by
          have := (D.map f).2
          exact (Category.id_comp _).trans (NatTrans.IsMonoidal.unit (τ := (D.map f).1)).symm }
  η := { app := fun k => η (D.obj k).F
         naturality := fun k l f =>
          (eta_nat (D.map f).1 (D.map f).2).trans (Category.comp_id _).symm }
  μ a b := { app := fun k => μ (D.obj k).F a b
             naturality := fun k l f => by
              have := (D.map f).2
              exact (NatTrans.IsMonoidal.tensor (τ := (D.map f).1) a b).symm }
  δ a b := { app := fun k => δ (D.obj k).F a b
             naturality := fun k l f => delta_nat (D.map f).1 (D.map f).2 a b }
  μ_natural_left f b := by ext k; exact μ_natural_left (D.obj k).F f b
  μ_natural_right b f := by ext k; exact μ_natural_right (D.obj k).F b f
  associativity a b c := by ext k; exact associativity (D.obj k).F a b c
  left_unitality a := by ext k; exact left_unitality (D.obj k).F a
  right_unitality a := by ext k; exact right_unitality (D.obj k).F a
  δ_natural_left f b := by ext k; exact δ_natural_left (D.obj k).F f b
  δ_natural_right b f := by ext k; exact δ_natural_right (D.obj k).F b f
  oplax_associativity a b c := by ext k; exact oplax_associativity (D.obj k).F a b c
  oplax_left_unitality a := by ext k; exact oplax_left_unitality (D.obj k).F a
  oplax_right_unitality a := by ext k; exact oplax_right_unitality (D.obj k).F a
  ε_η := by ext k; exact Functor.Monoidal.ε_η (D.obj k).F
  η_ε := by ext k; exact Functor.Monoidal.η_ε (D.obj k).F
  μ_δ a b := by ext k; exact Functor.Monoidal.μ_δ (D.obj k).F a b
  δ_μ a b := by ext k; exact Functor.Monoidal.δ_μ (D.obj k).F a b
  braided a b := by ext k; exact Functor.LaxBraided.braided (F := (D.obj k).F) a b

lemma Lpreserves (D : K.{w} ⥤ SymFunctor A C) : PreservesColimitsOfSize.{w, w} (Lfun D) := by
  refine ⟨fun {L} _ => ?_⟩
  refine ev_jointly C _ fun k => ?_
  exact inferInstanceAs (PreservesColimitsOfShape L (D.obj k).F)

/-- The object of `Fun^{⊗,L}(A, Arr C)` given by a diagram. -/
def Lobj (D : K.{w} ⥤ SymFunctor A C) : SymFunctor A (arr C) :=
  @SymFunctor.mk A (arr C) (Lfun D) (Lbraided D) (Lpreserves D)

/-- The comparison of diagrams of functors with functors to diagrams. -/
def L : (K.{w} ⥤ SymFunctor A C) ⥤ SymFunctor A (arr C) where
  obj := Lobj
  map {D D'} τ := ⟨
    { app := fun a =>
        { app := fun k => (τ.app k).1.app a
          naturality := fun k l f => congrArg (fun t => t.1.app a) (τ.naturality f) }
      naturality := by
        intro a b g
        refine NatTrans.ext (funext fun k => ?_)
        exact (τ.app k).1.naturality g }, by
    constructor
    · refine NatTrans.ext (funext fun k => ?_)
      have := (τ.app k).2
      exact NatTrans.IsMonoidal.unit (τ := (τ.app k).1)
    · intro a b
      refine NatTrans.ext (funext fun k => ?_)
      have := (τ.app k).2
      exact NatTrans.IsMonoidal.tensor (τ := (τ.app k).1) a b⟩
  map_id _ := rfl
  map_comp _ _ := rfl

instance : (L (A := A) (C := C)).Faithful where
  map_injective {D D' τ τ'} h := by
    refine NatTrans.ext (funext fun k => Subtype.ext (NatTrans.ext (funext fun a => ?_)))
    exact NatTrans.congr_app (NatTrans.congr_app (congrArg Subtype.val h) a) k

instance : (L (A := A) (C := C)).Full where
  map_surjective {D D'} m := by
    refine ⟨{ app := fun k => ⟨{ app := fun a => NatTrans.app (m.1.app a) k
                                 naturality := fun a b g =>
                                  NatTrans.congr_app (m.1.naturality g) k }, ?_⟩
              naturality := fun k l f => Subtype.ext (NatTrans.ext (funext fun a =>
                NatTrans.naturality (m.1.app a) f)) }, rfl⟩
    have := m.2
    constructor
    · exact NatTrans.congr_app (NatTrans.IsMonoidal.unit (τ := m.1)) k
    · intro a b
      exact NatTrans.congr_app (NatTrans.IsMonoidal.tensor (τ := m.1) a b) k

/-- Evaluation is symmetric monoidal. -/
def evBraided (k : K.{w}) : ((evaluation K.{w} C.carrier).obj k).Braided where
  ε := 𝟙 _
  η := 𝟙 _
  μ _ _ := 𝟙 _
  δ _ _ := 𝟙 _
  braided X Y := (Category.id_comp _).trans (Category.comp_id _).symm

variable (C) in
/-- Evaluation as a symmetric monoidal functor. -/
def ev (k : K.{w}) : SymFunctor (arr C) C :=
  @SymFunctor.mk (arr C) C ((evaluation K.{w} C.carrier).obj k) (evBraided k)
    ⟨fun {_} _ => ev_pres C k⟩

variable (C) in
/-- Evaluation is natural. -/
def evMap {k l : K.{w}} (f : k ⟶ l) : ev C k ⟶ ev C l :=
  ⟨(evaluation K.{w} C.carrier).map f, by
    constructor
    · exact (Category.id_comp _)
    · intro X Y
      exact (Category.id_comp _).trans (Category.comp_id _).symm⟩

/-- The diagram given by a functor to the arrow category. -/
def Rdia (H : SymFunctor A (arr C)) : K.{w} ⥤ SymFunctor A C where
  obj k := (restrict H C).obj (ev C k)
  map f := (restrict H C).map (evMap C f)
  map_id k := Subtype.ext (NatTrans.ext (funext fun a => (H.F.obj a).map_id k))
  map_comp f g := Subtype.ext (NatTrans.ext (funext fun a => (H.F.obj a).map_comp f g))

/-- An isomorphism of symmetric monoidal functors from the identity on underlying functors. -/
def isoOfHom {A B : PrSym.{w}} {G H : SymFunctor A B} (α : G ⟶ H) (β : H ⟶ G)
    (h1 : α.1 ≫ β.1 = 𝟙 _) (h2 : β.1 ≫ α.1 = 𝟙 _) : G ≅ H :=
  ⟨α, β, Subtype.ext h1, Subtype.ext h2⟩

lemma L_Rdia (H : SymFunctor A (arr C)) : Nonempty (L.obj (Rdia H) ≅ H) := by
  have hε : ∀ k, NatTrans.app (ε (Lobj (Rdia H)).F) k = NatTrans.app (ε H.F) k := fun k =>
    Category.id_comp _
  have hμ : ∀ a b k, NatTrans.app (μ (Lobj (Rdia H)).F a b) k = NatTrans.app (μ H.F a b) k :=
    fun a b k => Category.id_comp _
  let t : (Lobj (Rdia H)).F ⟶ H.F :=
    { app := fun a =>
        { app := fun k => 𝟙 ((H.F.obj a).obj k)
          naturality := fun k l f => (Category.comp_id _).trans (Category.id_comp _).symm }
      naturality := by
        intro a b g
        refine NatTrans.ext (funext fun k => ?_)
        exact (Category.comp_id _).trans (Category.id_comp _).symm }
  let t' : H.F ⟶ (Lobj (Rdia H)).F :=
    { app := fun a =>
        { app := fun k => 𝟙 ((H.F.obj a).obj k)
          naturality := fun k l f => (Category.comp_id _).trans (Category.id_comp _).symm }
      naturality := by
        intro a b g
        refine NatTrans.ext (funext fun k => ?_)
        exact (Category.comp_id _).trans (Category.id_comp _).symm }
  refine ⟨isoOfHom ⟨t, ?_⟩ ⟨t', ?_⟩ ?_ ?_⟩
  · constructor
    · refine NatTrans.ext (funext fun k => ?_)
      exact (Category.comp_id _).trans (hε k)
    · intro a b
      refine NatTrans.ext (funext fun k => ?_)
      refine (Category.comp_id _).trans ((hμ a b k).trans ?_)
      refine Eq.trans ?_ (congrArg (· ≫ NatTrans.app (μ H.F a b) k)
        (MonoidalCategory.id_tensorHom_id ((H.F.obj a).obj k) ((H.F.obj b).obj k)).symm)
      exact (Category.id_comp _).symm
  · constructor
    · refine NatTrans.ext (funext fun k => ?_)
      exact (Category.comp_id _).trans (hε k).symm
    · intro a b
      refine NatTrans.ext (funext fun k => ?_)
      refine (Category.comp_id _).trans ((hμ a b k).symm.trans ?_)
      refine Eq.trans ?_ (congrArg (· ≫ NatTrans.app (μ (Lobj (Rdia H)).F a b) k)
        (MonoidalCategory.id_tensorHom_id ((H.F.obj a).obj k) ((H.F.obj b).obj k)).symm)
      exact (Category.id_comp _).symm
  · refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun k => ?_))
    exact Category.comp_id _
  · refine NatTrans.ext (funext fun a => NatTrans.ext (funext fun k => ?_))
    exact Category.comp_id _

end Arrow

section Pairs

variable {A B : PrSym.{w}} (C : PrSym.{w})

/-- Diagrams of pairs of functors as pairs of functors to the arrow category. -/
def M : (K.{w} ⥤ SymFunctor A C × SymFunctor B C) ⥤
    SymFunctor A (arr C) × SymFunctor B (arr C) :=
  ((Functor.whiskeringRight K.{w} _ _).obj (CategoryTheory.Prod.fst _ _) ⋙ L).prod'
    ((Functor.whiskeringRight K.{w} _ _).obj (CategoryTheory.Prod.snd _ _) ⋙ L)

instance : (M (A := A) (B := B) C).Faithful where
  map_injective {D D' τ τ'} h := by
    have h1 := L.map_injective (congrArg (fun t => t.1) h)
    have h2 := L.map_injective (congrArg (fun t => t.2) h)
    refine NatTrans.ext (funext fun k => ?_)
    exact Prod.ext (NatTrans.congr_app h1 k) (NatTrans.congr_app h2 k)

instance : (M (A := A) (B := B) C).Full where
  map_surjective {D D'} m := by
    obtain ⟨t1, ht1⟩ := L.map_surjective m.1
    obtain ⟨t2, ht2⟩ := L.map_surjective m.2
    refine ⟨{ app := fun k => (t1.app k, t2.app k)
              naturality := fun k l f => Prod.ext (t1.naturality f) (t2.naturality f) }, ?_⟩
    exact Prod.ext ht1 ht2

end Pairs

/-- The comparison functor of the arrow category is the functor on arrows. -/
lemma coreEq_arrow {A B T : PrSym.{w}} (i : SymFunctor A T) (j : SymFunctor B T) (C : PrSym.{w})
    (h : CoreEq (theta i j (arr C))) :
    CoreEq ((Functor.whiskeringRight K.{w} _ _).obj (theta i j C)) := by
  obtain ⟨h1, h2, h3⟩ := h
  let W := (Functor.whiskeringRight K.{w} _ _).obj (theta i j C)
  have hM : ∀ D : K.{w} ⥤ SymFunctor T C,
      (M C).obj (W.obj D) = (theta i j (arr C)).obj (L.obj D) := fun _ => rfl
  have hM' : ∀ {D D' : K.{w} ⥤ SymFunctor T C} (f : D ⟶ D'),
      (M C).map (W.map f) = (theta i j (arr C)).map (L.map f) := fun _ => rfl
  refine ⟨fun y => ?_, fun D D' e => ?_, fun D D' f g hfg => ?_⟩
  · obtain ⟨x, ⟨e⟩⟩ := h1 ((M C).obj y)
    obtain ⟨e'⟩ := L_Rdia x
    let e2 : (M C).obj (W.obj (Rdia x)) ≅ (M C).obj y :=
      eqToIso (hM _) ≪≫ (theta i j (arr C)).mapIso e' ≪≫ e
    exact ⟨Rdia x, ⟨(M C).preimageIso e2⟩⟩
  · obtain ⟨f, hf⟩ := h2 (L.obj D) (L.obj D') ((M C).mapIso e)
    refine ⟨L.preimageIso f, (M C).map_injective ?_⟩
    refine (hM' _).trans ?_
    rw [Functor.preimageIso_hom, L.map_preimage]
    exact hf
  · have h4 : (theta i j (arr C)).map (L.map f.hom) = (theta i j (arr C)).map (L.map g.hom) :=
      (hM' _).symm.trans ((congrArg (M C).map hfg).trans (hM' _))
    have h5 := h3 _ _ (L.mapIso f) (L.mapIso g) h4
    exact Iso.ext (L.map_injective (congrArg Iso.hom h5))

end A476961

theorem OMA.solution : type_of% @OMA.S_mo_476961.main := by
  intro A B T i j h C
  exact A476961.equiv_of_coreEq _ (A476961.coreEq_of _ (h C))
    (A476961.coreEq_arrow i j C (A476961.coreEq_of _ (h (A476961.arr C))))
