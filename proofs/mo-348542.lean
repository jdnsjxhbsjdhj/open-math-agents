import OMAStatements.S_mo_348542

open CategoryTheory MonoidalCategory OMA.S_mo_348542

namespace OMA.P348542

/-! Necessary conditions. -/

section nec
variable {C : Type*} [Category C] [MonoidalCategory C]

lemma unit_comm (f g : Aut (𝟙_ C)) : f * g = g * f := by
  have key : ∀ f g : 𝟙_ C ⟶ 𝟙_ C, f ≫ g = g ≫ f := by
    intro f g
    have hf : f = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ f) ≫ (λ_ (𝟙_ C)).hom := by
      rw [leftUnitor_naturality, Iso.inv_hom_id_assoc]
    have hg : g = (λ_ (𝟙_ C)).inv ≫ (g ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
      rw [unitors_equal, rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]
    have h1 : f ≫ g = (λ_ (𝟙_ C)).inv ≫ ((𝟙_ C ◁ f) ≫ (g ▷ 𝟙_ C)) ≫ (λ_ (𝟙_ C)).hom := by
      conv_lhs => rw [hf, hg]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    have h2 : g ≫ f = (λ_ (𝟙_ C)).inv ≫ ((g ▷ 𝟙_ C) ≫ (𝟙_ C ◁ f)) ≫ (λ_ (𝟙_ C)).hom := by
      conv_lhs => rw [hf, hg]
      simp only [Category.assoc, Iso.hom_inv_id_assoc]
    rw [h1, h2, whisker_exchange]
  apply Iso.ext
  exact key g.hom f.hom

/-- Tensoring with Y after X, when Y ⊗ X is the unit. -/
def undo {X Y : C} (e : Y ⊗ X ≅ 𝟙_ C) : 𝟭 C ≅ tensorLeft X ⋙ tensorLeft Y :=
  NatIso.ofComponents (fun Z => (λ_ Z).symm ≪≫ whiskerRightIso e.symm Z ≪≫ α_ Y X Z) (by
    intro Z W f
    simp only [Functor.id_obj, Functor.id_map, Functor.comp_obj, Functor.comp_map,
      Iso.trans_hom, Iso.symm_hom, whiskerRightIso_hom,
      Category.assoc]
    rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, associator_naturality_right]
    rfl)

lemma aut_inv [BraidedCategory C] {X Y : C} (e : X ⊗ Y ≅ 𝟙_ C) :
    Nonempty (Aut X ≃* Aut (𝟙_ C)) := by
  have E : C ≌ C := CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Y)
    (undo ((β_ Y X) ≪≫ e)) (undo e).symm
  have hE : (tensorLeft X).IsEquivalence :=
    (CategoryTheory.Equivalence.mk (tensorLeft X) (tensorLeft Y)
      (undo ((β_ Y X) ≪≫ e)) (undo e).symm).isEquivalence_functor
  have h1 : Aut (𝟙_ C) ≃* Aut (X ⊗ 𝟙_ C) :=
    (Functor.FullyFaithful.ofFullyFaithful (tensorLeft X)).autMulEquivOfFullyFaithful (𝟙_ C)
  exact ⟨(h1.trans (ρ_ X).conjAut).symm⟩
end nec

lemma nec0 (S : Type) [Groupoid.{0} S] (C : Type) [Groupoid.{0} C] [MonoidalCategory C]
    [SymmetricCategory C] (hd : HasDuals C) (e : Core C ≌ S) :
    Nonempty S ∧ (∀ (x : S) (f g : Aut x), f * g = g * f) ∧
        ∀ x y : S, Nonempty (Aut x ≃* Aut y) := by
  have h1 : ∀ X : C, Nonempty (Aut X ≃* Aut (𝟙_ C)) := by
    intro X
    obtain ⟨Y, ⟨h⟩⟩ := hd X
    exact aut_inv ((Groupoid.isoEquivHom _ _).symm (η_ X Y)).symm
  let F : S ⥤ C := e.inverse ⋙ Core.inclusion C
  have hfull : (Core.inclusion C).Full := ⟨fun {X Y} f =>
    ⟨⟨(Groupoid.isoEquivHom _ _).symm f⟩, rfl⟩⟩
  have h2 : ∀ x : S, Nonempty (Aut x ≃* Aut (𝟙_ C)) := by
    intro x
    obtain ⟨a⟩ := h1 (F.obj x)
    exact ⟨((Functor.FullyFaithful.ofFullyFaithful F).autMulEquivOfFullyFaithful x).trans a⟩
  refine ⟨⟨e.functor.obj ⟨𝟙_ C⟩⟩, ?_, ?_⟩
  · intro x f g
    obtain ⟨a⟩ := h2 x
    apply a.injective
    rw [map_mul, map_mul, unit_comm]
  · intro x y
    obtain ⟨a⟩ := h2 x
    obtain ⟨b⟩ := h2 y
    exact ⟨a.trans b.symm⟩

/-! The construction for n = 0. -/

/-- Objects of the split Picard groupoid with invariants S and A. -/
structure Tw (S A : Type) where
  s : S

variable {S A : Type} [CommGroup S] [CommGroup A]

/-- Morphisms: only automorphisms, given by elements of A. -/
structure TwHom (x y : Tw S A) where
  eq : x.s = y.s
  a : A

omit [CommGroup S] [CommGroup A] in
lemma twHom_ext {x y : Tw S A} {f g : TwHom x y} (h : f.a = g.a) : f = g := by
  cases f
  cases g
  congr

instance : Groupoid.{0} (Tw S A) where
  Hom := TwHom
  id x := ⟨rfl, 1⟩
  comp f g := ⟨f.eq.trans g.eq, f.a * g.a⟩
  id_comp f := twHom_ext (one_mul _)
  comp_id f := twHom_ext (mul_one _)
  assoc f g h := twHom_ext (mul_assoc _ _ _)
  inv f := ⟨f.eq.symm, f.a⁻¹⟩
  inv_comp f := twHom_ext (inv_mul_cancel _)
  comp_inv f := twHom_ext (mul_inv_cancel _)

lemma tw_ext {x y : Tw S A} {f g : x ⟶ y} (h : TwHom.a f = TwHom.a g) : f = g := twHom_ext h

/-- The morphism with label a. -/
def tm {x y : Tw S A} (h : x.s = y.s) (a : A) : x ⟶ y := TwHom.mk h a

@[simp] lemma tm_a {x y : Tw S A} (h : x.s = y.s) (a : A) : TwHom.a (tm h a) = a := rfl
@[simp] lemma comp_a {x y z : Tw S A} (f : x ⟶ y) (g : y ⟶ z) :
    TwHom.a (f ≫ g) = TwHom.a f * TwHom.a g := rfl
@[simp] lemma id_a (x : Tw S A) : TwHom.a (𝟙 x) = 1 := rfl

/-- Isomorphisms with label 1. -/
def ti {x y : Tw S A} (h : x.s = y.s) : x ≅ y :=
  ⟨tm h 1, tm h.symm 1, tw_ext (by simp), tw_ext (by simp)⟩

@[simp] lemma ti_hom {x y : Tw S A} (h : x.s = y.s) : TwHom.a (ti h).hom = 1 := rfl
@[simp] lemma ti_inv {x y : Tw S A} (h : x.s = y.s) : TwHom.a (ti h).inv = 1 := rfl

lemma hs {x y : Tw S A} (f : x ⟶ y) : x.s = y.s := TwHom.eq f

instance : MonoidalCategory (Tw S A) where
  tensorObj x y := ⟨x.s * y.s⟩
  whiskerLeft x _ _ f := tm (congrArg (x.s * ·) (hs f)) (TwHom.a f)
  whiskerRight f y := tm (congrArg (· * y.s) (hs f)) (TwHom.a f)
  tensorHom f g := tm (congrArg₂ (· * ·) (hs f) (hs g)) (TwHom.a f * TwHom.a g)
  tensorUnit := ⟨1⟩
  associator x y z := ti (mul_assoc x.s y.s z.s)
  leftUnitor x := ti (one_mul x.s)
  rightUnitor x := ti (mul_one x.s)
  tensorHom_def _ _ := tw_ext (by simp)
  id_tensorHom_id _ _ := tw_ext (by simp)
  tensorHom_comp_tensorHom _ _ _ _ := tw_ext (by simp [mul_mul_mul_comm])
  whiskerLeft_id _ _ := tw_ext (by simp)
  id_whiskerRight _ _ := tw_ext (by simp)
  associator_naturality _ _ _ := tw_ext (by simp [mul_assoc])
  leftUnitor_naturality _ := tw_ext (by simp)
  rightUnitor_naturality _ := tw_ext (by simp)
  pentagon _ _ _ _ := tw_ext (by simp)
  triangle _ _ := tw_ext (by simp)

@[simp] lemma wl_a (x : Tw S A) {y z : Tw S A} (f : y ⟶ z) : TwHom.a (x ◁ f) = TwHom.a f := rfl
@[simp] lemma wr_a (x : Tw S A) {y z : Tw S A} (f : y ⟶ z) : TwHom.a (f ▷ x) = TwHom.a f := rfl
@[simp] lemma al_a (x y z : Tw S A) : TwHom.a (α_ x y z).hom = 1 := rfl
@[simp] lemma al_a' (x y z : Tw S A) : TwHom.a (α_ x y z).inv = 1 := rfl
@[simp] lemma lu_a (x : Tw S A) : TwHom.a (λ_ x).hom = 1 := rfl
@[simp] lemma lu_a' (x : Tw S A) : TwHom.a (λ_ x).inv = 1 := rfl
@[simp] lemma ru_a (x : Tw S A) : TwHom.a (ρ_ x).hom = 1 := rfl
@[simp] lemma ru_a' (x : Tw S A) : TwHom.a (ρ_ x).inv = 1 := rfl

instance : SymmetricCategory (Tw S A) where
  braiding x y := ti (mul_comm x.s y.s)
  braiding_naturality_right _ _ _ _ := tw_ext (by simp)
  braiding_naturality_left _ _ := tw_ext (by simp)
  hexagon_forward _ _ _ := tw_ext (by simp)
  hexagon_reverse _ _ _ := tw_ext (by simp)
  symmetry _ _ := tw_ext (by simp)

lemma tw_duals : HasDuals (Tw S A) := fun x => ⟨⟨x.s⁻¹⟩, ⟨{
  coevaluation' := tm (mul_inv_cancel x.s).symm 1
  evaluation' := tm (inv_mul_cancel x.s) 1
  coevaluation_evaluation' := tw_ext (by simp)
  evaluation_coevaluation' := tw_ext (by simp) }⟩⟩

lemma exists_commGroup (S : Type) [Nonempty S] : Nonempty (CommGroup S) := by
  rcases finite_or_infinite S with h | h
  · have hc : Nat.card S ≠ 0 := Nat.card_ne_zero.2 ⟨inferInstance, h⟩
    have : NeZero (Nat.card S) := ⟨hc⟩
    have e : S ≃ Multiplicative (ZMod (Nat.card S)) :=
      (Finite.equivFin S).trans ((ZMod.finEquiv (Nat.card S)).toEquiv.trans Multiplicative.ofAdd)
    exact ⟨e.commGroup⟩
  · have h1 : Cardinal.mk S = Cardinal.mk (S →₀ ZMod 2) := by
      rw [Cardinal.mk_finsupp_of_infinite]
      refine (max_eq_left ?_).symm
      exact (Cardinal.lt_aleph0_of_finite (ZMod 2)).le.trans (Cardinal.aleph0_le_mk S)
    obtain ⟨e⟩ := Cardinal.eq.1 h1
    exact ⟨(e.trans Multiplicative.ofAdd).commGroup⟩

lemma suff0 (S : Type) [Groupoid.{0} S] (h0 : Nonempty S)
    (h1 : ∀ (x : S) (f g : Aut x), f * g = g * f) (h2 : ∀ x y : S, Nonempty (Aut x ≃* Aut y)) :
    ∃ (C : Type) (_ : Groupoid.{0} C) (_ : MonoidalCategory C) (_ : SymmetricCategory C),
        HasDuals C ∧ Nonempty (Core C ≌ S) := by
  obtain ⟨x₀⟩ := h0
  let Q := Quotient (isIsomorphicSetoid S)
  have : Nonempty Q := ⟨Quotient.mk _ x₀⟩
  obtain ⟨iQ⟩ := exists_commGroup Q
  let iA : CommGroup (Aut x₀) := { (inferInstance : Group (Aut x₀)) with mul_comm := h1 x₀ }
  have φ : ∀ s : Q, Aut x₀ ≃* Aut (Quotient.out s) := fun s => (h2 _ _).some
  let F : Tw Q (Aut x₀) ⥤ S :=
    { obj := fun x => Quotient.out x.s
      map := fun {x y} f => (φ x.s (TwHom.a f)).hom ≫ eqToHom (by rw [hs f])
      map_id := fun x => by
        rw [id_a, map_one]
        simp only [eqToHom_refl, Category.comp_id]
        rfl
      map_comp := fun {x y z} f g => by
        obtain ⟨x⟩ := x
        obtain ⟨y⟩ := y
        obtain ⟨z⟩ := z
        have e1 : x = y := hs f
        have e2 : y = z := hs g
        subst e1
        subst e2
        rw [comp_a, map_mul, h1]
        simp only [eqToHom_refl, Category.comp_id]
        rfl }
  have hF : F.Faithful := ⟨by
    rintro ⟨x⟩ ⟨y⟩ f g h
    have e1 : x = y := hs f
    subst e1
    have h' : (φ x (TwHom.a f)).hom ≫ eqToHom rfl = (φ x (TwHom.a g)).hom ≫ eqToHom rfl := h
    simp only [eqToHom_refl, Category.comp_id] at h'
    exact tw_ext ((φ x).injective (Iso.ext h'))⟩
  have hF' : F.Full := ⟨by
    rintro ⟨x⟩ ⟨y⟩ f
    have e1 : x = y := by
      rw [← Quotient.out_eq x, ← Quotient.out_eq y]
      exact Quotient.sound ⟨(Groupoid.isoEquivHom _ _).symm f⟩
    subst e1
    obtain ⟨a, ha⟩ := (φ x).surjective ((Groupoid.isoEquivHom _ _).symm f)
    refine ⟨tm rfl a, ?_⟩
    change (φ x a).hom ≫ eqToHom rfl = f
    rw [ha]
    simp only [eqToHom_refl, Category.comp_id]
    rfl⟩
  have hF'' : F.EssSurj := ⟨fun y => ⟨⟨Quotient.mk _ y⟩, Quotient.mk_out (s := isIsomorphicSetoid S) y⟩⟩
  have hfull : (Core.inclusion (Tw Q (Aut x₀))).Full := ⟨fun {X Y} f =>
    ⟨⟨(Groupoid.isoEquivHom _ _).symm f⟩, rfl⟩⟩
  have hess : (Core.inclusion (Tw Q (Aut x₀))).EssSurj := ⟨fun y => ⟨⟨y⟩, ⟨Iso.refl _⟩⟩⟩
  have h3 : (Core.inclusion (Tw Q (Aut x₀))).IsEquivalence := {}
  have h4 : F.IsEquivalence := {}
  exact ⟨Tw Q (Aut x₀), inferInstance, inferInstance, inferInstance, tw_duals,
    ⟨(Core.inclusion _).asEquivalence.trans F.asEquivalence⟩⟩

/-! Vector spaces. -/

/-- The plane over the rationals. -/
abbrev V2 : Type := Fin 2 → ℚ

noncomputable def sw : V2 ≃ₗ[ℚ] V2 := LinearEquiv.funCongrLeft ℚ ℚ (Equiv.swap 0 1)
noncomputable def sc : V2 ≃ₗ[ℚ] V2 :=
  LinearEquiv.piCongrRight fun i => LinearEquiv.smulOfNeZero ℚ ℚ (if i = 0 then 2 else 1) (by
    split_ifs <;> norm_num)

lemma vect : ∃ (C : Type 1) (_ : Category.{0} C) (_ : MonoidalCategory C) (_ : SymmetricCategory C),
      HasDuals C ∧ ∃ (X : C) (f g : Aut X), f * g ≠ g * f := by
  refine ⟨FGModuleCat.{0} ℚ, inferInstance, inferInstance, inferInstance, ?_,
    FGModuleCat.of ℚ V2, sw.toFGModuleCatIso, sc.toFGModuleCatIso, ?_⟩
  · intro X
    exact ⟨HasRightDual.rightDual X, ⟨HasRightDual.exact⟩⟩
  · intro h
    have h1 := congrArg Iso.hom h
    have h2 : ∀ v : V2, sw (sc v) = sc (sw v) := fun v => ConcreteCategory.congr_hom h1 v
    have h3 := congrFun (h2 ![1, 1]) 0
    simp [sw, sc, LinearEquiv.funCongrLeft_apply] at h3

end OMA.P348542

open OMA.P348542

theorem OMA.solution : type_of% @OMA.S_mo_348542.main := by
  refine ⟨fun S _ => ⟨?_, fun ⟨h0, h1, h2⟩ => suff0 S h0 h1 h2⟩, ?_, vect⟩
  · rintro ⟨C, _, _, _, hd, ⟨e⟩⟩
    exact nec0 S C hd e
  · intro C _ _ _ _
    exact ⟨unit_comm, fun X Y ⟨e⟩ => aut_inv e⟩
