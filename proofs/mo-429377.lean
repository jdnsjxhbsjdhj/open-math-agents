import OMAStatements.S_mo_429377
import Mathlib

namespace Aux429377
open OMA.S_mo_429377 CategoryTheory Limits Opposite
universe u w w'

section ind
variable {C₀ : Type u} [SmallCategory C₀]

noncomputable def nerveIso : Presheaf.restrictedULiftYoneda.{u} (Ind.yoneda (C := C₀)) ≅ Ind.inclusion C₀ :=
  NatIso.ofComponents (fun X => NatIso.ofComponents (fun c =>
      (Equiv.ulift.trans (((Ind.inclusion.fullyFaithful (C := C₀)).homEquiv).trans
        (((Ind.yonedaCompInclusion (C := C₀)).app c.unop).homFromEquiv.trans yonedaEquiv))).toIso)
      (fun {c d} f => by
        ext ⟨g⟩
        change yonedaEquiv ((Ind.yonedaCompInclusion (C := C₀)).inv.app d.unop ≫ (Ind.inclusion C₀).map (Ind.yoneda.map f.unop ≫ g)) =
          ((Ind.inclusion C₀).obj X).map f (yonedaEquiv ((Ind.yonedaCompInclusion (C := C₀)).inv.app c.unop ≫ (Ind.inclusion C₀).map g))
        have h := (Ind.yonedaCompInclusion (C := C₀)).inv.naturality f.unop
        simp only [Functor.comp_map] at h
        rw [Functor.map_comp, ← Category.assoc, ← h, Category.assoc, yonedaEquiv_naturality']))
    (fun {X Y} f => by
      ext c ⟨g⟩
      change yonedaEquiv ((Ind.yonedaCompInclusion (C := C₀)).inv.app c.unop ≫ (Ind.inclusion C₀).map (g ≫ f)) =
          ((Ind.inclusion C₀).map f).app c (yonedaEquiv ((Ind.yonedaCompInclusion (C := C₀)).inv.app c.unop ≫ (Ind.inclusion C₀).map g))
      rw [Functor.map_comp, ← Category.assoc, yonedaEquiv_comp])

instance indDense : (Ind.yoneda (C := C₀)).IsDense := by
  have h1 : (Presheaf.restrictedULiftYoneda.{u} (Ind.yoneda (C := C₀))).Full := Functor.Full.of_iso nerveIso.symm
  have h2 : (Presheaf.restrictedULiftYoneda.{u} (Ind.yoneda (C := C₀))).Faithful := Functor.Faithful.of_iso nerveIso.symm
  exact Functor.IsDense.of_fullyFaithful_restrictedULiftYoneda (Functor.FullyFaithful.ofFullyFaithful _)

instance filt (X : Ind C₀) : IsFiltered (CostructuredArrow (Ind.yoneda (C := C₀)) X) := RepresentablyCoflat.filtered X

variable {C : Type w} [Category.{u} C]

lemma isLan (F : Ind C₀ ⥤ C) [PreservesFilteredColimitsOfSize.{u, u} F] : F.IsLeftKanExtension (𝟙 (Ind.yoneda ⋙ F)) := by
  have h : (Functor.LeftExtension.mk F (𝟙 (Ind.yoneda (C := C₀) ⋙ F))).IsPointwiseLeftKanExtension := fun X =>
    IsColimit.ofIsoColimit (isColimitOfPreserves F ((Ind.yoneda (C := C₀)).denseAt X)) (Cocone.ext (Iso.refl _) (fun j => by
      change F.map (𝟙 _ ≫ j.hom) ≫ 𝟙 _ = 𝟙 _ ≫ F.map j.hom
      rw [Category.id_comp, Category.id_comp, Category.comp_id]))
  exact h.isLeftKanExtension

noncomputable def ind_ext (F G : Ind C₀ ⥤ C) [PreservesFilteredColimitsOfSize.{u, u} F] [PreservesFilteredColimitsOfSize.{u, u} G]
    (e : Ind.yoneda ⋙ F ≅ Ind.yoneda ⋙ G) : F ≅ G :=
  haveI := isLan F
  haveI := isLan G
  Functor.leftKanExtensionUniqueOfIso F (𝟙 _) e G (𝟙 _)

instance (priority := 2000) inclPres : PreservesFilteredColimitsOfSize.{u, u} (Ind.inclusion C₀) := ⟨fun _ _ _ => inferInstance⟩
end ind

section part1
variable {E : Type w} [Category.{u} E] {C : Type w'} [Category.{u} C] {L : E ⥤ C} {R : C ⥤ E} (adj : L ⊣ R)

include adj in
lemma leftPres : PreservesFilteredColimitsOfSize.{u, u} L := ⟨fun _ _ _ => by have := adj.leftAdjoint_preservesColimits; infer_instance⟩

include adj in
lemma of_section (hE : CompactlyAssembled.{u} E) (s : C ⥤ E) (hs : PreservesFilteredColimitsOfSize.{u, u} s) (e : s ⋙ L ≅ 𝟭 C) : CompactlyAssembled.{u} C := by
  obtain ⟨C₀, _, j, p, hj, hp, ⟨i⟩⟩ := hE
  haveI := leftPres adj
  refine ⟨C₀, inferInstance, s ⋙ j, p ⋙ L, inferInstance, inferInstance, ⟨?_⟩⟩
  exact Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft s ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i L ≪≫ L.leftUnitor) ≪≫ e

include adj in
lemma to_section [HasColimitsOfSize.{u, u} E] [R.Full] [R.Faithful] (hC : CompactlyAssembled.{u} C) :
    ∃ s : C ⥤ E, PreservesFilteredColimitsOfSize.{u, u} s ∧ Nonempty (s ⋙ L ≅ 𝟭 C) := by
  obtain ⟨C₀, _, j, p, hj, hp, ⟨i⟩⟩ := hC
  haveI := leftPres adj
  let g : C₀ ⥤ E := Ind.yoneda ⋙ p ⋙ R
  let K : (C₀ᵒᵖ ⥤ Type u) ⥤ E := (uliftYoneda.{u} (C := C₀)).leftKanExtension g
  let α : g ⟶ uliftYoneda.{u} ⋙ K := (uliftYoneda.{u} (C := C₀)).leftKanExtensionUnit g
  haveI : IsIso α := inferInstance
  haveI := leftPres (Presheaf.uliftYonedaAdjunction.{u} K α)
  let q : Ind C₀ ⥤ E := Ind.inclusion C₀ ⋙ K
  haveI : IsIso adj.counit := inferInstance
  let y : uliftYoneda.{u} (C := C₀) ≅ yoneda := NatIso.ofComponents (fun X => NatIso.ofComponents (fun Y => Equiv.ulift.toIso))
  let e₁ : Ind.yoneda ⋙ q ≅ g := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight (Ind.yonedaCompInclusion ≪≫ y.symm) K ≪≫ (asIso α).symm
  let e₂ : Ind.yoneda ⋙ (q ⋙ L) ≅ Ind.yoneda ⋙ p := (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight e₁ L ≪≫ Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft Ind.yoneda (Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft p (asIso adj.counit) ≪≫ p.rightUnitor)
  refine ⟨j ⋙ q, inferInstance, ⟨Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft j (ind_ext (q ⋙ L) p e₂) ≪≫ i⟩⟩
end part1

section part2
variable (E : Type w) [Category.{u} E] [IsLocallyFinitelyPresentable.{u} E]

lemma lfp : CompactlyAssembled.{u} E := by
  let P := ObjectProperty.isFinitelyPresentable.{u} E
  let C₀ := SmallModel.{u} P.FullSubcategory
  let ι : C₀ ⥤ E := (equivSmallModel.{u} P.FullSubcategory).inverse ⋙ P.ι
  have hι : ∀ c, IsFinitelyPresentable.{u} (ι.obj c) := fun c => ((equivSmallModel.{u} P.FullSubcategory).inverse.obj c).2
  haveI : ι.IsDense := inferInstance
  haveI : ι.Full := inferInstance
  haveI : ι.Faithful := inferInstance
  let N : E ⥤ (C₀ᵒᵖ ⥤ Type u) := Presheaf.restrictedULiftYoneda.{u} ι
  have hN : PreservesFilteredColimitsOfSize.{u, u} N := ⟨fun J _ _ => by
    refine preservesColimitsOfShape_of_evaluation _ _ (fun c => ?_)
    have := hι c.unop
    have h1 : PreservesColimitsOfShape J (coyoneda.obj (op (ι.obj c.unop))) := by
      have := (isFinitelyPresentable_iff_preservesFilteredColimitsOfSize.{u}).1 (hι c.unop)
      infer_instance
    exact preservesColimitsOfShape_of_natIso (F := coyoneda.obj (op (ι.obj c.unop))) (NatIso.ofComponents (fun X => Equiv.ulift.symm.toIso))⟩
  have hrep : ∀ X : E, P X → IsIndObject (N.obj X) := by
    intro X hX
    let c : C₀ := (equivSmallModel.{u} P.FullSubcategory).functor.obj ⟨X, hX⟩
    let e : ι.obj c ≅ X := P.ι.mapIso ((equivSmallModel.{u} P.FullSubcategory).unitIso.symm.app ⟨X, hX⟩)
    let e' : yoneda.obj c ≅ N.obj (ι.obj c) := NatIso.ofComponents (fun d => ((Functor.FullyFaithful.ofFullyFaithful ι).homEquiv.trans Equiv.ulift.symm).toIso)
      (fun {d d'} f => by ext g; exact congrArg ULift.up (ι.map_comp f.unop g))
    exact (isIndObject_yoneda c).map (e' ≪≫ N.mapIso e).hom
  have hind : ∀ X : E, IsIndObject (N.obj X) := by
    intro X
    haveI := Cardinal.fact_isRegular_aleph0.{u}
    obtain ⟨J, _, _, ⟨p⟩⟩ := (isCardinalFilteredGenerator_isCardinalPresentable E Cardinal.aleph0.{u}).exists_colimitsOfShape X
    haveI : IsFiltered J := isFiltered_of_isCardinalFiltered J Cardinal.aleph0.{u}
    have h1 := isIndObject_colimit J (p.diag ⋙ N) (fun i => hrep _ (p.prop_diag_obj i))
    exact h1.map ((colimit.isColimit (p.diag ⋙ N)).coconePointUniqueUpToIso (isColimitOfPreserves N p.isColimit)).hom
  let j : E ⥤ Ind C₀ := ObjectProperty.lift _ N hind ⋙ (Ind.equivalence C₀).inverse
  let ej : j ⋙ Ind.inclusion C₀ ≅ N := Functor.isoWhiskerLeft (ObjectProperty.lift _ _ hind)
    (Functor.isoWhiskerRight (Ind.equivalence C₀).counitIso (ObjectProperty.ι _))
  have hj : PreservesFilteredColimitsOfSize.{u, u} j := ⟨fun J _ _ => by
    have : PreservesColimitsOfShape J (j ⋙ Ind.inclusion C₀) := preservesColimitsOfShape_of_natIso ej.symm
    exact preservesColimitsOfShape_of_reflects_of_preserves j (Ind.inclusion C₀)⟩
  let K : (C₀ᵒᵖ ⥤ Type u) ⥤ E := (uliftYoneda.{u} (C := C₀)).leftKanExtension ι
  let α : ι ⟶ uliftYoneda.{u} ⋙ K := (uliftYoneda.{u} (C := C₀)).leftKanExtensionUnit ι
  let adj : K ⊣ N := Presheaf.uliftYonedaAdjunction.{u} K α
  haveI := leftPres adj
  haveI : N.Full := inferInstanceAs (Presheaf.restrictedULiftYoneda.{u} ι).Full
  haveI : N.Faithful := inferInstanceAs (Presheaf.restrictedULiftYoneda.{u} ι).Faithful
  haveI : IsIso adj.counit := inferInstance
  exact ⟨C₀, inferInstance, j, Ind.inclusion C₀ ⋙ K, hj, inferInstance,
    ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight ej K ≪≫ asIso adj.counit⟩⟩
end part2
end Aux429377

namespace Aux429377
open OMA.S_mo_429377 CategoryTheory Limits Opposite
universe u w w'

section cond
variable {D : Type u} [SmallCategory D] {C : Type w'} [Category.{u} C] {L : (Dᵒᵖ ⥤ Type u) ⥤ C} {R : C ⥤ (Dᵒᵖ ⥤ Type u)} (adj : L ⊣ R) [R.Full] [R.Faithful]

lemma psh : CompactlyAssembled.{u} (Dᵒᵖ ⥤ Type u) := lfp _

include adj in
lemma left_adj (h : L.IsRightAdjoint) : CompactlyAssembled.{u} C := by
  haveI : IsIso adj.counit := inferInstance
  let a := Adjunction.ofIsRightAdjoint L
  haveI := leftPres a
  refine of_section adj psh L.leftAdjoint inferInstance ?_
  exact ((a.comp adj).ofNatIsoRight (asIso adj.counit)).leftAdjointUniq Adjunction.id

include adj in
lemma right_pres (h : PreservesFilteredColimitsOfSize.{u, u} R) : CompactlyAssembled.{u} C := by
  haveI : IsIso adj.counit := inferInstance
  exact of_section adj psh R h (asIso adj.counit)
end cond

section interval

/-- strictly smaller points -/
def sI : I ⥤ (Iᵒᵖ ⥤ Type) where
  obj x :=
    { obj := fun d => PLift (d.unop < x)
      map := fun f => ↾ fun h => ⟨lt_of_le_of_lt (leOfHom f.unop) h.down⟩ }
  map f := { app := fun d => ↾ fun h => ⟨lt_of_lt_of_le h.down (leOfHom f)⟩ }

lemma sI_pres : PreservesFilteredColimitsOfSize.{0, 0} sI := ⟨fun J _ _ => by
  refine preservesColimitsOfShape_of_evaluation _ _ (fun d => ⟨fun {K} => ⟨fun {c} hc => ⟨?_⟩⟩⟩)
  apply Types.FilteredColimit.isColimitOf
  · rintro ⟨t⟩
    by_contra hcon
    push Not at hcon
    have hle : ∀ j, K.obj j ≤ d.unop := by
      intro j
      by_contra hj
      exact hcon j ⟨not_le.1 hj⟩ rfl
    let c' : Cocone K := { pt := d.unop, ι := { app := fun j => homOfLE (hle j), naturality := fun _ _ _ => Subsingleton.elim _ _ } }
    exact absurd (leOfHom (hc.desc c')) (not_le.2 t)
  · rintro i j ⟨a⟩ ⟨b⟩ _
    exact ⟨IsFiltered.max i j, IsFiltered.leftToMax i j, IsFiltered.rightToMax i j, rfl⟩⟩

/-- the localization -/
noncomputable abbrev RI : I ⥤ (Iᵒᵖ ⥤ Type) := Presheaf.restrictedULiftYoneda.{0} (𝟭 I)
noncomputable abbrev LI : (Iᵒᵖ ⥤ Type) ⥤ I := (uliftYoneda.{0} (C := I)).leftKanExtension (𝟭 I)
noncomputable def aI : LI ⊣ RI := Presheaf.uliftYonedaAdjunction.{0} LI ((uliftYoneda.{0} (C := I)).leftKanExtensionUnit (𝟭 I))

lemma RI_iso : Nonempty (uliftYoneda.{0} (C := I) ≅ RI) :=
  ⟨NatIso.ofComponents (fun _ => NatIso.ofComponents (fun _ => Iso.refl _))⟩

lemma RI_full : RI.Full ∧ RI.Faithful := by
  obtain ⟨e⟩ := RI_iso
  exact ⟨Functor.Full.of_iso e, Functor.Faithful.of_iso e⟩

lemma sI_L (x : I) : LI.obj (sI.obj x) = x := by
  apply le_antisymm
  · refine leOfHom ((aI.homEquiv _ _).symm { app := fun d => ↾ fun h => ULift.up (homOfLE h.down.le), naturality := fun _ _ _ => rfl })
  · refine le_of_forall_lt_imp_le_of_dense fun d hd => ?_
    let f := (aI.homEquiv (sI.obj x) _) (𝟙 _)
    exact leOfHom (f.app (op d) ⟨hd⟩).down

lemma I_ca : CompactlyAssembled.{0} I := by
  haveI := RI_full.1
  haveI := RI_full.2
  exact of_section aI psh sI sI_pres (NatIso.ofComponents (fun x => eqToIso (sI_L x)) (fun _ => Subsingleton.elim _ _))

lemma I_fp (x : I) (hx : IsFinitelyPresentable.{0} x) : x = 0 := by
  by_contra h0
  have hpos : 0 < x := lt_of_le_of_ne x.2.1 (Ne.symm h0)
  let J : Type := {y : I // y < x}
  haveI : Nonempty J := ⟨⟨0, hpos⟩⟩
  let K : J ⥤ I := Monotone.functor (f := fun y : J => y.1) (fun _ _ h => h)
  let c : Cocone K := { pt := x, ι := { app := fun j => homOfLE j.2.le, naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  have hc : IsColimit c :=
    { desc := fun s => homOfLE (le_of_forall_lt_imp_le_of_dense fun d hd => leOfHom (s.ι.app ⟨d, hd⟩))
      fac := fun _ _ => Subsingleton.elim _ _
      uniq := fun _ _ _ => Subsingleton.elim _ _ }
  obtain ⟨j, g, -⟩ := IsFinitelyPresentable.exists_hom_of_isColimit hc (𝟙 x)
  exact absurd (leOfHom g) (not_le.2 j.2)

lemma I_not : ¬ IsFinitelyAccessibleCategory.{0} I := by
  intro h
  haveI := Cardinal.fact_isRegular_aleph0.{0}
  obtain ⟨J, _, _, ⟨p⟩⟩ := (isCardinalFilteredGenerator_isCardinalPresentable I Cardinal.aleph0.{0}).exists_colimitsOfShape 1
  let s : Cocone p.diag := { pt := 0, ι := { app := fun j => homOfLE (I_fp _ (p.prop_diag_obj j)).le, naturality := fun _ _ _ => Subsingleton.elim _ _ } }
  have := leOfHom (p.isColimit.desc s)
  exact absurd this (by
    rw [not_le]
    exact (zero_lt_one : (0 : ℝ) < 1))
end interval
end Aux429377

open OMA.S_mo_429377 Aux429377 CategoryTheory Limits in
theorem OMA.solution : type_of% @OMA.S_mo_429377.main := by
  refine ⟨?_, fun E _ _ => lfp E, ?_, ⟨⟨I, inferInstance, LI, RI, aI, RI_full⟩, I_ca, I_fp, I_not⟩⟩
  · intro E _ _ C _ L R adj _ _ hE
    exact ⟨to_section adj, fun ⟨s, hs, ⟨e⟩⟩ => of_section adj hE s hs e⟩
  · intro D _ C _ L R adj _ _
    exact ⟨⟨to_section adj, fun ⟨s, hs, ⟨e⟩⟩ => of_section adj psh s hs e⟩, left_adj adj, right_pres adj⟩
