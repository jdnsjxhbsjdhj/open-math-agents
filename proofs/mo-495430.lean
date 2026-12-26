import OMAStatements.S_mo_495430
import Mathlib

namespace Aux495430
open OMA.S_mo_495430 CategoryTheory Limits MonoidalCategory
open scoped Quaternion
universe v u u'

lemma isZero_of_cartesianClosed (C : Type u) [Category.{v} C] [CartesianMonoidalCategory C] [MonoidalClosed C] [HasZeroObject C] (X : C) : IsZero X := by
  have h1 : IsZero (𝟙_ C) := (isZero_zero C).of_iso
    (CartesianMonoidalCategory.isTerminalTensorUnit.uniqueUpToIso (isZero_zero C).isTerminal)
  have h0 : IsInitial (X ⊗ 𝟙_ C) := IsInitial.isInitialObj (tensorLeft X) _ h1.isInitial
  have h2 : IsInitial X := h0.ofIso (ρ_ X)
  exact h1.of_iso (Iso.mk (CartesianMonoidalCategory.toUnit X) (h1.to_ X) (h2.hom_ext _ _) (h1.eq_of_src _ _))

lemma giraud1 (C : Type u) [Category.{v} C] (h : IsGrothendieck C) : IsLexLocalizationOfModules C := by
  obtain ⟨_, _⟩ := h
  let G : C := separator C
  have hG : IsSeparator G := isSeparator_separator C
  exact ⟨(End G)ᵐᵒᵖ, inferInstance, IsGrothendieckAbelian.tensorObj G, preadditiveCoyonedaObj G,
    IsGrothendieckAbelian.tensorObjPreadditiveCoyonedaObjAdjunction G, IsGrothendieckAbelian.GabrielPopescu.full G hG,
    (isSeparator_iff_faithful_preadditiveCoyonedaObj G).1 hG, IsGrothendieckAbelian.GabrielPopescu.preservesFiniteLimits G hG⟩

lemma giraud2 (C : Type u) [Category.{v} C] (h : IsLexLocalizationOfModules C) : IsGrothendieck C := by
  obtain ⟨R, _, L, i, adj, _, _, _⟩ := h
  letI : Reflective i := { L := L, adj := adj }
  letI : Preadditive C := Preadditive.ofFullyFaithful (Functor.FullyFaithful.ofFullyFaithful i)
  haveI : i.Additive := (Functor.FullyFaithful.ofFullyFaithful i).additive_ofFullyFaithful
  haveI : L.Additive := adj.left_adjoint_additive
  haveI : HasLimitsOfSize.{v, v} C := hasLimits_of_reflective i
  haveI : HasColimitsOfSize.{v, v} C := hasColimits_of_reflective i
  haveI : HasFiniteLimits C := hasFiniteLimits_of_hasLimits C
  haveI : HasFiniteColimits C := hasFiniteColimits_of_hasColimits C
  letI : Abelian C := abelianOfAdjunction i L (asIso adj.counit) adj
  refine ⟨inferInstance, { ab5OfSize := ⟨fun J _ _ => ?_⟩, hasSeparator := ⟨L.obj (ModuleCat.of R R), ?_⟩ }⟩
  · exact adj.hasExactColimitsOfShape J
  · rw [isSeparator_def]
    intro X Y f g h
    apply i.map_injective
    ext x

    have h2 : ModuleCat.ofHom (LinearMap.toSpanSingleton R (i.obj X) x) ≫ i.map f =
        ModuleCat.ofHom (LinearMap.toSpanSingleton R (i.obj X) x) ≫ i.map g := by
      apply (adj.homEquiv _ _).symm.injective
      rw [adj.homEquiv_naturality_right_symm, adj.homEquiv_naturality_right_symm]
      exact h _
    have h3 := congrArg (fun k => k.hom (1 : R)) h2
    simpa using h3
end Aux495430

namespace Aux495430
open OMA.S_mo_495430 CategoryTheory Limits MonoidalCategory
open scoped Quaternion
universe v u u'

section day
variable {E : Type u} [Category.{v} E] [MonoidalCategory E] [SymmetricCategory E] [MonoidalClosed E] {C : Type u'} [Category.{v} C]
  {L : E ⥤ C} {i : C ⥤ E} (adj : L ⊣ i) [i.Full] [i.Faithful]
include adj

lemma isMonoidal_of (h : ∀ (d : E) (c : C), IsIso (adj.unit.app ((ihom d).obj (i.obj c)))) :
    ((MorphismProperty.isomorphisms C).inverseImage L).IsMonoidal := by
  have h3 : ∀ (d d' : E), IsIso (L.map ((adj.unit.app d) ▷ d')) :=
    ((Monoidal.Reflective.isIso_tfae adj).out 0 2).1 (fun c d => h d c)
  have hr : ∀ {X Y : E} (f : X ⟶ Y), IsIso (L.map f) → ∀ Z : E, IsIso (L.map (f ▷ Z)) := by
    intro X Y f hf Z
    have e : L.map (f ▷ Z) ≫ L.map (adj.unit.app Y ▷ Z) = L.map (adj.unit.app X ▷ Z) ≫ L.map (i.map (L.map f) ▷ Z) := by
      rw [← L.map_comp, ← L.map_comp, ← comp_whiskerRight, ← comp_whiskerRight]
      congr 2
      exact adj.unit.naturality f
    haveI := h3 Y Z
    haveI := h3 X Z
    haveI : IsIso (L.map f ) := hf
    haveI : IsIso (L.map (f ▷ Z) ≫ L.map (adj.unit.app Y ▷ Z)) := by rw [e]; infer_instance
    exact IsIso.of_isIso_comp_right _ (L.map (adj.unit.app Y ▷ Z))
  refine { whiskerLeft := fun X Y₁ Y₂ g hg => ?_, whiskerRight := fun f hf Y => hr f hf Y }
  have hg' : IsIso (L.map (g ▷ X)) := hr g hg X
  have e : X ◁ g = (β_ X Y₁).hom ≫ g ▷ X ≫ (β_ X Y₂).inv := by simp
  change IsIso (L.map (X ◁ g))
  rw [e, L.map_comp, L.map_comp]
  infer_instance

lemma day1 (h : ∀ (d : E) (c : C), IsIso (adj.unit.app ((ihom d).obj (i.obj c)))) :
    ∃ (_ : MonoidalCategory C) (_ : SymmetricCategory C), Nonempty (MonoidalClosed C) ∧ Nonempty L.Braided := by
  let W := (MorphismProperty.isomorphisms C).inverseImage L
  haveI : W.IsMonoidal := isMonoidal_of adj h
  haveI : L.IsLocalization W := adj.isLocalization
  let ε : L.obj (𝟙_ E) ≅ L.obj (𝟙_ E) := Iso.refl _
  let i' : LocalizedMonoidal L W ε ⥤ E := i
  haveI : i'.Full := inferInstanceAs i.Full
  haveI : i'.Faithful := inferInstanceAs i.Faithful
  let adj' : Localization.Monoidal.toMonoidalCategory L W ε ⊣ i' := adj
  have key : ∃ (_ : MonoidalCategory (LocalizedMonoidal L W ε)) (_ : SymmetricCategory (LocalizedMonoidal L W ε)),
      Nonempty (MonoidalClosed (LocalizedMonoidal L W ε)) ∧ Nonempty (Localization.Monoidal.toMonoidalCategory L W ε).Braided :=
    ⟨inferInstance, inferInstance, ⟨Monoidal.Reflective.monoidalClosed adj'⟩, ⟨inferInstance⟩⟩
  exact key

lemma day2 (h : ∃ (_ : MonoidalCategory C) (_ : SymmetricCategory C), Nonempty (MonoidalClosed C) ∧ Nonempty L.Braided)
    (d : E) (c : C) : IsIso (adj.unit.app ((ihom d).obj (i.obj c))) := by
  obtain ⟨_, _, _, ⟨_⟩⟩ := h
  infer_instance
end day

/-- Endomorphisms of the unit of a monoidal category commute. -/
lemma unit_comm {C : Type u} [Category.{v} C] [MonoidalCategory C] (f g : 𝟙_ C ⟶ 𝟙_ C) : f ≫ g = g ≫ f := by
  have h1 : f = (λ_ (𝟙_ C)).inv ≫ (𝟙_ C ◁ f) ≫ (λ_ (𝟙_ C)).hom := by simp
  have h2 : g = (λ_ (𝟙_ C)).inv ≫ (g ▷ 𝟙_ C) ≫ (λ_ (𝟙_ C)).hom := by
    rw [unitors_equal, unitors_inv_equal]; simp
  rw [h1, h2]
  simp only [Category.assoc, Iso.hom_inv_id_assoc]
  rw [whisker_exchange_assoc]

lemma comm_of_unit {R : Type v} [Ring R] [MonoidalCategory (ModuleCat.{v} R)] (e : 𝟙_ (ModuleCat.{v} R) ≅ ModuleCat.of R R) (x y : R) :
    x * y = y * x := by
  let m : R → (ModuleCat.of R R ⟶ ModuleCat.of R R) := fun a => ModuleCat.ofHom (LinearMap.toSpanSingleton R R a)
  have h := unit_comm (e.hom ≫ m x ≫ e.inv) (e.hom ≫ m y ≫ e.inv)
  simp only [Category.assoc, Iso.inv_hom_id_assoc, Iso.cancel_iso_hom_left] at h
  rw [← Category.assoc, ← Category.assoc, Iso.cancel_iso_inv_right] at h
  have := congrArg (fun k => k.hom (1 : R)) h
  simpa [m] using this

lemma exists_of_comm {R : Type v} [Ring R] (h : ∀ x y : R, x * y = y * x) :
    ∃ (_ : MonoidalCategory (ModuleCat.{v} R)) (_ : SymmetricCategory (ModuleCat.{v} R)),
        Nonempty (MonoidalClosed (ModuleCat.{v} R)) ∧ Nonempty (𝟙_ (ModuleCat.{v} R) ≅ ModuleCat.of R R) := by
  letI : CommRing R := { ‹Ring R› with mul_comm := h }
  exact ⟨(inferInstance : MonoidalCategory (ModuleCat.{v} R)), (inferInstance : SymmetricCategory (ModuleCat.{v} R)),
    ⟨(inferInstance : MonoidalClosed (ModuleCat.{v} R))⟩, ⟨Iso.refl _⟩⟩

lemma comm_of_closed {D : Type v} [DivisionRing D] (h : HasClosedMonoidalStructure (ModuleCat.{v} D)) (x y : D) : x * y = y * x := by
  obtain ⟨_, ⟨_⟩⟩ := h
  by_cases hU : IsZero (𝟙_ (ModuleCat.{v} D))
  · exfalso
    have h0 : IsInitial (ModuleCat.of D D ⊗ 𝟙_ (ModuleCat.{v} D)) := IsInitial.isInitialObj (tensorLeft (ModuleCat.of D D)) _ hU.isInitial
    have h2 : IsInitial (ModuleCat.of D D) := h0.ofIso (ρ_ _)
    have h3 : 𝟙 (ModuleCat.of D D) = 0 := h2.hom_ext _ _
    have := congrArg (fun k => k.hom (1 : D)) h3
    simp at this
  · let U := 𝟙_ (ModuleCat.{v} D)
    let b := Module.Free.chooseBasis D U
    have hne : Nonempty (Module.Free.ChooseBasisIndex D U) := by
      by_contra hn
      rw [not_nonempty_iff] at hn
      haveI : Subsingleton U := b.repr.toEquiv.subsingleton
      exact hU (ModuleCat.isZero_of_subsingleton _)
    obtain ⟨i⟩ := hne
    let m : D → (U ⟶ U) := fun a => ModuleCat.ofHom ((LinearMap.toSpanSingleton D U (a • b i)).comp (b.coord i))
    have h := unit_comm (m x) (m y)
    have h' : b.coord i (LinearMap.toSpanSingleton D U (y • b i) (b.coord i (LinearMap.toSpanSingleton D U (x • b i) (b.coord i (b i))))) =
        b.coord i (LinearMap.toSpanSingleton D U (x • b i) (b.coord i (LinearMap.toSpanSingleton D U (y • b i) (b.coord i (b i))))) :=
      congrArg (fun k => b.coord i (k.hom (b i))) h
    simpa using h'

lemma noncomm : ¬ ∀ x y : ℍ[ℝ], x * y = y * x := by
  intro h
  let i : ℍ[ℝ] := ⟨0, 1, 0, 0⟩
  let j : ℍ[ℝ] := ⟨0, 0, 1, 0⟩
  have h1 : (i * j).imK = i.re * j.imK + i.imI * j.imJ - i.imJ * j.imI + i.imK * j.re := Quaternion.imK_mul i j
  have h2 : (j * i).imK = j.re * i.imK + j.imI * i.imJ - j.imJ * i.imI + j.imK * i.re := Quaternion.imK_mul j i
  rw [h i j, h2] at h1
  norm_num [i, j] at h1
end Aux495430

open OMA.S_mo_495430 Aux495430 CategoryTheory Limits MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_495430.main := by
  refine ⟨fun C _ _ _ _ X => isZero_of_cartesianClosed C X, fun C _ => ⟨giraud1 C, giraud2 C⟩,
    fun E _ _ _ _ C _ L i adj _ _ => ⟨day1 adj, day2 adj⟩, fun R _ => ⟨?_, exists_of_comm⟩,
    fun D _ => ⟨comm_of_closed, fun h => ?_⟩, ⟨⟨inferInstance, inferInstance⟩, fun h => noncomm (comm_of_closed h)⟩⟩
  · rintro ⟨_, _, _, ⟨e⟩⟩ x y
    exact comm_of_unit e x y
  · obtain ⟨M, _, h, _⟩ := exists_of_comm h
    exact ⟨M, h⟩
