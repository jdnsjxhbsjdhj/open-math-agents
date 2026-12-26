import OMAStatements.S_mo_443059
import Mathlib

universe u
namespace Aux443059
open OMA.S_mo_443059 CategoryTheory Limits Opposite WeakDual WeakDual.CharacterSpace regularTopology
universe w

lemma eval_eq (T : CompHaus.{u}) (t : T) (g : C(T, ℂ)) : (homeoEval T ℂ t) g = g t := rfl

instance : functions.{u}.Faithful where
  map_injective {S T} f g h := by
    apply Quiver.Hom.unop_inj
    ext t
    apply (homeoEval S.unop ℂ).injective
    ext k
    exact congrArg (fun φ : C(S.unop, ℂ) →⋆ₐ[ℂ] C(T.unop, ℂ) => φ k t) h

lemma full_aux (S T : Type u) [TopologicalSpace S] [CompactSpace S] [T2Space S] [TopologicalSpace T] [CompactSpace T] [T2Space T]
    (φ : C(S, ℂ) →⋆ₐ[ℂ] C(T, ℂ)) : ∃ f : C(T, S), ContinuousMap.compStarAlgHom' ℂ ℂ f = φ := by
  let a : C(T, characterSpace ℂ C(S, ℂ)) := (compContinuousMap φ).comp ⟨homeoEval T ℂ, (homeoEval T ℂ).continuous⟩
  let f : C(T, S) := ⟨fun t => (homeoEval S ℂ).symm (a t), (homeoEval S ℂ).symm.continuous.comp a.continuous⟩
  refine ⟨f, StarAlgHom.ext fun k => ContinuousMap.ext fun t => ?_⟩
  have h : homeoEval S ℂ (f t) = a t := (homeoEval S ℂ).apply_symm_apply _
  exact congrArg (fun χ : characterSpace ℂ C(S, ℂ) => χ k) h

instance : functions.{u}.Full where
  map_surjective {S T} φ := by
    obtain ⟨f, hf⟩ := full_aux S.unop T.unop φ
    exact ⟨(CompHausLike.ofHom _ f).op, hf⟩

def isoOf {A B : CommCStar.{u}} (e : A.carrier ≃⋆ₐ[ℂ] B.carrier) : A ≅ B where
  hom := (e : A.carrier →⋆ₐ[ℂ] B.carrier)
  inv := (e.symm : B.carrier →⋆ₐ[ℂ] A.carrier)
  hom_inv_id := StarAlgHom.ext fun x => e.symm_apply_apply x
  inv_hom_id := StarAlgHom.ext fun x => e.apply_symm_apply x

instance : functions.{u}.EssSurj where
  mem_essImage A := ⟨op (CompHaus.of (characterSpace ℂ A.carrier)), ⟨(isoOf (B := functions.obj _) (gelfandStarTransform A.carrier)).symm⟩⟩

instance isEq : functions.{u}.IsEquivalence where

lemma mono_iff (A B : CommCStar.{u}) (f : A ⟶ B) : Mono f ↔ Function.Injective (show A.carrier →⋆ₐ[ℂ] B.carrier from f) := by
  constructor
  · intro hf
    let α := functions.objObjPreimageIso A
    let β := functions.objObjPreimageIso B
    obtain ⟨g, hg⟩ := functions.map_surjective (α.hom ≫ f ≫ β.inv)
    haveI : Mono (functions.map g) := by rw [hg]; infer_instance
    haveI : Mono g := functions.mono_of_mono_map inferInstance
    haveI : Epi g.unop := inferInstance
    have hs : Function.Surjective g.unop := (CompHaus.epi_iff_surjective _).1 inferInstance
    have hinj : Function.Injective (ContinuousMap.compStarAlgHom' ℂ ℂ g.unop.hom.hom) := by
      intro k l h
      ext t
      obtain ⟨s, rfl⟩ := hs t
      exact congrArg (fun m : C(_, ℂ) => m s) h
    have he : f = α.inv ≫ functions.map g ≫ β.hom := by rw [hg]; simp
    have h1 : Function.Injective (show A.carrier →⋆ₐ[ℂ] (functions.obj _).carrier from α.inv) := by
      intro x y h
      have := congrArg (show (functions.obj _).carrier →⋆ₐ[ℂ] A.carrier from α.hom) h
      have e := α.inv_hom_id
      have ex := congrArg (fun k : A.carrier →⋆ₐ[ℂ] A.carrier => k x) e
      have ey := congrArg (fun k : A.carrier →⋆ₐ[ℂ] A.carrier => k y) e
      exact ex.symm.trans (this.trans ey)
    have h2 : Function.Injective (show (functions.obj _).carrier →⋆ₐ[ℂ] B.carrier from β.hom) := by
      intro x y h
      have := congrArg (show B.carrier →⋆ₐ[ℂ] (functions.obj _).carrier from β.inv) h
      have e := β.hom_inv_id
      have ex := congrArg (fun k : (functions.obj _).carrier →⋆ₐ[ℂ] (functions.obj _).carrier => k x) e
      have ey := congrArg (fun k : (functions.obj _).carrier →⋆ₐ[ℂ] (functions.obj _).carrier => k y) e
      exact ex.symm.trans (this.trans ey)
    rw [he]
    exact h2.comp (hinj.comp h1)
  · intro hf
    refine ⟨fun g h e => ?_⟩
    apply StarAlgHom.ext
    intro x
    apply hf
    exact congrArg (fun k => (show _ →⋆ₐ[ℂ] _ from k) x) e

lemma hasPushouts : HasPushouts CommCStar.{u} :=
  Adjunction.hasColimitsOfShape_of_equivalence functions.inv

/-- Compact Hausdorff spaces are the opposite of commutative unital C*-algebras. -/
noncomputable def eq : CompHaus.{u} ≌ CommCStar.{u}ᵒᵖ :=
  (opOpEquivalence CompHaus.{u}).symm.trans functions.asEquivalence.op

lemma effEpi {X Y : CommCStar.{u}ᵒᵖ} (π : X ⟶ Y) : EffectiveEpi π ↔ Epi π := by
  constructor
  · intro _; infer_instance
  · intro h
    have h2 : EffectiveEpi (eq.{u}.inverse.map π) :=
      ((CompHaus.effectiveEpi_tfae (eq.{u}.inverse.map π)).out 1 0).1 (inferInstance : Epi (eq.{u}.inverse.map π))
    exact eq.{u}.inverse.effectiveEpi_of_map π h2

lemma gluing_iff (X : CommCStar.{u} ⥤ Type w) : EqualizerCondition (functions ⋙ X) ↔ Gluing X := by
  have i : eq.op.inverse ⋙ functions ⋙ X ≅ unopUnop _ ⋙ X :=
    Functor.isoWhiskerRight (Functor.isoWhiskerLeft (unopUnop _) (functions.asEquivalence.counitIso) ≪≫ Functor.rightUnitor _) X
  rw [equalizerCondition_iff_of_equivalence (functions ⋙ X) eq]
  constructor
  · intro h A B P f i₀ i₁ hf hP
    have h' := equalizerCondition_of_natIso i h
    haveI : EffectiveEpi f.op := (effEpi _).2 inferInstance
    have hb := h'.bijective_mapToEqualizer_pullback' (π := f.op) (PullbackCone.mk i₀.op i₁.op hP.op.flip.w) hP.op.flip.isLimit
    refine ⟨fun x _ => ?_, fun x _ y _ e => hb.1 (Subtype.ext e), fun x hx => ?_⟩
    · change X.map i₀ (X.map f x) = X.map i₁ (X.map f x)
      rw [← FunctorToTypes.map_comp_apply, ← FunctorToTypes.map_comp_apply, hP.w]
    · obtain ⟨a, ha⟩ := hb.2 ⟨x, hx⟩
      exact ⟨a, trivial, congrArg Subtype.val ha⟩
  · intro h
    apply equalizerCondition_of_natIso i.symm
    apply EqualizerCondition.mk'
    intro U V π _ c hc
    have hp : IsPullback c.fst c.snd π π := ⟨⟨c.condition⟩, ⟨IsLimit.ofIsoLimit hc (PullbackCone.eta c)⟩⟩
    have hP : IsPushout π.unop π.unop c.fst.unop c.snd.unop := hp.unop.flip
    haveI : Epi π := inferInstance
    obtain ⟨-, h2, h3⟩ := h _ _ _ π.unop _ _ inferInstance hP
    refine ⟨fun x y e => h2 trivial trivial (congrArg Subtype.val e), fun ⟨x, hx⟩ => ?_⟩
    obtain ⟨a, -, ha⟩ := h3 hx
    exact ⟨a, Subtype.ext ha⟩

lemma pfp_iff (X : CommCStar.{u} ⥤ Type w) : PreservesFiniteProducts (functions ⋙ X) ↔ PreservesFiniteProducts X := by
  constructor
  · intro h
    have i : functions.inv ⋙ functions ⋙ X ≅ X :=
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight functions.asEquivalence.counitIso X ≪≫ Functor.leftUnitor _
    exact ⟨fun n => preservesLimitsOfShape_of_natIso i⟩
  · intro h
    exact ⟨fun n => inferInstance⟩

lemma sheaf_iff (X : CommCStar.{u} ⥤ Type w) :
    Presheaf.IsSheaf (coherentTopology CompHaus.{u}) (functions ⋙ X) ↔ PreservesFiniteProducts X ∧ Gluing X := by
  rw [Presheaf.isSheaf_iff_preservesFiniteProducts_and_equalizerCondition, pfp_iff, gluing_iff]
end Aux443059

universe w

open OMA.S_mo_443059 Aux443059 CategoryTheory Limits Opposite in
instance Aux443059.closed : IsCondensed.{w, u}.IsClosedUnderIsomorphisms where
  of_iso {X Y} i h := by
    rw [IsCondensed, ← sheaf_iff] at h ⊢
    exact (Presheaf.isSheaf_of_iso_iff (Functor.isoWhiskerLeft functions i)).1 h

open OMA.S_mo_443059 Aux443059 CategoryTheory Limits Opposite in
lemma Aux443059.last : ∃ e : CondensedSet.{u} ≌ IsCondensed.{u + 1, u}.FullSubcategory,
      ∀ Y : CondensedSet.{u}, Nonempty (functions ⋙ (e.functor.obj Y).obj ≅ Y.obj) := by
  let e := (functions.{u}.asEquivalence.congrLeft (E := Type (u + 1)))
  have j : ∀ Y : CompHaus.{u}ᵒᵖ ⥤ Type (u + 1), functions ⋙ e.functor.obj Y ≅ Y := fun Y =>
    (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight functions.asEquivalence.unitIso.symm Y ≪≫ Functor.leftUnitor _
  refine ⟨e.congrFullSubcategory ?_, fun Y => ⟨j Y.obj⟩⟩
  ext Y
  change IsCondensed (e.functor.obj Y) ↔ _
  rw [IsCondensed, ← sheaf_iff]
  exact Presheaf.isSheaf_of_iso_iff (j Y)

open OMA.S_mo_443059 Aux443059 CategoryTheory Limits Opposite in
theorem OMA.solution : type_of% @OMA.S_mo_443059.main :=
  ⟨inferInstance, mono_iff, hasPushouts, sheaf_iff, Aux443059.last⟩
