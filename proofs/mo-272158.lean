import OMAStatements.S_mo_272158
import Mathlib

namespace OMA_Helpers

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian DerivedCategory Pretriangulated

variable {C : Type} [SmallCategory C] [Abelian C]

lemma aux [HasDerivedCategory.{0} C] {X Y : DerivedCategory C} {d d' : X ⟶ Y⟦(1 : ℤ)⟧}
    (h : d = d') : d ≫ (𝟙 Y)⟦(1 : ℤ)⟧' = 𝟙 X ≫ d' := by simp [h]

lemma shortExact_of_dist [HasDerivedCategory.{0} C] {X Y E : C} (i : Y ⟶ E) (p : E ⟶ X)
    (w : i ≫ p = 0)
    (d : (singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦(1 : ℤ)⟧)
    (hT : Triangle.mk ((singleFunctor C 0).map i) ((singleFunctor C 0).map p) d ∈ distTriang _) :
    (ShortComplex.mk i p w).ShortExact := by
  have h2 := HomologySequence.exact₂ _ hT 0
  have h1 := (HomologySequence.mono_homologyMap_mor₁_iff _ hT (-1) 0).2
    ((isZero_of_isGE ((singleFunctor C 0).obj X) 0 (-1) (by lia)).eq_of_src _ _)
  have h3 := (HomologySequence.epi_homologyMap_mor₂_iff _ hT 0 1).2
    ((isZero_of_isLE ((singleFunctor C 0).obj Y) 0 1 (by lia)).eq_of_tgt _ _)
  let S := ShortComplex.mk i p w
  have hS : (S.map (singleFunctor C 0 ⋙ homologyFunctor C 0)).ShortExact :=
    { exact := h2, mono_f := h1, epi_g := h3 }
  exact ShortComplex.shortExact_of_iso
    (S.mapNatIso (singleFunctorCompHomologyFunctorIso C 0) ≪≫ Iso.refl _) hS

lemma realize [HasExt.{0} C] {X Y : C} (e : Ext X Y 1) :
    ∃ (E : C) (i : Y ⟶ E) (p : E ⟶ X) (w : i ≫ p = 0)
      (h : (ShortComplex.mk i p w).ShortExact), h.extClass = e := by
  let := HasDerivedCategory.standard C
  let d : (singleFunctor C 0).obj X ⟶ ((singleFunctor C 0).obj Y)⟦(1 : ℤ)⟧ := e.hom
  obtain ⟨Z, f, g, hT⟩ := distinguished_cocone_triangle₂ d
  have hge : Z.IsGE 0 := by
    rw [isGE_iff]
    intro n hn
    exact (HomologySequence.exact₂ _ hT n).isZero_of_both_zeros
      ((isZero_of_isGE ((singleFunctor C 0).obj Y) 0 n hn).eq_of_src _ _)
      ((isZero_of_isGE ((singleFunctor C 0).obj X) 0 n hn).eq_of_tgt _ _)
  have hle : Z.IsLE 0 := by
    rw [isLE_iff]
    intro n hn
    exact (HomologySequence.exact₂ _ hT n).isZero_of_both_zeros
      ((isZero_of_isLE ((singleFunctor C 0).obj Y) 0 n hn).eq_of_src _ _)
      ((isZero_of_isLE ((singleFunctor C 0).obj X) 0 n hn).eq_of_tgt _ _)
  obtain ⟨E, ⟨φ⟩⟩ := exists_iso_singleFunctor_obj_of_isGE_of_isLE Z 0
  obtain ⟨i, hi⟩ := (singleFunctor C 0).map_surjective (f ≫ φ.hom)
  obtain ⟨p, hp⟩ := (singleFunctor C 0).map_surjective (φ.inv ≫ g)
  have e1 : (singleFunctor C 0).map i ≫ φ.inv = 𝟙 _ ≫ f := by simp [hi]
  have e2 : (singleFunctor C 0).map p ≫ 𝟙 _ = φ.inv ≫ g := by simp [hp]
  have hT' : Triangle.mk ((singleFunctor C 0).map i) ((singleFunctor C 0).map p) d ∈
      distTriang _ :=
    isomorphic_distinguished _ hT _ (Triangle.isoMk _ _ (Iso.refl _) φ.symm (Iso.refl _)
      e1 e2 (aux rfl))
  have w : i ≫ p = 0 := by
    apply (singleFunctor C 0).map_injective
    rw [Functor.map_comp, Functor.map_zero]
    exact comp_distTriang_mor_zero₁₂ _ hT'
  have h := shortExact_of_dist i p w d hT'
  refine ⟨E, i, p, w, h, ?_⟩
  ext
  rw [h.extClass_hom]
  obtain ⟨c, h2, h3⟩ := complete_distinguished_triangle_morphism _ _ h.singleTriangle_distinguished
    hT' (𝟙 _) (𝟙 _) ((Category.comp_id _).trans (Category.id_comp _).symm)
  obtain ⟨c', rfl⟩ := (singleFunctor C 0).map_surjective c
  have hc : c' = 𝟙 _ := by
    have := h.epi_g
    dsimp at this
    rw [← cancel_epi p]
    apply (singleFunctor C 0).map_injective
    rw [Functor.map_comp, Category.comp_id]
    exact h2.trans (Category.id_comp _)
  subst hc
  have h4 : h.singleδ ≫ (𝟙 ((singleFunctor C 0).obj Y))⟦(1 : ℤ)⟧' =
    (singleFunctor C 0).map (𝟙 X) ≫ d := h3
  rw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id, Category.id_comp] at h4
  exact (Category.comp_id _).symm.trans h4

lemma iso_of_eq [HasExt.{0} C] {X Y E E' : C} {i : Y ⟶ E} {p : E ⟶ X} {w : i ≫ p = 0}
    {i' : Y ⟶ E'} {p' : E' ⟶ X} {w' : i' ≫ p' = 0}
    (h : (ShortComplex.mk i p w).ShortExact) (h' : (ShortComplex.mk i' p' w').ShortExact)
    (he : h.extClass = h'.extClass) : Nonempty (E ≅ E') := by
  let := HasDerivedCategory.standard C
  have he' : h.singleδ = h'.singleδ := by
    rw [← h.extClass_hom, ← h'.extClass_hom, he]
  obtain ⟨b, h1, h2⟩ := complete_distinguished_triangle_morphism₂ _ _
    h.singleTriangle_distinguished h'.singleTriangle_distinguished (𝟙 _) (𝟙 _) (aux he')
  let ψ : h.singleTriangle ⟶ h'.singleTriangle :=
    { hom₁ := 𝟙 _, hom₂ := b, hom₃ := 𝟙 _, comm₁ := h1, comm₂ := h2, comm₃ := aux he' }
  have : IsIso b := isIso₂_of_isIso₁₃ ψ h.singleTriangle_distinguished
    h'.singleTriangle_distinguished (IsIso.id ((singleFunctor C 0).obj Y))
    (IsIso.id ((singleFunctor C 0).obj X))
  exact ⟨(singleFunctor C 0).preimageIso (@asIso _ _ _ _ b this)⟩

lemma ext_zero [HasExt.{0} C] {X Y : C} (hY : IsZero Y) {n : ℕ} (x : Ext X Y n) : x = 0 := by
  rw [← Ext.comp_mk₀_id x, hY.eq_of_src (𝟙 Y) 0, Ext.mk₀_zero, Ext.comp_zero]

variable {A B : Type} [SmallCategory A] [SmallCategory B] [Abelian A] [Abelian B]
    [HasExt.{0} A] [HasExt.{0} B] (F : A ⥤ B) [F.Additive] [PreservesFiniteLimits F]
    [PreservesFiniteColimits F] [F.Full] [F.Faithful]

lemma inj (X Y : A) : Function.Injective (F.mapExtAddHom X Y 1) := by
  rw [injective_iff_map_eq_zero]
  intro e he
  obtain ⟨E, i, p, w, h, rfl⟩ := realize e
  rw [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_extClass] at he
  obtain ⟨s, hs⟩ := Ext.covariant_sequence_exact₃ (F.obj X) (h.map_of_exact F)
    (Ext.mk₀ (𝟙 (F.obj X))) (zero_add 1) (by rw [he]; exact Ext.comp_zero ..)
  obtain ⟨s, rfl⟩ := (Ext.mk₀_bijective _ _).2 s
  obtain ⟨s, rfl⟩ := F.map_surjective s
  have h1 : s ≫ p = 𝟙 X := by
    apply F.map_injective
    apply (Ext.mk₀_bijective _ _).1
    rw [F.map_comp, F.map_id]
    exact (Ext.mk₀_comp_mk₀ _ _).symm.trans hs
  have h2 : h.extClass = (Ext.mk₀ (s ≫ p)).comp h.extClass (zero_add 1) := by
    rw [h1]; exact (Ext.mk₀_id_comp _).symm
  rw [h2, ← Ext.mk₀_comp_mk₀_assoc]
  exact (congrArg (fun z => (Ext.mk₀ s).comp z (zero_add 1)) h.comp_extClass).trans
    (Ext.comp_zero ..)

lemma surj_of_equiv [F.IsEquivalence] (X Y : A) : Function.Surjective (F.mapExtAddHom X Y 1) := by
  intro e
  obtain ⟨E, i, p, w, h, rfl⟩ := realize e
  let φ := F.objObjPreimageIso E
  obtain ⟨i', hi⟩ := F.map_surjective (i ≫ φ.inv)
  obtain ⟨p', hp⟩ := F.map_surjective (φ.hom ≫ p)
  have w' : i' ≫ p' = 0 := by
    apply F.map_injective
    simp [hi, hp, w]
  have e1 : 𝟙 _ ≫ i = F.map i' ≫ φ.hom := by simp [hi]
  have e2 : φ.hom ≫ p = F.map p' ≫ 𝟙 _ := by simp [hp]
  let S := ShortComplex.mk i' p' w'
  let ε : S.map F ≅ ShortComplex.mk i p w :=
    ShortComplex.isoMk (Iso.refl _) φ (Iso.refl _) e1 e2
  have hF : (S.map F).ShortExact := ShortComplex.shortExact_of_iso ε.symm h
  have hS : S.ShortExact :=
    { exact := F.reflects_exact_of_faithful _ hF.exact
      mono_f := F.mono_of_mono_map hF.mono_f
      epi_g := F.epi_of_epi_map hF.epi_g }
  refine ⟨hS.extClass, ?_⟩
  rw [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_extClass]
  have := ShortComplex.ShortExact.extClass_naturality (hS.map_of_exact F) h ε.hom
  exact (Ext.comp_mk₀_id _).symm.trans (this.trans (Ext.mk₀_id_comp _))

open OMA.S_mo_272158 ZeroObject

lemma ess (T : ℤ → A) (hT : ∀ X : B, Iterated (fun n => F.obj (T n)) X)
    (hs : ∀ (n : ℤ) (X : A), Function.Surjective (F.mapExtAddHom (T n) X 1)) :
    F.IsEquivalence := by
  have key : ∀ X : B, Iterated (fun n => F.obj (T n)) X → ∃ Y, Nonempty (F.obj Y ≅ X) := by
    intro X hX
    induction hX with
    | zero X hX => exact ⟨0, ⟨(F.map_isZero (isZero_zero A)).iso hX⟩⟩
    | ext S hS n e _ ih =>
      obtain ⟨Y, ⟨u⟩⟩ := ih
      have w : (u.hom ≫ S.f) ≫ (S.g ≫ e.hom) = 0 := by simp
      let ε : S ≅ ShortComplex.mk (u.hom ≫ S.f) (S.g ≫ e.hom) w :=
        ShortComplex.isoMk u.symm (Iso.refl _) e (by simp) (by simp)
      have h := ShortComplex.shortExact_of_iso ε hS
      obtain ⟨x, hx⟩ := hs n Y h.extClass
      obtain ⟨E, i, p, w', h', rfl⟩ := realize x
      rw [Functor.mapExtAddHom_apply, Ext.mapExactFunctor_extClass] at hx
      exact ⟨E, iso_of_eq (h'.map_of_exact F) h hx⟩
  have : F.EssSurj := ⟨fun X => key X (hT X)⟩
  exact { }

lemma ext2 (T : ℤ → A) (h2 : ∀ n m : ℤ, Subsingleton (Ext (T n) (T m) 2)) (n : ℤ) (X : A)
    (hX : Iterated T X) : ∀ x : Ext (T n) X 2, x = 0 := by
  induction hX with
  | zero X hX => exact fun x => ext_zero hX x
  | ext S hS m e _ ih =>
    intro x
    have h0 : (x.comp (Ext.mk₀ S.g) (add_zero 2)) = 0 := by
      have h3 := (h2 n m).elim ((x.comp (Ext.mk₀ S.g) (add_zero 2)).comp (Ext.mk₀ e.hom)
        (add_zero 2)) 0
      have h4 := congrArg (fun z => z.comp (Ext.mk₀ e.inv) (add_zero 2)) h3
      simpa using h4
    obtain ⟨y, rfl⟩ := Ext.covariant_sequence_exact₂ _ hS x h0
    rw [ih y]; simp

lemma surj_step (T : ℤ → A) (h2 : ∀ n m : ℤ, Subsingleton (Ext (T n) (T m) 2))
    (hs : ∀ n m : ℤ, Function.Surjective (F.mapExtAddHom (T n) (T m) 1)) (n : ℤ) (X : A)
    (hX : Iterated T X) : Function.Surjective (F.mapExtAddHom (T n) X 1) := by
  induction hX with
  | zero X hX =>
    exact fun x => ⟨0, by rw [map_zero]; exact (ext_zero (F.map_isZero hX) x).symm⟩
  | ext S hS m e h1 ih =>
    intro x
    obtain ⟨a, ha⟩ := hs n m ((x.comp (Ext.mk₀ (F.map S.g)) (add_zero 1)).comp
      (Ext.mk₀ (F.map e.hom)) (add_zero 1))
    obtain ⟨b, hb⟩ := Ext.covariant_sequence_exact₃ (T n) hS (a.comp (Ext.mk₀ e.inv) (add_zero 1))
      (n₁ := 2) rfl (ext2 T h2 n _ h1 _)
    have hc : (x - F.mapExtAddHom _ _ 1 b).comp (Ext.mk₀ (F.map S.g)) (add_zero 1) = 0 := by
      have h5 := congrArg (Ext.mapExactFunctor F) hb
      rw [Functor.mapExtAddHom_apply] at ha
      rw [Ext.mapExactFunctor_comp, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀,
        Ext.mapExactFunctor_mk₀, ha] at h5
      rw [sub_eq_add_neg, Ext.add_comp, Ext.neg_comp, Functor.mapExtAddHom_apply, h5]
      simp [← Functor.map_comp]
    obtain ⟨y, hy⟩ := Ext.covariant_sequence_exact₂ _ (hS.map_of_exact F) _ hc
    obtain ⟨z, rfl⟩ := ih y
    refine ⟨z.comp (Ext.mk₀ S.f) (add_zero 1) + b, ?_⟩
    rw [map_add, Functor.mapExtAddHom_apply, Ext.mapExactFunctor_comp, Ext.mapExactFunctor_mk₀]
    exact eq_sub_iff_add_eq.1 hy

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_272158.main := by
  intro A B _ _ _ _ _ _ F _ _ _ _ _ T hT
  refine ⟨inj F, ⟨fun _ X Y => ⟨inj F X Y, surj_of_equiv F X Y⟩,
    fun h => ess F T hT fun n X => (h _ _).2⟩,
    ⟨fun _ n X => surj_of_equiv F _ _, ess F T hT⟩, fun hA h2 => ⟨fun _ n m => surj_of_equiv F _ _,
    fun h => ess F T hT fun n X => surj_step F T h2 h n X (hA X)⟩⟩
