import OMAStatements.S_mo_308970
import Mathlib

open CategoryTheory AlgebraicGeometry Limits Opposite

universe u v w w'

namespace OMA_Helpers
open OMA.S_mo_308970

lemma localFactor {X : Scheme.{u}} {T V : Over X} (g : T ⟶ V) :
    ∃ R ∈ (Scheme.zariskiTopology.over X) T, ∀ (T' : Over X) (f : T' ⟶ T), R f →
      ∃ (S : Over X) (c : T' ⟶ S) (j : S ⟶ V), IsAffine S.left ∧ IsOpenImmersion j.left ∧
        f ≫ g = c ≫ j := by
  let R : Sieve T :=
    { arrows := fun T' f => ∃ (S : Over X) (c : T' ⟶ S) (j : S ⟶ V), IsAffine S.left ∧
        IsOpenImmersion j.left ∧ f ≫ g = c ≫ j
      downward_closed := by
        rintro A B f ⟨S, c, j, h1, h2, h3⟩ k
        exact ⟨S, k ≫ c, j, h1, h2, by simp [h3]⟩ }
  refine ⟨R, ?_, fun T' f h => h⟩
  rw [GrothendieckTopology.mem_over_iff]
  let U : T.left.OpenCover := V.left.affineCover.pullback₁ g.left
  have key : ∀ i : V.left.affineCover.I₀, (Sieve.overEquiv T R) (U.f i) := by
    intro i
    rw [Sieve.overEquiv_iff]
    have e := pullback.condition (f := g.left) (g := V.left.affineCover.f i)
    have i1 : IsAffine (V.left.affineCover.X i) := inferInstance
    have i2 : IsOpenImmersion (V.left.affineCover.f i) := inferInstance
    refine ⟨Over.mk (V.left.affineCover.f i ≫ V.hom),
      Over.homMk (pullback.snd g.left (V.left.affineCover.f i)) ?_,
      Over.homMk (V.left.affineCover.f i) rfl, i1, i2, ?_⟩
    · change pullback.snd g.left (V.left.affineCover.f i) ≫ V.left.affineCover.f i ≫ V.hom =
        pullback.fst g.left (V.left.affineCover.f i) ≫ T.hom
      rw [← reassoc_of% e, Over.w]
    · ext1
      exact e
  refine GrothendieckTopology.superset_covering _ ?_ U.mem_grothendieckTopology
  rw [Sieve.generate_le_iff]
  rintro Z _ ⟨i⟩
  exact key i

lemma atlasOf (X : Scheme.{u}) (P : ObjectProperty (Over X)) (hP : SmAff X ≤ P) :
    HasAtlas (Scheme.zariskiTopology.over X) P := by
  intro T
  obtain ⟨R, hR, h⟩ := localFactor (Over.mkIdTerminal.from T)
  refine ⟨R, hR, fun T' f hf => ?_⟩
  obtain ⟨S, c, j, h1, h2, h3⟩ := h T' f hf
  refine ⟨S, hP _ ⟨h1, ?_⟩, ⟨c⟩⟩
  have : S.hom = j.left := by simpa using (Over.w j).symm
  rw [this]; infer_instance

lemma refAff (X : Scheme.{u}) :
    HasCommonRefinements (Scheme.zariskiTopology.over X) (Aff X) := by
  intro T S₁ S₂ a₁ a₂ _ _
  obtain ⟨R, hR, h⟩ := localFactor (prod.lift a₁ a₂)
  refine ⟨R, hR, fun T' f hf => ?_⟩
  obtain ⟨S, c, j, h1, h2, h3⟩ := h T' f hf
  refine ⟨S, c, j ≫ prod.fst, j ≫ prod.snd, h1, ?_, ?_⟩
  · rw [← reassoc_of% h3, prod.lift_fst]
  · rw [← reassoc_of% h3, prod.lift_snd]

lemma refSm (X : Scheme.{u}) :
    HasCommonRefinements (Scheme.zariskiTopology.over X) (SmAff X) := by
  intro T S₁ S₂ a₁ a₂ hS₁ hS₂
  have := hS₁.2
  have := hS₂.2
  let Y : Over X := Over.mk (pullback.fst S₁.hom S₂.hom ≫ S₁.hom)
  let p₁ : Y ⟶ S₁ := Over.homMk (pullback.fst S₁.hom S₂.hom) rfl
  let p₂ : Y ⟶ S₂ := Over.homMk (pullback.snd S₁.hom S₂.hom) pullback.condition.symm
  have e : a₁.left ≫ S₁.hom = a₂.left ≫ S₂.hom := (Over.w a₁).trans (Over.w a₂).symm
  let g : T ⟶ Y := Over.homMk (pullback.lift a₁.left a₂.left e)
    ((pullback.lift_fst_assoc _ _ e _).trans (Over.w a₁))
  have g1 : g ≫ p₁ = a₁ := by ext1; exact pullback.lift_fst _ _ e
  have g2 : g ≫ p₂ = a₂ := by ext1; exact pullback.lift_snd _ _ e
  have hY : Smooth Y.hom := by dsimp [Y]; infer_instance
  obtain ⟨R, hR, h⟩ := localFactor g
  refine ⟨R, hR, fun T' f hf => ?_⟩
  obtain ⟨S, c, j, h1, h2, h3⟩ := h T' f hf
  refine ⟨S, c, j ≫ p₁, j ≫ p₂, ⟨h1, ?_⟩, ?_, ?_⟩
  · rw [← Over.w j]; infer_instance
  · rw [← reassoc_of% h3, g1]
  · rw [← reassoc_of% h3, g2]

lemma descent (E : Type v) [Category.{w'} E] (J : GrothendieckTopology E) (P : ObjectProperty E)
    (hA : HasAtlas J P) (hC : HasCommonRefinements J P) (F : Eᵒᵖ ⥤ Type w)
    (hF : Presieve.IsSheaf J F) : Function.Bijective (restrictSections P.ι F) := by
  constructor
  · intro x y hxy
    apply Subtype.ext
    funext T
    obtain ⟨R, hR, h⟩ := hA T.unop
    refine (hF R hR).isSeparatedFor.ext fun T' f hf => ?_
    obtain ⟨S, hS, ⟨g⟩⟩ := h T' f hf
    have e : x.1 (op S) = y.1 (op S) :=
      congrFun (congrArg Subtype.val hxy) (op (⟨S, hS⟩ : P.FullSubcategory))
    have h1 := x.2 f.op
    have h2 := y.2 f.op
    have h3 := x.2 g.op
    have h4 := y.2 g.op
    exact h1.trans (h3.symm.trans ((congrArg _ e).trans (h4.trans h2.symm)))
  · intro y
    have indep : ∀ (T S₁ S₂ : E) (h₁ : P S₁) (h₂ : P S₂) (a₁ : T ⟶ S₁) (a₂ : T ⟶ S₂),
        F.map a₁.op (y.1 (op ⟨S₁, h₁⟩)) = F.map a₂.op (y.1 (op ⟨S₂, h₂⟩)) := by
      intro T S₁ S₂ h₁ h₂ a₁ a₂
      obtain ⟨R, hR, h⟩ := hC T S₁ S₂ a₁ a₂ h₁ h₂
      refine (hF R hR).isSeparatedFor.ext fun T' f hf => ?_
      obtain ⟨S, c, q₁, q₂, hS, e₁, e₂⟩ := h T' f hf
      have k₁ : F.map q₁.op (y.1 (op ⟨S₁, h₁⟩)) = y.1 (op ⟨S, hS⟩) :=
        y.2 (Quiver.Hom.op (X := (⟨S, hS⟩ : P.FullSubcategory)) (Y := ⟨S₁, h₁⟩) (P.homMk q₁))
      have k₂ : F.map q₂.op (y.1 (op ⟨S₂, h₂⟩)) = y.1 (op ⟨S, hS⟩) :=
        y.2 (Quiver.Hom.op (X := (⟨S, hS⟩ : P.FullSubcategory)) (Y := ⟨S₂, h₂⟩) (P.homMk q₂))
      simp only [← FunctorToTypes.map_comp_apply, ← op_comp, e₁, e₂]
      simp only [op_comp, FunctorToTypes.map_comp_apply, k₁, k₂]
    have ex : ∀ T : E, ∃ t : F.obj (op T), ∀ (T' : E) (f : T' ⟶ T) (S : E) (hS : P S)
        (g : T' ⟶ S), F.map f.op t = F.map g.op (y.1 (op ⟨S, hS⟩)) := by
      intro T
      obtain ⟨R, hR, h⟩ := hA T
      choose S hS g using h
      let fam : Presieve.FamilyOfElements F R.arrows := fun T' f hf =>
        F.map (g T' f hf).some.op (y.1 (op ⟨S T' f hf, hS T' f hf⟩))
      have hfam : fam.Compatible := by
        intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ _
        simp only [fam, ← FunctorToTypes.map_comp_apply, ← op_comp]
        exact indep _ _ _ _ _ _ _
      obtain ⟨t, ht, -⟩ := hF R hR fam hfam
      refine ⟨t, fun T' f S' hS' g' => ?_⟩
      refine (hF _ (J.pullback_stable f hR)).isSeparatedFor.ext fun T'' k hk => ?_
      have := ht (k ≫ f) hk
      simp only [← FunctorToTypes.map_comp_apply, ← op_comp]
      rw [this]
      simp only [fam]
      exact indep _ _ _ _ _ _ _
    choose t ht using ex
    refine ⟨⟨fun T => t T.unop, ?_⟩, ?_⟩
    · intro A B f
      obtain ⟨R, hR, h⟩ := hA B.unop
      refine (hF R hR).isSeparatedFor.ext fun T' k hk => ?_
      obtain ⟨S, hS, ⟨g⟩⟩ := h T' k hk
      refine Eq.trans ?_ (ht _ _ k S hS g).symm
      refine Eq.trans ?_ (ht _ _ (k ≫ f.unop) S hS g)
      exact (FunctorToTypes.map_comp_apply F f k.op _).symm
    · apply Subtype.ext
      funext T
      have := ht T.unop.obj T.unop.obj (𝟙 _) T.unop.obj T.unop.property (𝟙 _)
      simp only [op_id, FunctorToTypes.map_id_apply] at this
      exact this

lemma evalBij {E : Type v} [Category.{w'} E] (F : Eᵒᵖ ⥤ Type w) (T : E) (hT : IsTerminal T) :
    Function.Bijective (evalSections F T) := by
  constructor
  · intro x y h
    apply Subtype.ext
    funext A
    exact (x.2 (hT.from A.unop).op).symm.trans ((congrArg _ h).trans (y.2 (hT.from A.unop).op))
  · intro t
    refine ⟨⟨fun A => F.map (hT.from A.unop).op t, ?_⟩, ?_⟩
    · intro A B f
      refine (FunctorToTypes.map_comp_apply F _ f t).symm.trans ?_
      have : (hT.from A.unop).op ≫ f = (hT.from B.unop).op :=
        Quiver.Hom.unop_inj (hT.hom_ext _ _)
      rw [this]
    · change F.map (hT.from T).op t = t
      rw [hT.hom_ext (hT.from T) (𝟙 T), op_id, FunctorToTypes.map_id_apply]

lemma affineOfTerminal (X : Scheme.{u}) (T : (Aff X).FullSubcategory) (hT : IsTerminal T) :
    IsAffine X := by
  let F := yoneda.obj T.obj
  have hF : Presieve.IsSheaf (Scheme.zariskiTopology.over X) F :=
    GrothendieckTopology.Subcanonical.isSheaf_of_isRepresentable _
  obtain ⟨x, -⟩ := (descent _ _ _ (atlasOf X (Aff X) fun _ h => h.1) (refAff X) F hF).2
    ⟨fun A => (hT.from A.unop).hom, fun {A B} f => by
      have := hT.hom_ext (f.unop ≫ hT.from A.unop) (hT.from B.unop)
      exact congrArg (fun k => k.hom) this⟩
  let s : Over.mk (𝟙 X) ⟶ T.obj := x.1 (op (Over.mk (𝟙 X)))
  have h1 : s.left ≫ T.obj.hom = 𝟙 X := Over.w s
  have h2 : Over.mkIdTerminal.from T.obj ≫ s = 𝟙 T.obj :=
    congrArg (fun k => k.hom) (hT.hom_ext ((Aff X).homMk (Over.mkIdTerminal.from T.obj ≫ s)) (𝟙 T))
  have h3 : T.obj.hom ≫ s.left = 𝟙 _ := by
    have := congrArg (fun k => k.left) h2
    simpa using this
  have : IsAffine T.obj.left := T.property
  have : IsIso s.left := ⟨T.obj.hom, h1, h3⟩
  exact IsAffine.of_isIso s.left

end OMA_Helpers

open OMA_Helpers OMA.S_mo_308970 in
theorem OMA.solution : type_of% @OMA.S_mo_308970.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro X _
    have key : ∀ f : (Aff X).FullSubcategory, ∃ Z : StructuredArrow f (incl X),
        Nonempty (IsTerminal Z) ∧ IsIso Z.right.obj.hom := by
      intro f
      let O : (SmAff X).FullSubcategory :=
        ⟨Over.mk (𝟙 X), ⟨(inferInstance : IsAffine X), (inferInstance : Smooth (𝟙 X))⟩⟩
      let Z : StructuredArrow f (incl X) :=
        StructuredArrow.mk (Y := O) ((Aff X).homMk (Over.mkIdTerminal.from f.obj))
      refine ⟨Z, ⟨IsTerminal.ofUniqueHom (fun W => StructuredArrow.homMk
        ((SmAff X).homMk (Over.mkIdTerminal.from W.right.obj)) ?_) ?_⟩, ?_⟩
      · apply ObjectProperty.hom_ext
        exact Over.mkIdTerminal.hom_ext _ _
      · intro W m
        apply StructuredArrow.hom_ext
        apply ObjectProperty.hom_ext
        exact Over.mkIdTerminal.hom_ext _ _
      · change IsIso (𝟙 X)
        infer_instance
    refine ⟨key, ⟨fun f => ?_⟩⟩
    obtain ⟨Z, ⟨hZ⟩, -⟩ := key f
    exact isConnected_of_isTerminal _ hZ
  · intro X
    constructor
    · rintro ⟨T, ⟨hT⟩⟩
      exact affineOfTerminal X T hT
    · intro h
      refine ⟨⟨Over.mk (𝟙 X), h⟩, ⟨IsTerminal.ofUniqueHom
        (fun W => (Aff X).homMk (Over.mkIdTerminal.from W.obj)) ?_⟩⟩
      intro W m
      apply ObjectProperty.hom_ext
      exact Over.mkIdTerminal.hom_ext _ _
  · intro E _ J P hA hC F hF
    exact descent E J P hA hC F hF
  · intro X F hF
    have h1 := descent _ _ _ (atlasOf X (Aff X) fun _ h => h.1) (refAff X) F hF
    have h2 := descent _ _ _ (atlasOf X (SmAff X) le_rfl) (refSm X) F hF
    exact ⟨evalBij F _ Over.mkIdTerminal, h1, h2, (Function.Bijective.of_comp_iff _ h1).1 h2⟩
