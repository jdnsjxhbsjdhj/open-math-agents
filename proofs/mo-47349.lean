import OMAStatements.S_mo_47349

open OMA.S_mo_47349 CategoryTheory Opposite Bicategory

namespace OMA.P47349

universe v u v' u'

variable {C : Type u} [Category.{v} C] {F : LocallyDiscrete Cᵒᵖ ⥤ᵖ Cat.{v', u'}}

theorem cls_eq {S : C} {M N : F.obj (.mk (op S))} : cls F M = cls F N ↔ Nonempty (M ≅ N) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem map_cls {S Y : C} (f : Y ⟶ S) (M : F.obj (.mk (op S))) :
    (isoClasses F).map f.op (cls F M) = cls F ((F.map f.op.toLoc).toFunctor.obj M) := rfl

theorem cls_surj {S : C} (x : (isoClasses F).obj (op S)) : ∃ M, cls F M = x := by
  induction x using Quotient.inductionOn with
  | h M => exact ⟨M, rfl⟩

/-- The member of a sieve given by an arrow. -/
abbrev idx {S : C} {R : Sieve S} {Y : C} (f : Y ⟶ S) (hf : R f) : R.arrows.category := ⟨Over.mk f, hf⟩

/-- An isomorphism of descent data gives isomorphisms of the objects. -/
def compIso {S : C} {R : Sieve S} {D D' : Desc F R} (e : D ≅ D') (i : R.arrows.category) : D.obj i ≅ D'.obj i where
  hom := e.hom.hom i
  inv := e.inv.hom i
  hom_inv_id := by rw [← Pseudofunctor.DescentData.comp_hom, e.hom_inv_id, Pseudofunctor.DescentData.id_hom]
  inv_hom_id := by rw [← Pseudofunctor.DescentData.comp_hom, e.inv_hom_id, Pseudofunctor.DescentData.id_hom]

theorem cls_of_iso {S : C} {R : Sieve S} {N : F.obj (.mk (op S))} {D : Desc F R} (e : triv F R N ≅ D) {Y : C}
    (f : Y ⟶ S) (hf : R f) : (isoClasses F).map f.op (cls F N) = cls F (D.obj (idx f hf)) := by
  rw [map_cls]
  exact cls_eq.2 ⟨compIso e (idx f hf)⟩

theorem locIso_iff {S : C} {R : Sieve S} {D : Desc F R} {M : F.obj (.mk (op S))} (h : LocIso D M) {Y : C}
    (f : Y ⟶ S) (hf : R f) : cls F (D.obj (idx f hf)) = (isoClasses F).map f.op (cls F M) := by
  rw [map_cls]
  exact cls_eq.2 (h (idx f hf))

theorem locIso_of {S : C} {R : Sieve S} {N M : F.obj (.mk (op S))}
    (h : ∀ (Y : C) (f : Y ⟶ S), R f → (isoClasses F).map f.op (cls F N) = (isoClasses F).map f.op (cls F M)) :
    LocIso (triv F R N) M := by
  intro i
  have h1 := h i.obj.left i.obj.hom i.property
  rw [map_cls, map_cls] at h1
  exact cls_eq.1 h1

theorem stack_iso {J : GrothendieckTopology C} (hF : F.IsStack J) {S : C} {R : Sieve S} (hR : R ∈ J S)
    {M N : F.obj (.mk (op S))} (h : Nonempty (triv F R M ≅ triv F R N)) : cls F M = cls F N := by
  have h1 := (F.isStackFor' R hR).isEquivalence
  obtain ⟨e⟩ := h
  exact cls_eq.2 ⟨(F.toDescentData (fun f : R.arrows.category => f.obj.hom)).preimageIso e⟩

theorem iso_triv {S : C} (R : Sieve S) {M N : F.obj (.mk (op S))} (h : cls F M = cls F N) :
    Nonempty (triv F R M ≅ triv F R N) := by
  obtain ⟨e⟩ := cls_eq.1 h
  exact ⟨(F.toDescentData (fun f : R.arrows.category => f.obj.hom)).mapIso e⟩

theorem part1 {J : GrothendieckTopology C} (hF : F.IsStack J) {S : C} {R : Sieve S} (hR : R ∈ J S)
    (M : F.obj (.mk (op S))) (D : Desc F R) (h : LocIso D M) :
    ∃ N : F.obj (.mk (op S)), Nonempty (triv F R N ≅ D) ∧
      (∀ (Y : C) (f : Y ⟶ S), R f → (isoClasses F).map f.op (cls F N) = (isoClasses F).map f.op (cls F M)) ∧
      (cls F N = cls F M ↔ Nonempty (D ≅ triv F R M)) := by
  have h1 := (F.isStackFor' R hR).isEquivalence
  let T := F.toDescentData (fun f : R.arrows.category => f.obj.hom)
  let e : triv F R (T.objPreimage D) ≅ D := T.objObjPreimageIso D
  refine ⟨T.objPreimage D, ⟨e⟩, fun Y f hf => ?_, fun h2 => ?_, fun ⟨h2⟩ => ?_⟩
  · rw [cls_of_iso e f hf, locIso_iff h f hf]
  · obtain ⟨e2⟩ := iso_triv R h2
    exact ⟨e.symm.trans e2⟩
  · exact stack_iso hF hR ⟨e.trans h2⟩

theorem part2 {J : GrothendieckTopology C} (hF : F.IsStack J) {S : C} {R : Sieve S} (hR : R ∈ J S) :
    Presieve.IsSeparatedFor (isoClasses F) R.arrows ↔
      ∀ (M : F.obj (.mk (op S))) (D : Desc F R), LocIso D M → Nonempty (D ≅ triv F R M) := by
  constructor
  · intro hs M D h
    obtain ⟨N, -, h2, h3⟩ := part1 hF hR M D h
    exact h3.1 (hs.ext fun Y f hf => h2 Y f hf)
  · intro h x t1 t2 h1 h2
    obtain ⟨N, rfl⟩ := cls_surj t1
    obtain ⟨M, rfl⟩ := cls_surj t2
    apply stack_iso hF hR
    apply h
    apply locIso_of
    intro Y f hf
    rw [h1 f hf, h2 f hf]

section Thin

variable (hsub : ∀ S (M N : F.obj S), Subsingleton (M ⟶ N))

include hsub

/-- Without automorphisms, local isomorphisms of descent data are compatible. -/
theorem desc_iso {S : C} {R : Sieve S} {D D' : Desc F R} (h : ∀ i, Nonempty (D.obj i ≅ D'.obj i)) :
    Nonempty (D ≅ D') :=
  ⟨Pseudofunctor.DescentData.isoMk (fun i => (h i).some)
    (fun _ _ _ _ _ _ _ _ => (hsub _ _ _).elim _ _)⟩

theorem part3a {J : GrothendieckTopology C} (hF : F.IsStack J) : Presieve.IsSheaf J (isoClasses F) := by
  intro S R hR x hx
  have h1 := (F.isStackFor' R hR).isEquivalence
  let T := F.toDescentData (fun f : R.arrows.category => f.obj.hom)
  choose ob hob using fun i : R.arrows.category => cls_surj (x i.obj.hom i.property)
  have hglue : ∀ ⦃Y : C⦄ (q : Y ⟶ S) ⦃i₁ i₂ : R.arrows.category⦄ (f₁ : Y ⟶ i₁.obj.left) (f₂ : Y ⟶ i₂.obj.left),
      f₁ ≫ i₁.obj.hom = q → f₂ ≫ i₂.obj.hom = q →
      Nonempty ((F.map f₁.op.toLoc).toFunctor.obj (ob i₁) ≅ (F.map f₂.op.toLoc).toFunctor.obj (ob i₂)) := by
    intro Y q i₁ i₂ f₁ f₂ h1 h2
    have h3 := hx f₁ f₂ i₁.property i₂.property (h1.trans h2.symm)
    rw [← hob i₁, ← hob i₂, map_cls, map_cls] at h3
    exact cls_eq.1 h3
  let D : Desc F R :=
    { obj := ob
      hom := fun Y q i₁ i₂ f₁ f₂ h1 h2 => (hglue q f₁ f₂ h1 h2).some.hom
      pullHom_hom := fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => (hsub _ _ _).elim _ _
      hom_self := fun _ _ _ _ _ => (hsub _ _ _).elim _ _
      hom_comp := fun _ _ _ _ _ _ _ _ _ _ _ => (hsub _ _ _).elim _ _ }
  let e : triv F R (T.objPreimage D) ≅ D := T.objObjPreimageIso D
  have ham : ∀ (Y : C) (f : Y ⟶ S) (hf : R f), (isoClasses F).map f.op (cls F (T.objPreimage D)) = x f hf := by
    intro Y f hf
    rw [cls_of_iso e f hf]
    exact hob (idx f hf)
  refine ⟨cls F (T.objPreimage D), fun Y f hf => ham Y f hf, ?_⟩
  intro t ht
  obtain ⟨N, rfl⟩ := cls_surj t
  apply stack_iso hF hR
  apply desc_iso hsub
  apply locIso_of
  intro Y f hf
  rw [ham Y f hf]
  exact ht f hf

theorem part3b (hG : ∀ S (M N : F.obj S) (φ : M ⟶ N), IsIso φ) {J : GrothendieckTopology C} (hP : Presieve.IsSheaf J (isoClasses F)) : F.IsStack J := by
  refine Pseudofunctor.IsStack.of_isStackFor fun S R hR => ?_
  have hR' := hP R hR
  let T := F.toDescentData (fun f : R.arrows.category => f.obj.hom)
  have hfaith : T.Faithful := ⟨fun _ => (hsub _ _ _).elim _ _⟩
  have hfull : T.Full := ⟨fun {M N} φ => by
    have h1 : cls F M = cls F N := by
      refine hR'.isSeparatedFor.ext fun Y f hf => ?_
      have h2 := hG _ _ _ (φ.hom (idx f hf))
      rw [map_cls, map_cls]
      exact cls_eq.2 ⟨@asIso _ _ _ _ (φ.hom (idx f hf)) h2⟩
    exact ⟨(cls_eq.1 h1).some.hom, Pseudofunctor.DescentData.hom_ext fun i => (hsub _ _ _).elim _ _⟩⟩
  have hess : T.EssSurj := ⟨fun D => by
    let x : Presieve.FamilyOfElements (isoClasses F) R.arrows := fun Y f hf => cls F (D.obj (idx f hf))
    have hx : x.Compatible := by
      intro Y₁ Y₂ Z g₁ g₂ f₁ f₂ h₁ h₂ h
      show (isoClasses F).map g₁.op (cls F _) = (isoClasses F).map g₂.op (cls F _)
      rw [map_cls, map_cls]
      exact cls_eq.2 ⟨D.iso (i₁ := idx f₁ h₁) (i₂ := idx f₂ h₂) (g₁ ≫ f₁) g₁ g₂ rfl h.symm⟩
    obtain ⟨t, ht, -⟩ := hR' x hx
    obtain ⟨N, rfl⟩ := cls_surj t
    refine ⟨N, desc_iso hsub fun i => ?_⟩
    have h1 := ht i.obj.hom i.property
    rw [map_cls] at h1
    exact cls_eq.1 h1⟩
  exact ⟨{ faithful := hfaith, full := hfull, essSurj := hess }⟩

end Thin

end OMA.P47349

open OMA.P47349

theorem OMA.solution : type_of% @OMA.S_mo_47349.main := by
  intro C _ J F hG
  refine ⟨fun hF S R hR M D h => part1 hF hR M D h, fun hF S R hR => part2 hF hR, fun hA => ?_⟩
  have hsub : ∀ S (M N : F.obj S), Subsingleton (M ⟶ N) := by
    intro S M N
    refine ⟨fun φ ψ => ?_⟩
    have h1 := hG S M N ψ
    have h2 := hA S M (φ ≫ inv ψ)
    rw [IsIso.comp_inv_eq, Category.id_comp] at h2
    exact h2
  exact ⟨fun hF => part3a hsub hF, fun hP => part3b hsub hG hP⟩
