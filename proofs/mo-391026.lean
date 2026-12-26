import OMAStatements.S_mo_391026

-- Credit: @pankajarm

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open OMA.S_mo_391026

namespace OMA.P_mo_391026

universe u

variable {C D : Type u} [SmallCategory C] [SmallCategory D]

def component (x : C) : ConnectedComponents C :=
  Quotient.mk (Zigzag.setoid C) x

lemma component_eq {x y : C} (f : x ⟶ y) : component x = component y :=
  Quotient.sound (Zigzag.of_hom f)

def nerveComponents (C : Type u) [SmallCategory C] :
    ConnectedComponents C ≃ (nerve C).π₀ where
  toFun := Quotient.lift (fun x => SSet.π₀.mk (nerveEquiv.symm x)) (by
    intro x y h
    change Zigzag x y at h
    induction h with
    | refl => rfl
    | tail _ step ih =>
      rcases step with ⟨⟨f⟩⟩ | ⟨⟨f⟩⟩
      · exact ih.trans (SSet.π₀.sound (nerve.edgeMk f))
      · exact ih.trans (SSet.π₀.sound (nerve.edgeMk f)).symm)
  invFun := SSet.π₀.lift (fun x => component (nerveEquiv x)) (fun _ _ e =>
    component_eq (nerve.homEquiv e))
  left_inv := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x => exact congrArg component (nerveEquiv.apply_symm_apply x)
  right_inv := by
    intro x
    induction x using SSet.π₀.rec with
    | mk x => exact congrArg SSet.π₀.mk (nerveEquiv.symm_apply_apply x)

lemma nerveComponents_natural (F : C ⥤ D) (x : ConnectedComponents C) :
    nerveComponents D (F.mapConnectedComponents x) =
      SSet.mapπ₀ (nerveMap F) (nerveComponents C x) := by
  induction x using Quotient.inductionOn with
  | _ x =>
    change SSet.π₀.mk (nerveEquiv.symm (F.obj x)) =
      SSet.mapπ₀ (nerveMap F) (SSet.π₀.mk (nerveEquiv.symm x))
    exact (congrArg (SSet.π₀.mk (X := nerve D)) (nerveMap_app_mk₀ F x).symm).trans
      (SSet.mapπ₀_mk (nerveMap F) (nerveEquiv.symm x)).symm

lemma components_bijective_of_nerve (F : C ⥤ D)
    (h : Function.Bijective (SSet.mapπ₀ (nerveMap F))) :
    Function.Bijective F.mapConnectedComponents := by
  have heq : F.mapConnectedComponents =
      (nerveComponents D).symm ∘ SSet.mapπ₀ (nerveMap F) ∘ nerveComponents C := by
    funext x
    exact (Equiv.eq_symm_apply _).2 (nerveComponents_natural F x)
  rw [heq]
  exact (nerveComponents D).symm.bijective.comp (h.comp (nerveComponents C).bijective)

lemma adjoint_components (F : C ⥤ D) (G : D ⥤ C)
    (hC : (𝟭 C ⟶ F ⋙ G) ⊕ (F ⋙ G ⟶ 𝟭 C))
    (hD : (𝟭 D ⟶ G ⋙ F) ⊕ (G ⋙ F ⟶ 𝟭 D)) :
    Function.Bijective F.mapConnectedComponents := by
  have hl : Function.LeftInverse G.mapConnectedComponents F.mapConnectedComponents := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      change component (G.obj (F.obj x)) = component x
      cases hC with
      | inl t => exact (component_eq (t.app x)).symm
      | inr t => exact component_eq (t.app x)
  have hr : Function.RightInverse G.mapConnectedComponents F.mapConnectedComponents := by
    intro x
    induction x using Quotient.inductionOn with
    | _ x =>
      change component (F.obj (G.obj x)) = component x
      cases hD with
      | inl t => exact (component_eq (t.app x)).symm
      | inr t => exact component_eq (t.app x)
  exact ⟨hl.injective, hr.surjective⟩

set_option maxHeartbeats 800000 in
lemma homotopy_components {X Y : SSet.{u}} {f g : X ⟶ Y} (h : SSet.Homotopy f g)
    (x : X.π₀) : SSet.mapπ₀ f x = SSet.mapπ₀ g x := by
  induction x using SSet.π₀.rec with
  | mk x =>
    rw [SSet.mapπ₀_mk, SSet.mapπ₀_mk]
    let h' := h.toSimplicialObjectHomotopy
    let q := h'.h (n := 0) 0 x
    have hf : Y.δ 1 q = f.app _ x :=
      types_congr_hom (h'.h_last_comp_δ_last 0) x
    have hg : Y.δ 0 q = g.app _ x :=
      types_congr_hom (h'.h_zero_comp_δ_zero 0) x
    rw [← hf, ← hg]
    exact SSet.π₀.sound (SSet.Edge.mk' q)

lemma direct_components {X Y : SSet.{u}} {f g : X ⟶ Y} (h : DirectHomotopy f g)
    (x : X.π₀) : SSet.mapπ₀ f x = SSet.mapπ₀ g x := by
  obtain h | h := h
  · obtain ⟨h⟩ := h
    exact homotopy_components h x
  · obtain ⟨h⟩ := h
    exact (homotopy_components h x).symm

lemma homotopy_inverse_components {X Y : SSet.{u}} {f : X ⟶ Y}
    (h : HasHomotopyInverse f) : Function.Bijective (SSet.mapπ₀ f) := by
  obtain ⟨g, hg₁, hg₂⟩ := h
  have hl : Function.LeftInverse (SSet.mapπ₀ g) (SSet.mapπ₀ f) := by
    intro x
    rw [← SSet.mapπ₀_comp_apply, direct_components hg₁, SSet.mapπ₀_id_apply]
  have hr : Function.RightInverse (SSet.mapπ₀ g) (SSet.mapπ₀ f) := by
    intro x
    rw [← SSet.mapπ₀_comp_apply, direct_components hg₂, SSet.mapπ₀_id_apply]
  exact ⟨hl.injective, hr.surjective⟩

noncomputable def realizedVertex {X : SSet.{u}} (v : X _⦋0⦌) : SSet.toTop.obj X :=
  SSet.toTop.map (SSet.yonedaEquiv.symm v) default

lemma realizedVertex_natural {X Y : SSet.{u}} (f : X ⟶ Y) (v : X _⦋0⦌) :
    SSet.toTop.map f (realizedVertex v) = realizedVertex (f.app _ v) := by
  rw [realizedVertex, realizedVertex, ← SSet.yonedaEquiv_symm_comp, Functor.map_comp]
  rfl

lemma realizedVertex_eq {X : SSet.{u}} (v : X _⦋0⦌) :
    TopCat.toSSetObj₀Equiv ((sSetTopAdj.unit.app X).app _ v) = realizedVertex v := by
  let a : Δ[0] ⟶ X := SSet.yonedaEquiv.symm v
  have h₁ : sSetTopAdj.homEquiv Δ[0] (SSet.toTop.obj X) (SSet.toTop.map a) =
      SSet.const ((sSetTopAdj.unit.app X).app _ v) := by
    calc
      _ = a ≫ sSetTopAdj.unit.app X :=
        (sSetTopAdj.homEquiv_unit _ _ _).trans (sSetTopAdj.unit.naturality a).symm
      _ = _ := (SSet.yonedaEquiv_symm_comp v _).trans (SSet.yonedaEquiv_symm_zero _)
  rw [sSetTopAdj_homEquiv_stdSimplex_zero] at h₁
  have h₂ := congrArg SSet.yonedaEquiv h₁
  simp only [SSet.yonedaEquiv_const] at h₂
  simpa only [Equiv.apply_symm_apply, realizedVertex, a] using
    (congrArg TopCat.toSSetObj₀Equiv h₂).symm

noncomputable def realizationComponentMap (X : SSet.{u}) :
    X.π₀ → ZerothHomotopy (SSet.toTop.obj X) :=
  TopCat.zerothHomotopyEquiv.symm ∘ SSet.mapπ₀ (sSetTopAdj.unit.app X)

lemma realizationComponentMap_mk {X : SSet.{u}} (v : X _⦋0⦌) :
    realizationComponentMap X (SSet.π₀.mk v) = ZerothHomotopy.mk (realizedVertex v) := by
  change TopCat.zerothHomotopyEquiv.symm
    (SSet.mapπ₀ (sSetTopAdj.unit.app X) (SSet.π₀.mk v)) = _
  rw [SSet.mapπ₀_mk, TopCat.zerothHomotopyEquiv_symm_mk]
  exact congrArg ZerothHomotopy.mk (realizedVertex_eq v)

lemma realizationComponentMap_natural {X Y : SSet.{u}} (f : X ⟶ Y) (x : X.π₀) :
    realizationComponentMap Y (SSet.mapπ₀ f x) =
      pathComponentMap (SSet.toTop.map f) (realizationComponentMap X x) := by
  induction x using SSet.π₀.rec with
  | mk v =>
    rw [SSet.mapπ₀_mk, realizationComponentMap_mk, realizationComponentMap_mk]
    change ZerothHomotopy.mk (realizedVertex (f.app _ v)) =
      ZerothHomotopy.mk (SSet.toTop.map f (realizedVertex v))
    rw [realizedVertex_natural]

/-- Every point in a realization is connected by a path to a vertex of its simplex. -/
lemma realizationComponentMap_surjective (X : SSet.{u}) :
    Function.Surjective (realizationComponentMap X) := by
  intro p
  obtain ⟨x, rfl⟩ := Quotient.exists_rep p
  let L := SSet.toTop.{u} ⋙ forget TopCat.{u}
  have hc := isColimitOfPreserves L (Presheaf.colimitOfRepresentable.{u} X)
  obtain ⟨j, t, ht⟩ := Types.jointly_surjective_of_isColimit hc x
  let n := j.unop.1.unop
  let a : SSet.stdSimplex.obj n ⟶ X := (Presheaf.coconeOfRepresentable X).ι.app j
  change SSet.toTop.map a t = x at ht
  let i : ⦋0⦌ ⟶ n := SimplexCategory.mkHom (OrderHom.const _ (0 : Fin (n.len + 1)))
  let b := SSet.yonedaEquiv (SSet.stdSimplex.map i ≫ a)
  refine ⟨SSet.π₀.mk b, ?_⟩
  rw [realizationComponentMap_mk, ← ht]
  have hv : realizedVertex b = SSet.toTop.map a (SSet.toTop.map (SSet.stdSimplex.map i) default) := by
    simp only [realizedVertex, b, Equiv.symm_apply_apply, Functor.map_comp]
    rfl
  rw [hv]
  let e := n.toTopHomeo
  let : PathConnectedSpace (SSet.toTop.obj (SSet.stdSimplex.obj n)) :=
    e.symm.surjective.pathConnectedSpace e.symm.continuous
  exact ZerothHomotopy.sound
    ((PathConnectedSpace.somePath (SSet.toTop.map (SSet.stdSimplex.map i) default) t).map
      (SSet.toTop.map a).hom.continuous)

/-- Label each simplex by the connected component of its vertices. -/
noncomputable def nerveLabels (C : Type u) [SmallCategory C] :
    nerve C ⟶ TopCat.toSSet.obj (TopCat.discrete.obj (ConnectedComponents C)) where
  app n := ↾fun q =>
    (TopCat.toSSetObjEquiv _ n).symm (ContinuousMap.const _ (component (q.obj 0)))
  naturality a b i := by
    apply ConcreteCategory.hom_ext
    intro q
    let T := TopCat.discrete.obj (ConnectedComponents C)
    change (TopCat.toSSetObjEquiv T b).symm
      (ContinuousMap.const _ (component (((nerve C).map i q).obj 0) : T)) =
      (TopCat.toSSet.obj T).map i
        ((TopCat.toSSetObjEquiv T a).symm (ContinuousMap.const _ (component (q.obj 0) : T)))
    let k : C(stdSimplex ℝ (Fin (a.unop.len + 1)), T) :=
      ContinuousMap.const _ (component (q.obj 0))
    refine (congrArg (TopCat.toSSetObjEquiv T b).symm
      (show _ = k.comp ⟨stdSimplex.map i.unop, by continuity⟩ from ?_)).trans
      (TopCat.toSSetObjEquiv_symm_naturality i.unop k).symm
    ext t
    exact (component_eq (q.map (homOfLE (Fin.zero_le _)))).symm

noncomputable def realizationLabel (C : Type u) [SmallCategory C] :
    SSet.toTop.obj (nerve C) ⟶ TopCat.discrete.obj (ConnectedComponents C) :=
  (sSetTopAdj.homEquiv _ _).symm (nerveLabels C)

lemma realizationLabel_vertex (x : C) :
    realizationLabel C (realizedVertex (nerveEquiv.symm x)) = component x := by
  rw [← realizedVertex_eq (X := nerve C) (nerveEquiv.symm x)]
  have hl : sSetTopAdj.unit.app (nerve C) ≫ TopCat.toSSet.map (realizationLabel C) =
      nerveLabels C := by
    exact (sSetTopAdj.homEquiv_unit _ _ (realizationLabel C)).symm.trans
      (Equiv.apply_symm_apply _ _)
  have he := ConcreteCategory.congr_hom
    (NatTrans.congr_app hl (op ⦋0⦌)) (nerveEquiv.symm x)
  exact congrArg TopCat.toSSetObj₀Equiv he

/-- A path cannot change the label because the label space is discrete. -/
lemma realizationComponentMap_injective_nerve (C : Type u) [SmallCategory C] :
    Function.Injective (realizationComponentMap (nerve C)) := by
  intro a b h
  obtain ⟨v, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨w, rfl⟩ := SSet.π₀.mk_surjective b
  obtain ⟨x, rfl⟩ := nerveEquiv.symm.surjective v
  obtain ⟨y, rfl⟩ := nerveEquiv.symm.surjective w
  have hv := (realizationComponentMap_mk (X := nerve C) (nerveEquiv.symm x)).symm.trans
    (h.trans (realizationComponentMap_mk (X := nerve C) (nerveEquiv.symm y)))
  have hj : Joined (realizedVertex (X := nerve C) (nerveEquiv.symm x))
      (realizedVertex (X := nerve C) (nerveEquiv.symm y)) := Quotient.exact hv
  have hlabel := (realizationLabel C).hom.continuous.image_eq_of_connectedComponent_eq _ _
    (connectedComponent_eq (pathComponent_subset_component _ hj))
  have hlabel : component x = component y :=
    (realizationLabel_vertex x).symm.trans (hlabel.trans (realizationLabel_vertex y))
  exact congrArg (nerveComponents C) hlabel

lemma weak_components (F : C ⥤ D) (h : WeakEquivalence (nerveMap F)) :
    Function.Bijective (SSet.mapπ₀ (nerveMap F)) := by
  let eC := Equiv.ofBijective _ ⟨realizationComponentMap_injective_nerve C,
    realizationComponentMap_surjective (nerve C)⟩
  let eD := Equiv.ofBijective _ ⟨realizationComponentMap_injective_nerve D,
    realizationComponentMap_surjective (nerve D)⟩
  have heq : SSet.mapπ₀ (nerveMap F) =
      eD.symm ∘ pathComponentMap (SSet.toTop.map (nerveMap F)) ∘ eC := by
    funext x
    exact (Equiv.eq_symm_apply _).2 (realizationComponentMap_natural (nerveMap F) x)
  rw [heq]
  exact eD.symm.bijective.comp (h.1.comp eC.bijective)

end OMA.P_mo_391026

open OMA.P_mo_391026 in
theorem OMA.solution : type_of% @OMA.S_mo_391026.main := by
  intro C D _ _ F
  refine ⟨?_, ?_, ?_⟩
  · rintro (⟨G, ⟨a⟩⟩ | ⟨G, ⟨a⟩⟩)
    · refine ⟨adjoint_components F G (.inl a.unit) (.inr a.counit), ?_⟩
      intro _ _
      let := a.isLeftAdjoint
      exact Or.inl (initialIsInitial.isInitialObj F).hasInitial
    · refine ⟨adjoint_components F G (.inr a.counit) (.inl a.unit), ?_⟩
      intro _ _
      let := a.isRightAdjoint
      exact Or.inr (terminalIsTerminal.isTerminalObj F).hasTerminal
  · intro h
    exact components_bijective_of_nerve F (homotopy_inverse_components h)
  · intro h
    exact components_bijective_of_nerve F (weak_components F h)
