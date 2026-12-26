import OMAStatements.S_mo_284023
import Mathlib

namespace OMA_Helpers
open CategoryTheory OMA.S_mo_284023

section serre
variable {k : Type*} [Field k] {C : Type*} [Category C] [Preadditive C] [Linear k C]

/-- trace -/
noncomputable def tr (s : Serre k C) (X : C) (h : X ⟶ s.S.obj X) : k := s.dual X X (𝟙 X) h

lemma dual_eq (s : Serre k C) {X Y : C} (g : X ⟶ Y) (h : Y ⟶ s.S.obj X) :
    s.dual X Y g h = tr s X (g ≫ h) := by
  have := s.right (𝟙 X) g h
  rwa [Category.id_comp] at this

lemma tr_comm (s : Serre k C) {X Y : C} (f : X ⟶ Y) (g : Y ⟶ s.S.obj X) :
    tr s X (f ≫ g) = tr s Y (g ≫ s.S.map f) := by
  have := s.left f (𝟙 Y) g
  rw [Category.comp_id, dual_eq, dual_eq, Category.id_comp] at this
  exact this

lemma tr_ext (s : Serre k C) {X Y : C} {h h' : Y ⟶ s.S.obj X}
    (H : ∀ g : X ⟶ Y, tr s X (g ≫ h) = tr s X (g ≫ h')) : h = h' := by
  haveI := s.finite Y (s.S.obj X)
  apply (Module.evalEquiv k (Y ⟶ s.S.obj X)).injective
  ext l
  obtain ⟨g, rfl⟩ := (s.dual X Y).surjective l
  simpa [dual_eq] using H g

lemma tr_surj (s : Serre k C) {X Y : C} (l : (X ⟶ Y) →ₗ[k] k) :
    ∃ h : Y ⟶ s.S.obj X, ∀ g, tr s X (g ≫ h) = l g := by
  haveI := s.finite Y (s.S.obj X)
  obtain ⟨h, hh⟩ := (Module.evalEquiv k (Y ⟶ s.S.obj X)).surjective
    (l ∘ₗ (s.dual X Y).symm.toLinearMap)
  refine ⟨h, fun g => ?_⟩
  have := LinearMap.congr_fun hh (s.dual X Y g)
  simpa [dual_eq] using this

variable {D : Type*} [Category D] [Preadditive D] [Linear k D]

lemma theta_exists (s : Serre k C) (t : Serre k D) (F : C ⥤ D) [F.IsEquivalence] [F.Additive]
    [F.Linear k] (X : C) : ∃ θ : F.obj (s.S.obj X) ⟶ t.S.obj (F.obj X),
      ∀ g : X ⟶ s.S.obj X, tr t (F.obj X) (F.map g ≫ θ) = tr s X g := by
  let e : (X ⟶ s.S.obj X) ≃ₗ[k] (F.obj X ⟶ F.obj (s.S.obj X)) :=
    LinearEquiv.ofBijective (F.mapLinearMap k) ⟨F.map_injective, F.map_surjective⟩
  obtain ⟨θ, h⟩ := tr_surj t ((s.dual X X (𝟙 X)) ∘ₗ e.symm.toLinearMap)
  refine ⟨θ, fun g => (h _).trans ?_⟩
  have : e.symm (F.map g) = g := e.symm_apply_apply g
  simp [this, tr]

lemma serre_iso (s : Serre k C) (t : Serre k D) (F : C ⥤ D) [F.IsEquivalence] [F.Additive]
    [F.Linear k] : Nonempty (s.S ⋙ F ≅ F ⋙ t.S) := by
  choose θ hθ using theta_exists s t F
  have inj : ∀ (X Y : C) (u v : F.obj Y ⟶ F.obj (s.S.obj X)), u ≫ θ X = v ≫ θ X → u = v := by
    intro X Y u v h
    obtain ⟨u, rfl⟩ := F.map_surjective u
    obtain ⟨v, rfl⟩ := F.map_surjective v
    congr 1
    apply tr_ext s
    intro g
    rw [← hθ, ← hθ, F.map_comp, F.map_comp, Category.assoc, Category.assoc, h]
  have iso : ∀ X, IsIso (θ X) := by
    intro X
    let Y := F.objPreimage (t.S.obj (F.obj X))
    let e : F.obj Y ≅ t.S.obj (F.obj X) := F.objObjPreimageIso _
    obtain ⟨h, hh⟩ := tr_surj s
      ((LinearMap.applyₗ e.hom ∘ₗ (t.dual (F.obj X) (F.obj Y)).toLinearMap) ∘ₗ F.mapLinearMap k)
    have h1 : F.map h ≫ θ X = e.hom := by
      apply tr_ext t
      intro g
      obtain ⟨g, rfl⟩ := F.map_surjective g
      rw [← Category.assoc, ← F.map_comp, hθ, hh]
      exact dual_eq t (F.map g) e.hom
    refine ⟨e.inv ≫ F.map h, ?_, ?_⟩
    · apply inj
      simp [h1]
    · simp [h1]
  refine ⟨NatIso.ofComponents (fun X => @asIso _ _ _ _ (θ X) (iso X)) ?_⟩
  intro X Y f
  apply tr_ext t
  intro g
  obtain ⟨g, rfl⟩ := F.map_surjective g
  change tr t _ (F.map g ≫ F.map (s.S.map f) ≫ θ Y) =
    tr t _ (F.map g ≫ θ X ≫ t.S.map (F.map f))
  rw [← Category.assoc, ← F.map_comp, hθ, ← Category.assoc, ← tr_comm t, ← Category.assoc,
    ← F.map_comp, hθ, tr_comm s f g]

end serre

section powers
variable {C D : Type*} [Category C] [Category D] {T : C ⥤ C} {T' : D ⥤ D} {F : C ⥤ D}

/-- comparison -/
def cmp (α : T ⋙ F ≅ F ⋙ T') (X : C) : ∀ m, F.obj ((pow T m).obj X) ≅ (pow T' m).obj (F.obj X)
  | 0 => Iso.refl _
  | m + 1 => α.app ((pow T m).obj X) ≪≫ T'.mapIso (cmp α X m)

lemma cmp_nat (α : T ⋙ F ≅ F ⋙ T') {X Y : C} (f : X ⟶ Y) (m : ℕ) :
    F.map ((pow T m).map f) ≫ (cmp α Y m).hom = (cmp α X m).hom ≫ (pow T' m).map (F.map f) := by
  induction m with
  | zero => exact (Category.comp_id _).trans (Category.id_comp _).symm
  | succ m ih =>
    change F.map (T.map ((pow T m).map f)) ≫ α.hom.app _ ≫ T'.map (cmp α Y m).hom =
      (α.hom.app _ ≫ T'.map (cmp α X m).hom) ≫ T'.map ((pow T' m).map (F.map f))
    have := α.hom.naturality ((pow T m).map f)
    dsimp at this
    rw [reassoc_of% this, ← T'.map_comp, ih, T'.map_comp, Category.assoc]

lemma cmp_add (α : T ⋙ F ≅ F ⋙ T') (X : C) (b a : ℕ) :
    (cmp α X (b + a)).hom ≫ (powAdd T' b (F.obj X) a).hom =
      F.map (powAdd T b X a).hom ≫ (cmp α ((pow T b).obj X) a).hom ≫
        (pow T' a).map (cmp α X b).hom := by
  induction a with
  | zero =>
    change (cmp α X b).hom ≫ 𝟙 _ = F.map (𝟙 _) ≫ 𝟙 _ ≫ (cmp α X b).hom
    rw [F.map_id, Category.comp_id, Category.id_comp]
    exact (Category.id_comp _).symm
  | succ a ih =>
    change (α.hom.app _ ≫ T'.map (cmp α X (b + a)).hom) ≫ T'.map (powAdd T' b (F.obj X) a).hom =
      F.map (T.map (powAdd T b X a).hom) ≫ (α.hom.app _ ≫ T'.map (cmp α _ a).hom) ≫
        T'.map ((pow T' a).map (cmp α X b).hom)
    have := α.hom.naturality (powAdd T b X a).hom
    dsimp at this
    rw [Category.assoc, Category.assoc, reassoc_of% this, ← T'.map_comp, ih, T'.map_comp,
      T'.map_comp]

variable {k : Type*} [Field k] [Preadditive C] [Preadditive D] [Linear k C] [Linear k D]

/-- comparison on maps -/
noncomputable def homEq (k : Type*) [Field k] [Linear k C] [Linear k D] (F : C ⥤ D)
    [F.IsEquivalence] [F.Additive] [F.Linear k]
    {X Y : C} {X' Y' : D} (i : F.obj X ≅ X') (j : F.obj Y ≅ Y') : (X ⟶ Y) ≃ₗ[k] (X' ⟶ Y') :=
  LinearEquiv.ofBijective
    { toFun := fun x => i.inv ≫ F.map x ≫ j.hom
      map_add' := by intro x y; simp
      map_smul' := by intro c x; simp [F.map_smul] }
    ⟨fun x y h => F.map_injective (by simpa using h),
     fun y => ⟨F.preimage (i.hom ≫ y ≫ j.inv), by simp⟩⟩

lemma homEq_apply (F : C ⥤ D) [F.IsEquivalence] [F.Additive] [F.Linear k]
    {X Y : C} {X' Y' : D} (i : F.obj X ≅ X') (j : F.obj Y ≅ Y') (x : X ⟶ Y) :
    homEq k F i j x = i.inv ≫ F.map x ≫ j.hom := rfl

lemma rings (α : T ⋙ F ≅ F ⋙ T') [F.IsEquivalence] [F.Additive] [F.Linear k] (L : C) :
    (∃ φ : ∀ m, ((pow T m).obj L ⟶ L) ≃ₗ[k] ((pow T' m).obj (F.obj L) ⟶ F.obj L),
      φ 0 (𝟙 L) = 𝟙 (F.obj L) ∧
      ∀ a b x y, φ (b + a) (antiMul T x y) = antiMul T' (φ a x) (φ b y)) ∧
    (∃ φ : ∀ m, (L ⟶ (pow T m).obj L) ≃ₗ[k] (F.obj L ⟶ (pow T' m).obj (F.obj L)),
      φ 0 (𝟙 L) = 𝟙 (F.obj L) ∧
      ∀ a b x y, φ (b + a) (canMul T x y) = canMul T' (φ a x) (φ b y)) := by
  refine ⟨⟨fun m => homEq k F (cmp α L m) (Iso.refl _), ?_, ?_⟩,
    ⟨fun m => homEq k F (Iso.refl _) (cmp α L m), ?_, ?_⟩⟩
  · change 𝟙 (F.obj L) ≫ F.map (𝟙 L) ≫ 𝟙 (F.obj L) = _
    simp
  · intro a b x y
    simp only [homEq_apply, antiMul, Iso.refl_hom, Category.comp_id, F.map_comp, Category.assoc]
    rw [Iso.inv_comp_eq, reassoc_of% (cmp_add α L b a), (pow T' a).map_comp, Category.assoc,
      Iso.map_hom_inv_id_assoc, ← reassoc_of% (cmp_nat α y a), Iso.hom_inv_id_assoc]
  · change 𝟙 (F.obj L) ≫ F.map (𝟙 L) ≫ 𝟙 (F.obj L) = _
    simp
  · intro a b x y
    have h : F.map (powAdd T b L a).inv ≫ (cmp α L (b + a)).hom =
        (cmp α ((pow T b).obj L) a).hom ≫ (pow T' a).map (cmp α L b).hom ≫
          (powAdd T' b (F.obj L) a).inv := by
      rw [← Category.assoc, Iso.eq_comp_inv, Category.assoc, cmp_add, ← F.map_comp_assoc]
      simp
    simp only [homEq_apply, canMul, Iso.refl_inv, Category.id_comp, F.map_comp, Category.assoc]
    rw [h, reassoc_of% (cmp_nat α y a), (pow T' a).map_comp, Category.assoc]

end powers
end OMA_Helpers

open CategoryTheory in
theorem OMA.solution : type_of% @OMA.S_mo_284023.main := by
  intro k _ C D _ _ _ _ _ _ _ _ s t F _ _ _ _
  obtain ⟨β⟩ := OMA_Helpers.serre_iso s t F
  refine ⟨⟨β⟩, fun n L => ?_⟩
  have α : s.twist n ⋙ F ≅ F ⋙ t.twist n :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft s.S (F.commShiftIso (-n)) ≪≫
      (Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight β (shiftFunctor D (-n)) ≪≫
      Functor.associator _ _ _
  exact OMA_Helpers.rings α L
