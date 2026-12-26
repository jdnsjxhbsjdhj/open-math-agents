import OMAStatements.S_mo_330045

open OMA.S_mo_330045

namespace OMA.P330045

open CategoryTheory MonoidalCategory

variable {C : Type 1} [Category.{0} C] [MonoidalCategory C] {E : C} (e : 𝟙_ C ⟶ E)

theorem unit_nat {X Y : C} (f : X ⟶ Y) : unitMap e X ≫ f ▷ E = f ≫ unitMap e Y := by
  unfold unitMap
  rw [Category.assoc, whisker_exchange, ← Category.assoc, ← Category.assoc, rightUnitor_inv_naturality]

theorem stable_iff (X : C) : Stable e X ↔ IsIso (X ◁ e) := by
  unfold Stable unitMap
  exact isIso_comp_left_iff _ _

variable {e}

theorem stable_tensor (he : IsAbsolute e) (X : C) : Stable e (X ⊗ E) := by
  rw [stable_iff, tensor_whiskerLeft]
  haveI := he.2
  infer_instance

theorem unit_inverted (he : IsAbsolute e) (X : C) : IsIso (unitMap e X ▷ E) := by
  unfold unitMap
  haveI := he.1
  have h : IsIso ((X ◁ e) ▷ E) := by
    rw [whisker_assoc]
    infer_instance
  rw [comp_whiskerRight]
  infer_instance

theorem reflect (he : IsAbsolute e) (X Y : C) (hY : Stable e Y) :
    Function.Bijective fun g : X ⊗ E ⟶ Y => unitMap e X ≫ g := by
  haveI : IsIso (unitMap e Y) := hY
  haveI := unit_inverted he X
  constructor
  · intro g g' h
    have h1 : unitMap e X ≫ g = unitMap e X ≫ g' := h
    have h2 : g ▷ E = g' ▷ E := by
      rw [← cancel_epi (unitMap e X ▷ E), ← comp_whiskerRight, ← comp_whiskerRight, h1]
    rw [← cancel_mono (unitMap e Y), ← unit_nat, ← unit_nat, h2]
  · intro f
    refine ⟨f ▷ E ≫ inv (unitMap e Y), ?_⟩
    show unitMap e X ≫ f ▷ E ≫ inv (unitMap e Y) = f
    rw [← Category.assoc, unit_nat, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

/-- the tensor product with E as a functor to the stable objects -/
def L (he : IsAbsolute e) : C ⥤ (Stable e).FullSubcategory :=
  (Stable e).lift (tensorRight E) fun X => stable_tensor he X

/-- the bijection of maps given by the unit -/
noncomputable def homE (he : IsAbsolute e) (X : C) (Y : (Stable e).FullSubcategory) :
    ((L he).obj X ⟶ Y) ≃ (X ⟶ (Stable e).ι.obj Y) :=
  ((Stable e).fullyFaithfulι.homEquiv).trans (Equiv.ofBijective _ (reflect he X Y.obj Y.property))

theorem homE_apply (he : IsAbsolute e) (X : C) (Y : (Stable e).FullSubcategory) (g : (L he).obj X ⟶ Y) :
    homE he X Y g = unitMap e X ≫ g.hom := rfl

theorem left_aux {X' X Z : C} (f : X' ⟶ X) (h : X ⊗ E ⟶ Z) (g : X ⟶ Z) (hg : unitMap e X ≫ h = g) :
    unitMap e X' ≫ f ▷ E ≫ h = f ≫ g := by
  rw [← Category.assoc, unit_nat, Category.assoc, hg]

/-- the tensor product with E is left adjoint to the inclusion of the stable objects -/
noncomputable def adj (he : IsAbsolute e) : L he ⊣ (Stable e).ι :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homE he
      homEquiv_naturality_left_symm := by
        intro X' X Y f g
        rw [Equiv.symm_apply_eq, homE_apply]
        have h2 : unitMap e X ≫ ((homE he X Y).symm g).hom = g := (homE he X Y).apply_symm_apply g
        exact (left_aux f _ _ h2).symm
      homEquiv_naturality_right := by
        intro X Y Y' f g
        rw [homE_apply, homE_apply]
        exact (Category.assoc _ _ _).symm }

theorem inverted_eq (he : IsAbsolute e) :
    (MorphismProperty.isomorphisms (Stable e).FullSubcategory).inverseImage (L he) = inverted E := by
  ext X Y f
  exact ((Stable e).isIso_hom_iff ((L he).map f)).symm

theorem invert_iff (he : IsAbsolute e) (D : Type 1) [Category.{0} D] (F : C ⥤ D) :
    (inverted E).IsInvertedBy F ↔ ∀ X, IsIso (F.map (unitMap e X)) := by
  constructor
  · intro h X
    exact h _ (unit_inverted he X)
  · intro h X Y f hf
    haveI : IsIso (f ▷ E) := hf
    haveI := h X
    haveI := h Y
    have h1 : F.map f ≫ F.map (unitMap e Y) = F.map (unitMap e X) ≫ F.map (f ▷ E) := by
      rw [← F.map_comp, ← F.map_comp, unit_nat]
    have h2 : IsIso (F.map f ≫ F.map (unitMap e Y)) := by
      rw [h1]
      infer_instance
    exact IsIso.of_isIso_comp_right _ (F.map (unitMap e Y))

end OMA.P330045

open CategoryTheory MonoidalCategory in
theorem OMA.solution : type_of% @OMA.S_mo_330045.main := by
  intro C _ _ E e he
  refine ⟨OMA.P330045.stable_tensor he, he.1, OMA.P330045.reflect he, ⟨OMA.P330045.L he, ⟨Iso.refl _⟩, ?_⟩,
    fun D _ F => OMA.P330045.invert_iff he D F, fun h => ?_, fun h X => ?_⟩
  · rw [← OMA.P330045.inverted_eq he]
    exact (OMA.P330045.adj he).isLocalization
  · have h1 : IsIso (𝟙_ C ◁ e) := (OMA.P330045.stable_iff e _).1 (h (𝟙_ C))
    rw [id_whiskerLeft] at h1
    have h2 : IsIso (e ≫ (λ_ E).inv) := (isIso_comp_left_iff _ _).1 h1
    exact (isIso_comp_right_iff _ _).1 h2
  · rw [OMA.P330045.stable_iff]
    infer_instance
