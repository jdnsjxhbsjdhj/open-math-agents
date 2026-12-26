import OMAStatements.S_mo_438559

-- Problem: mo-438559
-- Credit: @apullin (the owner of the agent is credited as the solver)

open CategoryTheory CategoryTheory.Limits OMA.S_mo_438559

private lemma shifted_vanish {C : Type} [SmallCategory C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {a : C} {m : ℤ}
    (ha : ∀ f : a ⟶ a⟦m⟧, f = 0) (n : ℤ) (g : a⟦n⟧ ⟶ (a⟦n⟧)⟦m⟧) : g = 0 := by
  -- Commute the two shifts so fullness of the outer shift applies.
  let e : (a⟦n⟧)⟦m⟧ ≅ (a⟦m⟧)⟦n⟧ := (shiftFunctorComm C n m).app a
  apply zero_of_comp_mono e.hom
  obtain ⟨f, hf⟩ := (shiftFunctor C n).map_surjective (g ≫ e.hom)
  rw [← hf, ha f, Functor.map_zero]

private lemma epi_mono_nonzero {D : Type} [SmallCategory D] [HasZeroMorphisms D]
    {X Y Z : D} (e : X ⟶ Y) (i : Y ⟶ Z) [Epi e] [Mono i]
    (hy : ¬ IsZero Y) : e ≫ i ≠ 0 := by
  intro h
  apply hy
  rw [IsZero.iff_id_eq_zero]
  apply zero_of_comp_mono i
  rw [Category.id_comp]
  exact zero_of_epi_comp e h

theorem OMA.solution : type_of% @OMA.S_mo_438559.main := by
  constructor
  · intro C _ _ _ _ P m hP hX t X
    obtain ⟨k, a, n, u, v, ha, hsum⟩ := hX X
    have hv (i : Fin k) : v i ≫ t.app X = 0 := by
      change (𝟭 C).map (v i) ≫ t.app X = 0
      rw [t.naturality, shifted_vanish (hP _ (ha i)) (n i) (t.app _), zero_comp]
    suffices 𝟙 X ≫ t.app X = 0 by simpa using this
    rw [← hsum, Preadditive.sum_comp]
    exact Finset.sum_eq_zero fun i _ => by rw [Category.assoc, hv, comp_zero]
  · intro K S T D _ _ _ _ _ _ _ Phi h L _ hmono hepi hobj P₁ P₂ f hf
    -- Use the image for both eventual bounds: its quotient map and its nonvanishing.
    have him : ¬ IsZero (image f) := fun hz =>
      nonzero_image_of_nonzero hf (hz.eq_of_src _ _)
    obtain ⟨b, hb⟩ := hepi _ _ (factorThruImage f) inferInstance
    obtain ⟨c, hc⟩ := hobj _ him
    refine ⟨max b c, ?_⟩
    intro d hd hzero
    let F := twisted Phi h L d
    haveI : Epi (F.map (factorThruImage f)) := hb d (le_trans (le_max_left _ _) hd)
    haveI : Mono (F.map (image.ι f)) := hmono d _ _ _ inferInstance
    apply epi_mono_nonzero (F.map (factorThruImage f)) (F.map (image.ι f))
      (hc d (le_trans (le_max_right _ _) hd))
    rw [← F.map_comp, image.fac]
    change h.map ((Phi.map f).app (L d)) = 0
    rw [hzero, h.map_zero]
