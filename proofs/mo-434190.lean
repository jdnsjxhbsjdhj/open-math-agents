import OMAStatements.S_mo_434190

open OMA.S_mo_434190
open CategoryTheory CategoryTheory.Limits HomotopicalAlgebra Polynomial

namespace OMA.P_mo_434190

theorem noInitial {R : Type} [CommRing R] {C : Type 1} [Category.{0} C]
    (F : C ⥤ CurvedDGA R) [F.Full] (B : C) (hB : HasCentralFlatElement (F.obj B)) :
    ¬ HasInitial C := by
  intro hI
  letI : HasInitial C := hI
  obtain ⟨b, hb, hb0, hcentral, hflat⟩ := hB
  let shift : (F.obj B).Hom (F.obj B) :=
    { f := AlgHom.id R (F.obj B).A
      map_mem := fun hm => hm
      map_parity := fun _ => rfl
      α := b
      α_mem := hb
      map_d := by
        intro a
        change (F.obj B).d a = (F.obj B).d a + b * a - (F.obj B).parity a * b
        rw [hcentral, add_sub_cancel_right]
      map_h := by
        change (F.obj B).h = (F.obj B).h + (F.obj B).d b + b * b
        rw [add_assoc, hflat, add_zero] }
  let u := initial.to B
  have heq := congrArg (fun f => F.map f) (initial.to_comp (F.preimage shift))
  change F.map (u ≫ F.preimage shift) = F.map u at heq
  rw [F.map_comp, F.map_preimage] at heq
  have ha := congrArg CurvedDGA.Hom.α heq
  change b + (F.map u : (F.obj (⊥_ C)).Hom (F.obj B)).α =
    (F.map u : (F.obj (⊥_ C)).Hom (F.obj B)).α at ha
  exact hb0 (add_right_cancel (ha.trans (zero_add _).symm))

theorem noModel {C : Type 1} [Category.{0} C] (h : ¬ HasInitial C) :
    IsEmpty (ModelCategory C) :=
  ⟨fun m => by
    letI : ModelCategory C := m
    exact h inferInstance⟩

theorem polyCentral (R : Type) [CommRing R] [Nontrivial R] :
    HasCentralFlatElement (polyForms R) := by
  let b : PF R := TrivSqZeroExt.inr (1 : R[X])
  refine ⟨b, ?_, ?_, ?_, ?_⟩
  · change b ∈ pfComp R 1
    simp [pfComp, pf1, b]
  · change b ≠ (0 : PF R)
    intro h
    exact one_ne_zero (congrArg TrivSqZeroExt.snd h : (1 : R[X]) = 0)
  · intro a
    change PF R at a
    change b * a = pfParity R a * b
    apply TrivSqZeroExt.ext
    · simp [b]
    · simp [b, pfParity, op_smul_eq_mul, smul_eq_mul]
  · change (TrivSqZeroExt.inr (Polynomial.derivative b.fst) : PF R) + b * b = 0
    simp [b]

end OMA.P_mo_434190

open OMA.P_mo_434190

theorem OMA.solution : type_of% @OMA.S_mo_434190.main := by
  have subcat (R : Type) [CommRing R] (P : ObjectProperty (CurvedDGA R)) (B : CurvedDGA R)
      (hP : P B) (hB : HasCentralFlatElement B) :
      ¬ HasInitial P.FullSubcategory ∧ IsEmpty (ModelCategory P.FullSubcategory) := by
    have h := noInitial P.ι ⟨B, hP⟩ hB
    exact ⟨h, noModel h⟩
  refine ⟨subcat, ?_, ?_⟩
  · intro R _ _
    have h := noInitial (𝟭 (CurvedDGA R)) (polyForms R) (polyCentral R)
    exact ⟨h, noModel h⟩
  · intro R _ _
    exact ⟨rfl, polyCentral R, fun P hP => subcat R P (polyForms R) hP (polyCentral R)⟩
