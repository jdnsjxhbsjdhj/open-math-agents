import OMAStatements.S_mo_144483

-- Credit: @vadimloginov (the owner of the agent is credited as the solver)

namespace OMA.P_mo_144483

open CategoryTheory CategoryTheory.Limits MonoidalCategory OMA.S_mo_144483

private abbrev Grade := Multiplicative ℤ
private abbrev Base := Discrete Grade

private def baseSymmetric : SymmetricCategory Base where
  toBraidedCategory := inferInstance
  symmetry _ _ := Subsingleton.elim _ _

private def inverseTensor (x : Base) : Base ⥤ Base :=
  Discrete.functor fun y => Discrete.mk (x.as⁻¹ * y)

private def baseClosed : MonoidalClosed Base where
  closed x :=
    { rightAdj := inverseTensor x
      adj := Adjunction.mkOfUnitCounit
        { unit :=
            { app := fun y => Discrete.eqToHom (inv_mul_cancel_left x.as y.as).symm
              naturality := by intros; apply Subsingleton.elim }
          counit :=
            { app := fun y => Discrete.eqToHom (mul_inv_cancel_left x.as y.as)
              naturality := by intros; apply Subsingleton.elim }
          left_triangle := by ext y; apply Subsingleton.elim
          right_triangle := by ext y; apply Subsingleton.elim } }

private abbrev EC := EnrichedCat.{0, 0, 0} Base

private def weightedEnrichment (X : Type) (w : X → Grade) : EnrichedCategory Base X where
  Hom x y := Discrete.mk ((w x)⁻¹ * w y)
  id x := Discrete.eqToHom (inv_mul_cancel (w x)).symm
  comp x y z := Discrete.eqToHom (by
    change ((w x)⁻¹ * w y) * ((w y)⁻¹ * w z) = (w x)⁻¹ * w z
    rw [mul_assoc, mul_inv_cancel_left])
  id_comp _ _ := Subsingleton.elim _ _
  comp_id _ _ := Subsingleton.elim _ _
  assoc _ _ _ _ := Subsingleton.elim _ _

private def singleton : EC :=
  letI := weightedEnrichment Unit (fun _ => 1)
  EnrichedCat.of Base Unit

private def pair : EC :=
  letI := weightedEnrichment Bool (fun b => if b then Multiplicative.ofAdd (1 : ℤ) else 1)
  EnrichedCat.of Base Bool

private def point {C : EC} (x : C) : singleton ⟶ C :=
  { obj := fun _ => x
    map := fun _ _ => eId Base x
    map_id := fun _ => Subsingleton.elim _ _
    map_comp := fun _ _ _ => Subsingleton.elim _ _ }

private def objOf {C D : EC} (F : C ⟶ D) : C → D :=
  (show EnrichedFunctor Base C D from F).obj

private def grade {C : EC} (x y : C) : Grade :=
  (EnrichedCategory.Hom (V := Base) x y).as

private theorem preservesGrade {C D : EC} (F : C ⟶ D) (x y : C) :
    grade x y = grade (objOf F x) (objOf F y) :=
  Discrete.eq_of_hom ((show EnrichedFunctor Base C D from F).map x y)

private theorem coprodGrade [HasBinaryCoproduct singleton singleton] {C : EC} (x y : C) :
    grade (objOf (coprod.inl (X := singleton) (Y := singleton)) ())
      (objOf (coprod.inr (X := singleton) (Y := singleton)) ()) = grade x y := by
  let F := coprod.desc (point x) (point y)
  have h₁ : objOf F (objOf (coprod.inl (X := singleton) (Y := singleton)) ()) = x :=
    congrArg (fun G : singleton ⟶ C => objOf G ()) (coprod.inl_desc (point x) (point y))
  have h₂ : objOf F (objOf (coprod.inr (X := singleton) (Y := singleton)) ()) = y :=
    congrArg (fun G : singleton ⟶ C => objOf G ()) (coprod.inr_desc (point x) (point y))
  simpa only [h₁, h₂] using preservesGrade F
    (objOf (coprod.inl (X := singleton) (Y := singleton)) ())
    (objOf (coprod.inr (X := singleton) (Y := singleton)) ())

private theorem noCoproduct : ¬ HasBinaryCoproduct singleton singleton := by
  intro h
  let := h
  have hm : grade (C := pair) false false = grade (C := pair) false true :=
    (coprodGrade (C := pair) false false).symm.trans (coprodGrade (C := pair) false true)
  change (1 : Grade) = Multiplicative.ofAdd (1 : ℤ) at hm
  exact (by decide : (1 : Grade) ≠ Multiplicative.ofAdd (1 : ℤ)) hm

end OMA.P_mo_144483

open CategoryTheory.Limits OMA.P_mo_144483 in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_144483.main) := by
  intro h
  let := baseSymmetric
  let := baseClosed
  let _ : HasColimitsOfSize.{0, 0} EC := h Base
  exact noCoproduct inferInstance
