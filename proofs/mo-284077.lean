import OMAStatements.S_mo_284077
import Mathlib

open OMA.S_mo_284077

theorem OMA.solution : type_of% @OMA.S_mo_284077.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro V _ χ hrad
    dsimp only
    let R : AddSubgroup V := χ.ker
    let χ1 : (V ⧸ R) →+ (V →+ ℤ) := QuotientAddGroup.lift R χ (fun _ h => h)
    have hkillR : ∀ (x : V ⧸ R) (r : V), r ∈ R → χ1 x r = 0 := by
      intro x r hr
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
      change χ v r = 0
      have hr' : ∀ w : V, χ w r = 0 := (hrad r).mp (by
        intro w; exact congrArg (fun f : V →+ ℤ => f w) hr)
      exact hr' v
    let χn : (V ⧸ R) →+ ((V ⧸ R) →+ ℤ) :=
      { toFun := fun x => QuotientAddGroup.lift R (χ1 x) (fun r hr => hkillR x r hr)
        map_zero' := by
          apply AddMonoidHom.ext; intro y
          obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
          change χ1 0 w = 0
          rw [map_zero]; rfl
        map_add' := fun x1 x2 => by
          apply AddMonoidHom.ext; intro y
          obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
          change χ1 (x1 + x2) w = χ1 x1 w + χ1 x2 w
          rw [map_add]; rfl }
    refine ⟨χn, fun _ _ => rfl, ?_, ?_⟩
    · intro x hx
      obtain ⟨v, rfl⟩ := QuotientAddGroup.mk_surjective x
      change QuotientAddGroup.mk v = 0
      rw [QuotientAddGroup.eq_zero_iff]
      apply AddMonoidHom.ext; intro w
      exact hx (QuotientAddGroup.mk w)
    · intro y hy
      obtain ⟨w, rfl⟩ := QuotientAddGroup.mk_surjective y
      change QuotientAddGroup.mk w = 0
      rw [QuotientAddGroup.eq_zero_iff]
      have hw : ∀ v : V, χ v w = 0 := fun v => hy (QuotientAddGroup.mk v)
      have hw' : ∀ v : V, χ w v = 0 := (hrad w).mpr hw
      apply AddMonoidHom.ext; intro v
      exact hw' v
  · have hmat : gramP3 = Matrix.of ![![1, 4, 10, 20], ![0, 1, 4, 10], ![0, 0, 1, 4], ![0, 0, 0, 1]] := by
      ext i j
      fin_cases i <;> fin_cases j <;> decide
    refine ⟨hmat, ?_, ?_⟩
    · rw [hmat, Matrix.det_of_upperTriangular]
      · simp [Fin.prod_univ_four]
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp_all
    · rw [hmat]; decide
  · intro i j; unfold hilbP3Num; ring
