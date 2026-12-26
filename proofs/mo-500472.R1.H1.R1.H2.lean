import OMAReductions.R_mo_500472_R1_H1_R1

-- Credit: @bigdegenenergy

open IntermediateField IsScalarTower
open scoped commutatorElement

namespace OMA.P_mo_500472_R1_H1_R1_H2

private theorem solvableOfNormalClosure
    (K F E M : Type) [Field K] [Field F] [Field E] [Field M]
    [Algebra K F] [Algebra K E] [Algebra K M] [Algebra F E] [Algebra F M] [Algebra E M]
    [IsScalarTower K F E] [IsScalarTower K F M] [IsScalarTower K E M] [IsScalarTower F E M]
    [Normal K F] [Normal F E] [Normal K M]
    [Group.IsSolvable (F ≃ₐ[K] F)] [Group.IsSolvable (E ≃ₐ[F] E)]
    (hTop : normalClosure K E M = ⊤) : Group.IsSolvable (M ≃ₐ[K] M) := by
  let forgetF : (M ≃ₐ[F] M) →* (M ≃ₐ[K] M) :=
    { toFun := fun σ =>
        AlgEquiv.ofAlgHom (σ.toAlgHom.restrictScalars K) (σ.symm.toAlgHom.restrictScalars K)
          (AlgHom.ext fun x ↦ σ.apply_symm_apply x)
          (AlgHom.ext fun x ↦ σ.symm_apply_apply x)
      map_one' := AlgEquiv.ext fun _ ↦ rfl
      map_mul' := fun _ _ ↦ AlgEquiv.ext fun _ ↦ rfl }
  let restrictF : (M ≃ₐ[K] M) →* (F ≃ₐ[K] F) := AlgEquiv.restrictNormalHom F
  let restrictE : (M ≃ₐ[F] M) →* (E ≃ₐ[F] E) := AlgEquiv.restrictNormalHom E
  have hKer : restrictF.ker ≤ forgetF.range := by
    intro σ hσ
    change restrictF σ = 1 at hσ
    refine ⟨{ σ with commutes' := fun x ↦ ?_ }, AlgEquiv.ext fun _ ↦ rfl⟩
    exact (σ.restrictNormal_commutes F x).symm.trans
      (congrArg (fun e : F ≃ₐ[K] F ↦ algebraMap F M (e x)) hσ)
  obtain ⟨n, hn⟩ := (inferInstance : Group.IsSolvable (F ≃ₐ[K] F)).solvable
  obtain ⟨m, hm⟩ := (inferInstance : Group.IsSolvable (E ≃ₐ[F] E)).solvable
  -- The first n steps put the series in the subgroup fixing F.
  have hLift (j : ℕ) : derivedSeries (M ≃ₐ[K] M) (n + j) ≤
      (derivedSeries (M ≃ₐ[F] M) j).map forgetF := by
    induction j with
    | zero =>
      rw [Nat.add_zero, derivedSeries_zero, ← MonoidHom.range_eq_map]
      apply le_trans _ hKer
      apply (Subgroup.map_eq_bot_iff _).mp
      exact le_bot_iff.mp ((map_derivedSeries_le_derivedSeries restrictF n).trans hn.le)
    | succ j ih =>
      exact Subgroup.commutator_le_map_commutator ih ih
  have hFix : ∀ σ ∈ derivedSeries (M ≃ₐ[K] M) (n + m), ∀ x : E,
      σ (algebraMap E M x) = algebraMap E M x := by
    intro σ hσ x
    obtain ⟨η, hη, rfl⟩ := hLift m hσ
    have hη' : restrictE η = 1 :=
      ((Subgroup.map_eq_bot_iff _).mp
        (le_bot_iff.mp ((map_derivedSeries_le_derivedSeries restrictE m).trans hm.le))) hη
    exact (η.restrictNormal_commutes E x).symm.trans
      (congrArg (fun e : E ≃ₐ[F] E ↦ algebraMap E M (e x)) hη')
  -- A normal subgroup fixing E fixes every image of E in M.
  refine ⟨⟨n + m, le_bot_iff.mp ?_⟩⟩
  rw [← fixingSubgroup_top, ← hTop]
  apply (le_iff_le _ _).mp
  apply normalClosure_le_iff.mpr
  intro ι z hz
  obtain ⟨x, rfl⟩ := hz
  rw [mem_fixedField_iff]
  intro σ hσ
  let τ : M ≃ₐ[K] M :=
    AlgEquiv.ofBijective (ι.liftNormal M) (AlgHom.normal_bijective K M M _)
  have hτ (y : E) : τ (algebraMap E M y) = ι y := by
    simpa only [τ, AlgEquiv.ofBijective_apply, Algebra.algebraMap_self, RingHom.id_apply]
      using ι.liftNormal_commutes M y
  change σ (ι x) = ι x
  have hConj := hFix (τ⁻¹ * σ * τ) ((derivedSeries_normal _ _).conj_mem' σ hσ τ) x
  have hEq := congrArg (fun z : M ↦ τ z) hConj
  simpa only [AlgEquiv.mul_apply, AlgEquiv.coe_inv, AlgEquiv.apply_symm_apply, hτ] using hEq

end OMA.P_mo_500472_R1_H1_R1_H2

open OMA.P_mo_500472_R1_H1_R1_H2 in
theorem OMA.solution : OMA.R_mo_500472_R1_H1_R1.H2 := by
  intro K F E _ _ _ _ _ _ _ _ _ _ _
  let : Algebra K E := ((algebraMap F E).comp (algebraMap K F)).toAlgebra
  let : IsScalarTower K F E := IsScalarTower.of_algebraMap_eq' rfl
  let : FiniteDimensional K E := FiniteDimensional.trans K F E
  have : Algebra.IsSeparable K E := Algebra.IsSeparable.trans K F E
  let L := SeparableClosure E
  let : Algebra K L := ((algebraMap E L).comp (algebraMap K E)).toAlgebra
  let : IsScalarTower K E L := IsScalarTower.of_algebraMap_eq' rfl
  let : IsSepClosure K L := ⟨inferInstance, Algebra.IsSeparable.trans K E L⟩
  have : Nonempty (E →ₐ[K] L) := ⟨IsScalarTower.toAlgHom K E L⟩
  let M := normalClosure K E L
  let : Algebra F M := ((algebraMap E M).comp (algebraMap F E)).toAlgebra
  let : IsScalarTower F E M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower K F M := IsScalarTower.of_algebraMap_eq fun x ↦ by
    rw [IsScalarTower.algebraMap_apply K E M, IsScalarTower.algebraMap_apply K F E,
      IsScalarTower.algebraMap_apply F E M]
  have hTop : normalClosure K E M = ⊤ :=
    ((Algebra.IsAlgebraic.isNormalClosure_iff (F := K) (K := E) (L := M)).mp
      (inferInstance : IsNormalClosure K E M)).2
  exact ⟨M, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, solvableOfNormalClosure K F E M hTop,
    ⟨IsScalarTower.toAlgHom F E M⟩⟩
