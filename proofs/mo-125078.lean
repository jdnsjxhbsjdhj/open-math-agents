import OMAStatements.S_mo_125078
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_125078.main := by
  intro K ι _ _ W _ _ _ F
  classical
  dsimp only
  let Ftot : Module.End K (∀ ν : ι, W ν) :=
    { toFun := fun v ν ↦ F ν (v ν)
      map_add' := fun u v ↦ by funext ν; simp
      map_smul' := fun c v ↦ by funext ν; simp }
  have htr : LinearMap.trace K (∀ ν : ι, W ν) Ftot = ∑ ν : ι, LinearMap.trace K (W ν) (F ν) := by
    let b : ∀ ν : ι, Module.Basis (Fin (Module.finrank K (W ν))) K (W ν) :=
      fun ν ↦ Module.finBasis K (W ν)
    let σ := Σ ν : ι, Fin (Module.finrank K (W ν))
    let B : Module.Basis σ K (∀ ν : ι, W ν) :=
      Module.Basis.ofEquivFun
        { toFun := fun v p ↦ (b p.1).repr (v p.1) p.2
          invFun := fun f ν ↦ (b ν).repr.symm (Finsupp.equivFunOnFinite.symm fun j ↦ f ⟨ν, j⟩)
          left_inv := fun v ↦ by
            funext ν
            dsimp only
            have hf : (Finsupp.equivFunOnFinite.symm fun j ↦ (b ν).repr (v ν) j) = (b ν).repr (v ν) := by
              ext j; rfl
            rw [hf, LinearEquiv.symm_apply_apply]
          right_inv := fun f ↦ by
            funext ⟨ν, j⟩
            dsimp only
            rw [LinearEquiv.apply_symm_apply]
            rfl
          map_add' := fun u v ↦ by funext ⟨ν, j⟩; simp
          map_smul' := fun c v ↦ by funext ⟨ν, j⟩; simp }
    have hB_apply : ∀ (p : σ), B p = Pi.single p.1 (b p.1 p.2) := by
      intro ⟨ν, j⟩
      funext ν'
      apply (b ν').repr.injective
      ext j'
      have hrepr : (B.repr (B ⟨ν, j⟩)) ⟨ν', j'⟩ = if (⟨ν', j'⟩ : σ) = ⟨ν, j⟩ then 1 else 0 := by
        rw [B.repr_self, Finsupp.single_apply]
        by_cases h : (⟨ν, j⟩ : σ) = ⟨ν', j'⟩
        · simp [h]
        · simp [h, Ne.symm h]
      have hrepr' : B.repr (B ⟨ν, j⟩) ⟨ν', j'⟩ = (b ν').repr (B ⟨ν, j⟩ ν') j' := rfl
      rw [← hrepr', hrepr]
      by_cases hν : ν' = ν
      · subst hν
        simp only [Pi.single_eq_same, (b ν').repr_self, Finsupp.single_apply, Sigma.mk.injEq,
          heq_eq_eq, true_and]
        by_cases hj : j' = j <;> simp [hj, eq_comm]
      · have hne : (⟨ν', j'⟩ : σ) ≠ ⟨ν, j⟩ := fun h ↦ hν (congrArg Sigma.fst h)
        rw [if_neg hne, Pi.single_eq_of_ne hν]
        simp
    rw [LinearMap.trace_eq_matrix_trace K B Ftot, Matrix.trace, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun ν _ ↦ ?_
    rw [LinearMap.trace_eq_matrix_trace K (b ν) (F ν), Matrix.trace]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [Matrix.diag_apply, LinearMap.toMatrix_apply]
    change B.repr (Ftot (B ⟨ν, j⟩)) ⟨ν, j⟩ = (b ν).repr (F ν (b ν j)) j
    rw [hB_apply ⟨ν, j⟩]
    change (b ν).repr (F ν (Pi.single ν (b ν j) ν)) j = (b ν).repr (F ν (b ν j)) j
    rw [Pi.single_eq_same]
  refine ⟨Module.finrank_pi_fintype K, htr, fun q h hF ↦ ?_, fun k ↦ by
    rw [zpow_mul]; norm_num⟩
  rw [htr]
  refine Finset.sum_congr rfl fun ν _ ↦ ?_
  rw [hF ν, map_smul, LinearMap.trace_id, smul_eq_mul, mul_comm]
