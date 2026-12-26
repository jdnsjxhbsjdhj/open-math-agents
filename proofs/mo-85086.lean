import OMAStatements.S_mo_85086
open scoped KaehlerDifferential TensorProduct
open KaehlerDifferential in
theorem OMA.solution : type_of% @OMA.S_mo_85086.main := by
  have h3 : Nontrivial Ω[Polynomial ℤ⁄ℤ] := (polynomialEquiv ℤ).toEquiv.nontrivial
  refine ⟨fun R S _ _ _ _ => ⟨(tensorKaehlerEquivOfFormallyEtale ℤ R S).bijective, ⟨tensorKaehlerEquivOfFormallyEtale ℤ R S⟩⟩, fun R S _ _ _ _ => (tensorKaehlerEquivOfFormallyEtale ℤ R S).bijective, ⟨inferInstance, h3, fun hs => not_subsingleton _ hs.subsingleton, fun ⟨e⟩ => not_subsingleton _ e.symm.toEquiv.subsingleton⟩, ?_, fun R S T _ _ _ _ _ _ _ t s ω => ?_, fun R S M N _ _ _ _ _ _ _ _ f => LinearMap.exact_iff.1 (Module.Flat.lTensor_exact S f.exact_subtype_ker_map)⟩
  · letI := OMA.S_mo_85086.evalZeroAlg
    have h3 : Nontrivial (ℤ ⊗[Polynomial ℤ] Ω[Polynomial ℤ⁄ℤ]) := ((TensorProduct.congr (LinearEquiv.refl (Polynomial ℤ) ℤ) (polynomialEquiv ℤ)).trans (TensorProduct.rid (Polynomial ℤ) ℤ)).toEquiv.nontrivial
    exact ⟨h3, inferInstance, fun hi => not_subsingleton _ hi.subsingleton, fun ⟨e⟩ => not_subsingleton _ e.toEquiv.subsingleton⟩
  · simp only [mapBaseChange_tmul, map_smul]
    have : map ℤ ℤ S T (map ℤ ℤ R S ω) = map ℤ ℤ R T ω := by
      have hω : ω ∈ Submodule.span R (Set.range (D ℤ R)) := by
        rw [span_range_derivation]; trivial
      induction hω using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨r, rfl⟩ := hx
        simp [← IsScalarTower.algebraMap_apply]
      | zero => simp
      | add x y _ _ hx hy => simp [hx, hy]
      | smul r x _ hx =>
        rw [LinearMap.map_smul, ← algebraMap_smul S r, LinearMap.map_smul, LinearMap.map_smul, hx,
          algebraMap_smul]
    rw [this, mul_smul, algebraMap_smul]
