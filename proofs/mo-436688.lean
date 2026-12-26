import OMAStatements.S_mo_436688

open OMA.S_mo_436688

theorem OMA.solution : type_of% @OMA.S_mo_436688.main := by
  intro R M N _ _ _ _ _ d1 d2 e1 e2 f hcomm _ _
  have hc : ∀ x, d1 (d2 x) = d2 (d1 x) := fun x => by
    simpa [LinearMap.comp_apply] using congrFun (congrArg DFunLike.coe hcomm) x
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · ext x
    simp [dr1, dr0, hc x]
  · ext x
    simp [sp1, sp0, hc x]
  · ext x <;> simp [phi1, psi1]
  · ext x <;> simp [phi1, psi1]
  · ext x <;> simp [phi1, dr0, sp0]
  · ext x <;> simp [sp1, phi1, dr1] <;> abel
  · ext x <;> simp [phi1, LinearMap.prodMap_apply]
