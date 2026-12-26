import OMAStatements.S_mo_363566

-- The dual of B equals the dual of its closure (closure lies in the bidual); then bidual theorems for proper cones.
open OMA.S_mo_363566 ProperCone

theorem OMA.solution : type_of% @OMA.S_mo_363566.main := by
  intro E _ _ _ A B
  rw [A.convex.convexHull_eq, B.convex.convexHull_eq, show dual (innerₗ E).flip (B : Set E) = dual (innerₗ E).flip (⟨B.closure, isClosed_closure⟩ : ProperCone ℝ E) from
    le_antisymm (fun y hy x hx => closure_minimal subset_dual_dual (ProperCone.isClosed _) hx hy) (dual_le_dual subset_closure)]
  refine ⟨fun hA => ⟨hA ▸ ProperCone.isClosed _, by rw [hA, dual_dual_flip]; rfl⟩, fun ⟨hA, hB⟩ => ?_⟩
  rw [show (⟨B.closure, isClosed_closure⟩ : ProperCone ℝ E) = dual (innerₗ E) (A : Set E) from SetLike.coe_injective hB]
  exact (congrArg (SetLike.coe : ProperCone ℝ E → _) (dual_flip_dual (innerₗ E) ⟨A, hA⟩)).symm
