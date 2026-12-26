import OMAStatements.S_mo_361175

open OMA.S_mo_361175 TensorProduct

-- The contraction is built from Mathlib combinators: reassociate twice, apply lift of D.flip, then lift of LinearMap.smulRightₗ; the defining equation holds by rfl.
theorem OMA.solution : type_of% @OMA.S_mo_361175.main := fun A t => by
  induction t generalizing A with
  | nil => exact ⟨.id, fun _ _ => rfl⟩
  | cons s t ih =>
    obtain ⟨D, hD⟩ := ih s.2
    exact ⟨lift (LinearMap.smulRightₗ) ∘ₗ map .id (map .id (lift D.flip) ∘ₗ (TensorProduct.assoc ℝ _ _ _).toLinearMap) ∘ₗ (TensorProduct.assoc ℝ _ _ _).toLinearMap, D, hD, fun _ _ _ _ _ => rfl⟩
