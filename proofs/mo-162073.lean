import OMAStatements.S_mo_162073
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_162073.main := by
  intro R V _ _ _ Q
  dsimp only
  let Q' : QuadraticForm R (V × R) := QuadraticMap.prod Q (QuadraticMap.sq (R := R) (A := R))
  let incl : Q →qᵢ Q' :=
    { toLinearMap := LinearMap.inl R V R
      map_app' := fun v ↦ by
        simp [Q', QuadraticMap.prod_apply, QuadraticMap.sq_apply] }
  refine ⟨incl, fun _ ↦ rfl, ?_, ?_, ?_⟩
  · rw [CliffordAlgebra.ι_sq_scalar]
    simp [Q', QuadraticMap.prod_apply, QuadraticMap.sq_apply]
  · intro v
    rw [CliffordAlgebra.map_apply_ι]
    have hortho : Q'.IsOrtho (0, 1) (incl v) := by
      change Q' ((0, 1) + (v, 0)) = Q' (0, 1) + Q' (v, 0)
      simp [Q', QuadraticMap.prod_apply, QuadraticMap.sq_apply, add_comm]
    exact CliffordAlgebra.ι_mul_ι_add_swap_of_isOrtho hortho
  · intro v
    rw [CliffordAlgebra.map_apply_ι, CliffordAlgebra.ι_sq_scalar]
    simp [incl, Q', QuadraticMap.prod_apply, QuadraticMap.sq_apply]
