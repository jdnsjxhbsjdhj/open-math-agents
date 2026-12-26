import OMAStatements.S_mse_1259182
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mse_1259182.main := by
  intro X _ _ _ _
  choose f hf1 hf2 using fun n : ℕ =>
    exists_dual_vector'' ℝ (TopologicalSpace.denseSeq X n)
  have hb : ∀ (x : X) (n : ℕ), ‖f n x‖ ≤ ‖x‖ := fun x n => by
    simpa using (f n).le_of_opNorm_le (hf1 n) x
  have hmem : ∀ x : X, Memℓp (fun n : ℕ => f n x) ⊤ := fun x =>
    memℓp_infty ⟨‖x‖, by rintro _ ⟨n, rfl⟩; exact hb x n⟩
  let L : X →ₗ[ℝ] lp (fun _ : ℕ => ℝ) ⊤ :=
    { toFun := fun x => ⟨fun n => f n x, hmem x⟩
      map_add' := fun x y => by
        ext n
        exact map_add (f n) x y
      map_smul' := fun c x => by
        ext n
        exact map_smul (f n) c x }
  have hL : ∀ x, ‖L x‖ = ‖x‖ := by
    intro x
    apply le_antisymm
    · exact lp.norm_le_of_forall_le (norm_nonneg x) (fun n => hb x n)
    · refine le_of_forall_pos_le_add fun e he => ?_
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq X).exists_dist_lt x (half_pos he)
      rw [dist_eq_norm] at hn
      have h1 : ‖f n x‖ ≤ ‖L x‖ := lp.norm_apply_le_norm ENNReal.top_ne_zero (L x) n
      have h2 := hb (x - TopologicalSpace.denseSeq X n) n
      have h3 : f n (TopologicalSpace.denseSeq X n) = ‖TopologicalSpace.denseSeq X n‖ := hf2 n
      rw [map_sub, h3, Real.norm_eq_abs] at h2
      rw [Real.norm_eq_abs] at h1
      have h4 := norm_sub_norm_le x (TopologicalSpace.denseSeq X n)
      have h5 := (abs_le.mp h2).1
      have h6 := le_abs_self (f n x)
      linarith
  let T : X →ₗᵢ[ℝ] lp (fun _ : ℕ => ℝ) ⊤ := ⟨L, hL⟩
  refine ⟨LinearMap.range T.toLinearMap, ?_, ⟨T.equivRange.toContinuousLinearEquiv⟩⟩
  have h := T.isometry.isClosedEmbedding.isClosed_range
  rw [LinearMap.coe_range]
  exact h
