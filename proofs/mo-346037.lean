import OMAStatements.S_mo_346037
import Mathlib

theorem OMA.solution : type_of% @OMA.S_mo_346037.main := by
  refine ⟨?_, ?_, ?_⟩
  · intro G _ σ K hσ hK
    refine ⟨Quotient.map₂ (fun g h => g * (σ g)⁻¹ * σ h) fun g g' hg h h' hh =>
      QuotientGroup.leftRel_apply.2 ?_, fun _ _ => rfl, ?_, ?_, ?_, ?_⟩
    · have e1 := hK _ (QuotientGroup.leftRel_apply.1 hg)
      have hb := QuotientGroup.leftRel_apply.1 hh
      have e2 := hK _ hb
      rw [map_mul, map_inv, inv_mul_eq_iff_eq_mul] at e1 e2
      simpa [mul_assoc, e1, e2] using hb
    all_goals (repeat (first | rintro ⟨_⟩ | intro)); exact congrArg (⟦·⟧) (by simp [hσ, mul_assoc])
  · intro n k _
    refine ⟨?_, ?_, ?_, ?_⟩ <;> intros
    · simp_all [Matrix.IsSymm, Matrix.transpose_nonsing_inv, mul_assoc]
    all_goals group
  · intro n
    simp only [mem_sphere_zero_iff_norm]
    have iso : ∀ x a b : EuclideanSpace ℝ (Fin (n+1)), ‖x‖ = 1 →
        inner ℝ ((2 * inner ℝ x a) • x - a) ((2 * inner ℝ x b) • x - b) = inner ℝ a b := by
      intro x a b hx
      simp only [inner_sub_right, inner_sub_left, real_inner_smul_right, real_inner_smul_left,
        real_inner_self_eq_norm_sq, hx]
      rw [real_inner_comm x a]; ring
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro x hx y hy
      have h := iso x y y hx
      rw [real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, hy] at h
      exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h
    · fun_prop
    · intro x hx
      rw [real_inner_self_eq_norm_sq, hx]
      module
    · intro x hx y _
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx]
      module
    · intro x hx y _ z _
      rw [iso x y z hx]
      simp only [inner_sub_right, real_inner_smul_right]
      module
    · intro x hx
      refine ⟨{y | 0 < inner ℝ x y}, IsOpen.mem_nhds (isOpen_lt continuous_const (by fun_prop))
        (by simp [hx]), fun y hy hyS h => ?_⟩
      have := congrArg (inner ℝ · y) h
      simp only [inner_sub_left, real_inner_smul_left, real_inner_self_eq_norm_sq, hyS] at this
      exact ((inner_eq_one_iff_of_norm_eq_one (𝕜 := ℝ) hx hyS).1 (by nlinarith [hy.out])).symm
