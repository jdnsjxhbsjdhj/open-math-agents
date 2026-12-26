import OMAReductions.R_wp_falconer_s_conjecture_R1_H1_R1

-- Proof of wp-falconer-s-conjecture.R1.H1.R1.H1
-- Credit: @Oceanswave

/-!
Proves `wp-falconer-s-conjecture.R1.H1.R1.H1`: translates and rescales any compact set `E ⊆ ℝ²`
with `dimH E > 1` into the unit closed ball with `0 ∈ E'` and a unit-norm point, preserving
Hausdorff dimension and scaling the Lebesgue measure of the distance set by `r⁻¹`.
-/

open scoped Pointwise

theorem OMA.solution : OMA.R_wp_falconer_s_conjecture_R1_H1_R1.H1 := by
  intro hnorm E hEc hdim
  have hnot_sub : ¬ E.Subsingleton := by
    intro h
    rw [dimH_subsingleton h] at hdim
    exact not_lt_of_ge zero_le hdim
  obtain ⟨x₀, hx₀, z₀, hz₀, hne⟩ : ∃ x₀ ∈ E, ∃ z₀ ∈ E, x₀ ≠ z₀ := by
    by_contra h
    apply hnot_sub
    intro a ha b hb
    exact Classical.not_not.mp (fun hab => h ⟨a, ha, b, hb, hab⟩)
  have hcont : Continuous (fun x : EuclideanSpace ℝ (Fin 2) => ‖x - x₀‖) :=
    (continuous_id.sub continuous_const).norm
  obtain ⟨x₁, hx₁, hmax⟩ := hEc.exists_isMaxOn ⟨x₀, hx₀⟩ hcont.continuousOn
  set r : ℝ := ‖x₁ - x₀‖ with hr_def
  have hr : 0 < r :=
    lt_of_lt_of_le (norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)) (hmax hz₀)
  let T : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => x - x₀
      invFun := fun x => x + x₀
      left_inv := fun x => sub_add_cancel x x₀
      right_inv := fun x => add_sub_cancel_right x x₀
      isometry_toFun := Isometry.of_dist_eq fun x y => by
        rw [dist_eq_norm, dist_eq_norm, sub_sub_sub_cancel_right] }
  let S : EuclideanSpace ℝ (Fin 2) ≃L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    { toFun := fun x => r⁻¹ • x
      invFun := fun x => r • x
      left_inv := fun x => by simp [smul_smul, hr.ne']
      right_inv := fun x => by simp [smul_smul, hr.ne']
      map_add' := smul_add r⁻¹
      map_smul' := fun c x => smul_comm r⁻¹ c x
      continuous_toFun := continuous_id.const_smul r⁻¹
      continuous_invFun := continuous_id.const_smul r }
  let E' := S '' (T '' E)
  have hE'_comp : IsCompact E' := (hEc.image T.continuous).image S.continuous
  have hE'_zero : (0 : EuclideanSpace ℝ (Fin 2)) ∈ E' := by
    refine ⟨T x₀, ⟨x₀, hx₀, rfl⟩, ?_⟩
    simp [T, S]
  have hE'_ball : E' ⊆ Metric.closedBall 0 1 := by
    rintro _ ⟨_, ⟨x, hx, rfl⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    change ‖r⁻¹ • (x - x₀)‖ ≤ 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
    calc r⁻¹ * ‖x - x₀‖ ≤ r⁻¹ * r :=
      mul_le_mul_of_nonneg_left (hmax hx) (inv_nonneg.mpr hr.le)
      _ = 1 := inv_mul_cancel₀ hr.ne'
  have hE'_unit : ∃ y ∈ E', ‖y‖ = 1 := by
    refine ⟨S (T x₁), ⟨T x₁, ⟨x₁, hx₁, rfl⟩, rfl⟩, ?_⟩
    change ‖r⁻¹ • (x₁ - x₀)‖ = 1
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hr.le), ← hr_def]
    exact inv_mul_cancel₀ hr.ne'
  have hE'_dim : 1 < dimH E' := by
    dsimp only [E']
    rw [S.dimH_image, T.dimH_image]
    exact hdim
  have hpos' : 0 < MeasureTheory.volume {d : ℝ | ∃ x ∈ E', ∃ y ∈ E', dist x y = d} :=
    hnorm E' hE'_comp hE'_zero hE'_ball hE'_unit hE'_dim
  have hdist : ∀ x y : EuclideanSpace ℝ (Fin 2),
      dist (S (T x)) (S (T y)) = r⁻¹ * dist x y := by
    intro x y
    change dist (r⁻¹ • (x - x₀)) (r⁻¹ • (y - x₀)) = r⁻¹ * dist x y
    rw [dist_eq_norm, dist_eq_norm, ← smul_sub, sub_sub_sub_cancel_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hr.le)]
  have hΔ_eq : {d : ℝ | ∃ x ∈ E', ∃ y ∈ E', dist x y = d} =
      r⁻¹ • {d : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = d} := by
    ext d
    constructor
    · rintro ⟨_, ⟨_, ⟨x, hx, rfl⟩, rfl⟩, _, ⟨_, ⟨y, hy, rfl⟩, rfl⟩, rfl⟩
      exact ⟨dist x y, ⟨x, hx, y, hy, rfl⟩, (hdist x y).symm⟩
    · rintro ⟨t, ⟨x, hx, y, hy, rfl⟩, rfl⟩
      exact ⟨S (T x), ⟨T x, ⟨x, hx, rfl⟩, rfl⟩, S (T y),
        ⟨T y, ⟨y, hy, rfl⟩, rfl⟩, hdist x y⟩
  rw [hΔ_eq, MeasureTheory.Measure.addHaar_smul] at hpos'
  by_contra hzero
  have hv0 : MeasureTheory.volume {d : ℝ | ∃ x ∈ E, ∃ y ∈ E, dist x y = d} = 0 :=
    le_antisymm (not_lt.mp hzero) zero_le
  rw [hv0, mul_zero] at hpos'
  exact lt_irrefl 0 hpos'
