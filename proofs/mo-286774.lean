import OMAStatements.S_mo_286774

open OMA.S_mo_286774

namespace OMA.P286774

open UpperHalfPlane Matrix

abbrev SL := Matrix.SpecialLinearGroup (Fin 2) ℤ

abbrev M2 := Matrix (Fin 2) (Fin 2) ℚ

/-- the rational matrix of an element of the modular group -/
def rat (γ : SL) : M2 := (γ : Matrix (Fin 2) (Fin 2) ℤ).map (Int.castRingHom ℚ)

theorem rat_mul (γ δ : SL) : rat (γ * δ) = rat γ * rat δ := by
  unfold rat
  rw [Matrix.SpecialLinearGroup.coe_mul, Matrix.map_mul]

theorem rat_one : rat 1 = 1 := by
  unfold rat
  rw [Matrix.SpecialLinearGroup.coe_one]
  exact Matrix.map_one _ (map_zero _) (map_one _)

theorem act_def (γ : SL) (M : M2) : act γ M = rat γ * M * rat γ⁻¹ := rfl

theorem act_mul_rat (γ : SL) (M : M2) : act γ M * rat γ = rat γ * M := by
  rw [act_def, mul_assoc, ← rat_mul, inv_mul_cancel, rat_one, mul_one]

theorem act_inv (γ : SL) (M : M2) : act γ⁻¹ (act γ M) = M := by
  rw [act_def, act_def, inv_inv, ← mul_assoc, ← mul_assoc, ← rat_mul, inv_mul_cancel, rat_one, one_mul,
    mul_assoc, ← rat_mul, inv_mul_cancel, rat_one, mul_one]

theorem im_lin {c d : ℝ} {τ : ℍ} (h : (c : ℂ) * τ + d = 0) : c = 0 ∧ d = 0 := by
  have h1 := congrArg Complex.im h
  simp at h1
  have h2 : c = 0 := by
    rcases h1 with h1 | h1
    · exact h1
    · exact absurd h1 τ.im_pos.ne'
  refine ⟨h2, ?_⟩
  rw [h2] at h
  simpa using h

theorem period_smul (γ : SL) (τ : ℍ) : ∃ j : ℂ, j ≠ 0 ∧
    ((rat γ).map (algebraMap ℚ ℂ)) *ᵥ period τ = j • period (γ • τ) := by
  have hdet : ((γ 0 0 : ℤ) : ℝ) * γ 1 1 - ((γ 0 1 : ℤ) : ℝ) * γ 1 0 = 1 := by
    have h := γ.det_coe
    rw [Matrix.det_fin_two] at h
    exact_mod_cast h
  have hj : ((γ 1 0 : ℤ) : ℂ) * τ + ((γ 1 1 : ℤ) : ℂ) ≠ 0 := by
    intro h
    have h1 := im_lin (c := ((γ 1 0 : ℤ) : ℝ)) (d := ((γ 1 1 : ℤ) : ℝ)) (τ := τ) (by push_cast; exact h)
    rw [h1.1, h1.2] at hdet
    simp at hdet
  refine ⟨_, hj, ?_⟩
  have h2 : ((γ • τ : ℍ) : ℂ) = (((γ 0 0 : ℤ) : ℂ) * τ + ((γ 0 1 : ℤ) : ℂ)) /
      (((γ 1 0 : ℤ) : ℂ) * τ + ((γ 1 1 : ℤ) : ℂ)) := by
    rw [UpperHalfPlane.coe_specialLinearGroup_apply]
    simp
  refine funext (Fin.forall_fin_two.2 ⟨?_, ?_⟩)
  · have e : ((((γ 1 0 : ℤ) : ℂ) * τ + ((γ 1 1 : ℤ) : ℂ)) • period (γ • τ)) 0 =
        (((γ 1 0 : ℤ) : ℂ) * τ + ((γ 1 1 : ℤ) : ℂ)) * ((γ • τ : ℍ) : ℂ) := rfl
    rw [e, h2, mul_div_assoc', mul_div_cancel_left₀ _ hj]
    simp [period, rat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · simp [period, rat, Matrix.mulVec, dotProduct, Fin.sum_univ_two]

theorem hodge_act (γ : SL) (M : M2) (τ : ℍ) (h : IsHodge M τ) : IsHodge (act γ M) (γ • τ) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨j, hj, hp⟩ := period_smul γ τ
  refine ⟨c, ?_⟩
  have h1 : (act γ M).map (algebraMap ℚ ℂ) * (rat γ).map (algebraMap ℚ ℂ) =
      (rat γ).map (algebraMap ℚ ℂ) * M.map (algebraMap ℚ ℂ) := by
    rw [← Matrix.map_mul, ← Matrix.map_mul, act_mul_rat]
  have h2 : (act γ M).map (algebraMap ℚ ℂ) *ᵥ (j • period (γ • τ)) = c • (j • period (γ • τ)) := by
    rw [← hp, Matrix.mulVec_mulVec, h1, ← Matrix.mulVec_mulVec, hc, Matrix.mulVec_smul]
  rw [Matrix.mulVec_smul, smul_comm c j] at h2
  exact smul_right_injective _ hj h2

theorem hodge_iff (γ : SL) (M : M2) (τ : ℍ) : IsHodge M τ ↔ IsHodge (act γ M) (γ • τ) := by
  refine ⟨hodge_act γ M τ, fun h => ?_⟩
  have h1 := hodge_act γ⁻¹ _ _ h
  rwa [act_inv, inv_smul_smul] at h1

theorem quad {M : M2} {τ : ℍ} (h : IsHodge M τ) :
    ((M 1 0 : ℚ) : ℂ) * τ * τ + ((M 1 1 : ℚ) : ℂ) * τ = ((M 0 0 : ℚ) : ℂ) * τ + ((M 0 1 : ℚ) : ℂ) := by
  obtain ⟨c, hc⟩ := h
  have h0 := congrFun hc 0
  have h1 := congrFun hc 1
  simp [period, Matrix.mulVec, dotProduct, Fin.sum_univ_two] at h0 h1
  rw [h0, ← h1]
  ring

theorem scalar_of {M : M2} (h1 : M 1 0 = 0) (h2 : M 0 1 = 0) (h3 : M 1 1 = M 0 0) :
    M = M 0 0 • (1 : M2) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [h1, h2, h3]

theorem unique_fibre (M : M2) (hM : ∀ q : ℚ, M ≠ q • (1 : M2)) (τ σ : ℍ) (h1 : IsHodge M τ) (h2 : IsHodge M σ) :
    τ = σ := by
  have q1 := quad h1
  have q2 := quad h2
  by_cases hc : M 1 0 = 0
  · exfalso
    rw [hc] at q1
    have h3 := im_lin (c := ((M 1 1 - M 0 0 : ℚ) : ℝ)) (d := ((-M 0 1 : ℚ) : ℝ)) (τ := τ) (by
      push_cast
      push_cast at q1
      linear_combination q1)
    have h4 : M 1 1 - M 0 0 = 0 := by exact_mod_cast h3.1
    have h5 : -M 0 1 = 0 := by exact_mod_cast h3.2
    exact hM _ (scalar_of hc (neg_eq_zero.1 h5) (sub_eq_zero.1 h4))
  · have h3 : ((τ : ℂ) - σ) * (((M 1 0 : ℚ) : ℂ) * (τ + σ) + (((M 1 1 : ℚ) : ℂ) - ((M 0 0 : ℚ) : ℂ))) = 0 := by
      linear_combination q1 - q2
    rcases mul_eq_zero.1 h3 with h4 | h4
    · exact UpperHalfPlane.ext (sub_eq_zero.1 h4)
    · exfalso
      have h5 := congrArg Complex.im h4
      simp at h5
      rcases h5 with h5 | h5
      · exact hc h5
      · have := τ.im_pos
        have := σ.im_pos
        linarith

/-- the upper unipotent element -/
def up : SL := ⟨!![1, 1; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- the lower unipotent element -/
def lo : SL := ⟨!![1, 0; 1, 1], by simp [Matrix.det_fin_two]⟩

theorem rat_up (n : ℕ) : rat (up ^ n) = !![1, (n : ℚ); 0, 1] := by
  induction n with
  | zero =>
    rw [pow_zero, rat_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    have h : rat up = !![1, 1; 0, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rat, up]
    rw [pow_succ, rat_mul, ih, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two, add_comm]

theorem rat_lo (n : ℕ) : rat (lo ^ n) = !![1, 0; (n : ℚ), 1] := by
  induction n with
  | zero =>
    rw [pow_zero, rat_one]
    ext i j
    fin_cases i <;> fin_cases j <;> simp
  | succ n ih =>
    have h : rat lo = !![1, 0; 1, 1] := by
      ext i j
      fin_cases i <;> fin_cases j <;> simp [rat, lo]
    rw [pow_succ, rat_mul, ih, h]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_two]

theorem flat_scalar {Γ : Subgroup SL} (hΓ : Γ.FiniteIndex) {M : M2} (h : IsFlat Γ M) : M = M 0 0 • (1 : M2) := by
  obtain ⟨n, hn, -, hn'⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hΓ.index_ne_zero up
  obtain ⟨m, hm, -, hm'⟩ := Subgroup.exists_pow_mem_of_index_ne_zero hΓ.index_ne_zero lo
  have h1 := act_mul_rat (up ^ n) M
  rw [h _ hn', rat_up] at h1
  have h2 := act_mul_rat (lo ^ m) M
  rw [h _ hm', rat_lo] at h2
  have a0 := congrFun (congrFun h1 0) 0
  have a1 := congrFun (congrFun h1 0) 1
  have b0 := congrFun (congrFun h2 0) 0
  simp [Matrix.mul_apply, Fin.sum_univ_two] at a0 a1 b0
  have hn0 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  have hm0 : (m : ℚ) ≠ 0 := by exact_mod_cast hm.ne'
  have c1 : M 1 0 = 0 := by
    rcases a0 with a0 | a0
    · exact absurd (by exact_mod_cast a0) hn.ne'
    · exact a0
  have c2 : M 0 1 = 0 := by
    rcases b0 with b0 | b0
    · exact b0
    · exact absurd (by exact_mod_cast b0) hm.ne'
  refine scalar_of c1 c2 ?_
  apply mul_left_cancel₀ hn0
  linarith

theorem scalar_flat (Γ : Subgroup SL) (q : ℚ) : IsFlat Γ (q • (1 : M2)) := by
  intro γ _
  rw [act_def, mul_smul_comm, mul_one, smul_mul_assoc, ← rat_mul, mul_inv_cancel, rat_one]

end OMA.P286774

theorem OMA.solution : type_of% @OMA.S_mo_286774.main := by
  refine ⟨OMA.P286774.hodge_iff, OMA.P286774.unique_fibre, fun Γ hΓ M => ⟨fun h => ⟨_, OMA.P286774.flat_scalar hΓ h⟩, ?_⟩,
    !![0, -1; 1, 0], ⟨Complex.I, ?_⟩, fun Γ hΓ h => ?_⟩
  · rintro ⟨q, rfl⟩
    exact OMA.P286774.scalar_flat Γ q
  · funext i
    fin_cases i <;> simp [period, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  · have h1 := congrFun (congrFun (OMA.P286774.flat_scalar hΓ h) 1) 0
    simp at h1
