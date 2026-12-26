import OMAStatements.S_mo_366910

open OMA.S_mo_366910 intervalIntegral

theorem sb (h : ℝ → ℝ) (T : ℝ) (hT : 0 < T) (hh : ContDiff ℝ 1 h) :
    (h T - h 0)^2 ≤ T * ∫ t in (0 : ℝ)..T, deriv h t ^ 2 := by
  have hc := hh.continuous_deriv_one
  obtain ⟨c, hct⟩ : ∃ c, T * c = h T - h 0 := ⟨(h T - h 0) / T, by field_simp⟩
  have hi : ∫ t in (0 : ℝ)..T, deriv h t = T * c :=
    hct ▸ integral_deriv_eq_sub (fun t _ => hh.differentiable (by norm_num) t) (hc.intervalIntegrable _ _)
  have hp : 0 ≤ ∫ t in (0 : ℝ)..T, (deriv h t - c)^2 :=
    integral_nonneg hT.le fun t _ => sq_nonneg _
  rw [integral_congr (g := fun t => deriv h t ^ 2 - 2*c*deriv h t + c^2) fun t _ => by ring, integral_add, integral_sub, integral_const_mul, hi, integral_const] at hp
  · simp at hp
    rw [← hct]
    nlinarith [mul_nonneg hT.le hp]
  all_goals apply Continuous.intervalIntegrable <;> fun_prop

theorem OMA.solution : type_of% @OMA.S_mo_366910.main := by
  refine ⟨fun n γ T hT hγ => ⟨?_, fun x₀ x₁ => ?_⟩, fun f t x => ⟨by simp [shearJac, Matrix.det_fin_three], ?_, ?_, fun i => by fin_cases i <;> simp [shearFlow], by simp⟩, fun x₀ x₁ => ?_, ?_⟩
  · rw [integral_finset_sum, Finset.mul_sum]
    exacts [Finset.sum_le_sum fun i _ => sb _ _ hT (hγ i), fun i _ => ((hγ i).continuous_deriv_one.pow 2).intervalIntegrable _ _]
  · simp [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    field_simp
  · ext i
    fin_cases i <;> simp [shearFlow]
  · ext i
    fin_cases i <;> simp [shearFlow]
  · refine ⟨?_, ?_, ?_⟩ <;> simp <;> ring
  · rintro A t rfl
    exact ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp [Matrix.mul_apply, Fin.sum_univ_three], by simp [Matrix.trace, Fin.sum_univ_three], by simp [Matrix.det_fin_three]⟩
