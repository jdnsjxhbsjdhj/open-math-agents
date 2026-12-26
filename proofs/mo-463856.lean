import OMAStatements.S_mo_463856
import Mathlib

section

open OMA.S_mo_463856

lemma mo463856_T (k : ℕ) :
    Filter.Tendsto (fun r : ℝ => r ^ k * Real.exp (-r / 2)) Filter.atTop (nhds 0) := by
  simpa [div_eq_inv_mul] using tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero k 2⁻¹ (by norm_num)

theorem OMA.solution : type_of% @OMA.S_mo_463856.main := by
  have h1 : Filter.Tendsto hydU1 Filter.atTop (nhds 0) := by
    unfold hydU1; simpa using Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1
  refine ⟨?_, ?_, ?_, fun E L n hE _ _ _ => ?_, fun m n _ _ => ?_,
    tendsto_const_nhds.div_atTop ((Filter.tendsto_pow_atTop two_ne_zero).comp
      tendsto_natCast_atTop_atTop)⟩
  · -- (1) Ground state u₁(r) = r e^{-r}
    have e : deriv hydU1 = fun r => (1 - r) * Real.exp (-r) :=
      funext fun r => by unfold hydU1; simp (disch := fun_prop); ring
    refine ⟨by simp [hydU1], fun r hr => ⟨by unfold hydU1; positivity, ?_⟩, h1, ?_⟩
    · rw [e]; simp (disch := fun_prop) [hydU1]; field_simp; ring
    · refine (((((h1.add Real.tendsto_exp_neg_atTop_nhds_zero).pow 2).add (h1.pow 2)).div_const
        4).neg.sub_const _).congr (fun R => (intervalIntegral.integral_deriv_eq_sub'
        (fun r => -(((hydU1 r + Real.exp (-r)) ^ 2 + hydU1 r ^ 2) / 4)) (funext fun x => ?_)
        (fun _ _ => by unfold hydU1; fun_prop) (by unfold hydU1; fun_prop)).symm)
        |>.mono_right (by norm_num [hydU1])
      simp (disch := fun_prop) [hydU1]; ring
  · -- (2) First excited state u₂(r) = r (2 - r) e^{-r/2}
    have e : deriv hydU2 = fun r => (2 - 3 * r + r ^ 2 / 2) * Real.exp (-r / 2) :=
      funext fun r => by unfold hydU2; simp (disch := fun_prop); ring
    refine ⟨by simp [hydU2], fun r hr => ⟨by simp [hydU2, hr.ne', sub_eq_zero, @eq_comm ℝ 2], ?_⟩,
      (((mo463856_T 1).const_mul 2).sub (mo463856_T 2)).congr (fun r => by unfold hydU2; ring)
        |>.mono_right (by norm_num)⟩
    rw [e]; simp (disch := fun_prop) [hydU2]; field_simp; ring
  · -- (3) Exact L² orthogonality ⟨u₁, u₂⟩ = 0 on [0, ∞)
    refine (((h1.mul (mo463856_T 2)).const_mul (2 / 3)).sub_const _).congr
      (fun R => (intervalIntegral.integral_deriv_eq_sub'
      (fun r => 2 / 3 * (hydU1 r * (r ^ 2 * Real.exp (-r / 2)))) (funext fun x => ?_)
      (fun _ _ => by unfold hydU1; fun_prop) (by unfold hydU1 hydU2; fun_prop)).symm)
      |>.mono_right (by norm_num [hydU1])
    simp (disch := fun_prop) [hydU1, hydU2]; ring
  · -- (4) Bohr-Sommerfeld quantization equivalence
    rw [mul_right_inj' (by positivity), sub_eq_iff_eq_add, one_div, inv_eq_iff_eq_inv,
      Real.sqrt_eq_iff_eq_sq (by linarith) (by positivity), inv_pow, neg_eq_iff_eq_neg, neg_div,
      one_div]
  · -- (5) Rydberg energy monotonicity
    rw [neg_div, neg_div, neg_lt_neg_iff]; gcongr

end
