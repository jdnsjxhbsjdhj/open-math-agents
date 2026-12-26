import OMAStatements.S_mo_284024
import Mathlib

open MeasureTheory Set Real in
theorem OMA.solution : type_of% @OMA.S_mo_284024.main := by
  intro α ξ hα hα1 hξ lam hlt
  have hl : 0 < lam := div_pos hα (by linarith)
  have hX : 0 < ξ ^ α := by positivity
  have lp : ∀ β > 0, (∫ t in Ioi 0, exp (-(ξ * t)) *
      (t ^ (β - 1) * ∑' n : ℕ, (-(lam * t ^ α)) ^ n / Gamma (α * n + β))) =
      ξ ^ (α - β) / (ξ ^ α + lam) := fun β hβ => by
    let G : ℝ → ℕ → ℝ → ℝ := fun b n t =>
      b ^ n / Gamma (α * n + β) * (t ^ (α * n + β - 1) * exp (-(ξ * t)))
    have hI : ∀ b n, ∫ t in Ioi 0, G b n t = (ξ ^ β)⁻¹ * (b / ξ ^ α) ^ n := fun b n => by
      simp only [G]
      rw [integral_const_mul, integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hξ, one_div,
        inv_rpow hξ.le, rpow_add hξ, rpow_mul hξ.le, rpow_natCast, div_pow]
      field_simp
    have key := hasSum_integral_of_summable_integral_norm (F := G (-lam))
      (fun n => .const_mul (.of_integral_ne_zero (by
        rw [integral_rpow_mul_exp_neg_mul_Ioi (by positivity) hξ]; positivity)) _)
      (((summable_geometric_of_lt_one (by positivity) ((div_lt_one hX).2 hlt)).mul_left
        _).congr fun n => by
        rw [← hI]
        exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
          simp [G, abs_of_pos hl, abs_of_pos ht, abs_rpow_of_nonneg ht.le,
            abs_of_pos (by positivity : 0 < Gamma (α * n + β))])
    simp only [hI] at key
    convert key.unique ((hasSum_geometric_of_abs_lt_one (by
      rwa [neg_div, abs_neg, abs_of_pos (by positivity), div_lt_one hX])).mul_left _) using 1
    · exact setIntegral_congr_fun measurableSet_Ioi fun t (ht : 0 < t) => by
        simp only [G, ← tsum_mul_left, add_sub_assoc, rpow_add ht, rpow_mul ht.le,
          rpow_natCast, ← neg_mul, mul_pow]
        exact tsum_congr fun n => by ring
    · rw [rpow_sub hξ, neg_div, sub_neg_eq_add]
      field_simp
  have L1 := lp 1 one_pos
  have L2 := lp α hα
  simp only [sub_self, rpow_zero, one_mul] at L1 L2
  refine ⟨fun β hβ z => ?_, .of_integral_ne_zero (by rw [L1]; positivity), L1,
    by rw [L1, rpow_sub_one hξ.ne']; field_simp, by rw [add_comm, div_eq_mul_inv],
    by field_simp; ring, .of_integral_ne_zero (by rw [L2]; positivity), L2, fun T _ =>
    ((IntegrableOn.mono_set (.of_integral_ne_zero (by rw [L2]; positivity))
      Ioc_subset_Ioi_self).continuousOn_mul_of_subset (g := fun t => exp (ξ * t))
      (by fun_prop) isCompact_Icc measurableSet_Ioc Ioc_subset_Icc_self).congr_fun
      (fun t _ => by simp [exp_neg]) measurableSet_Ioc⟩
  obtain ⟨R, hR, hRα⟩ : ∃ R > 0, R ^ α = ‖z‖ + 1 :=
    ⟨_, by positivity, rpow_inv_rpow (by positivity) hα.ne'⟩
  refine .of_norm_bounded_eventually_nat ((summable_geometric_of_lt_one (by positivity)
    ((div_lt_one (by positivity)).2 (lt_add_one ‖z‖))).div_const (exp (-R) * R ^ (β - 1))) ?_
  filter_upwards [(tendsto_natCast_atTop_atTop.const_mul_atTop hα).eventually_ge_atTop 1]
    with n hn
  have h := GammaIntegral_convergent (by positivity : 0 < α * n + β)
  have hg : exp (-R) * R ^ (α * n + β - 1) ≤ Gamma (α * n + β) := by
    rw [Gamma_eq_integral (by positivity), ← integral_exp_neg_Ioi, ← integral_mul_const]
    exact (setIntegral_mono_on ((integrableOn_exp_neg_Ioi R).mul_const _)
      (h.mono_set (Ioi_subset_Ioi hR.le)) measurableSet_Ioi fun x (hx : R < x) => by
        gcongr; linarith).trans
      (setIntegral_mono_set h (ae_restrict_of_forall_mem measurableSet_Ioi fun x (hx : 0 < x) =>
        by positivity) (Ioi_subset_Ioi hR.le).eventuallyLE)
  rw [add_sub_assoc, rpow_add hR, rpow_mul hR.le, hRα, rpow_natCast, mul_left_comm] at hg
  rw [div_pow, div_div, norm_div, norm_pow]
  gcongr
  exact hg.trans (le_norm_self _)
