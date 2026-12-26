import OMAStatements.S_mo_130072
import Mathlib

open intervalIntegral in
lemma sqInt (w : ℝ → ℝ) (hw : ContDiff ℝ 1 w) (c x : ℝ) :
    ∫ s in (0:ℝ)..x, (c + deriv w s) ^ 2
      = x * c ^ 2 + 2 * c * (w x - w 0) + ∫ s in (0:ℝ)..x, deriv w s ^ 2 := by
  simp only [add_sq]
  rw [integral_add, integral_add, integral_const_mul,
    integral_deriv_eq_sub (fun s _ => hw.differentiable_one s)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  · simp
  all_goals exact Continuous.intervalIntegrable (by fun_prop) _ _

lemma dlin (a b : ℝ) : deriv (fun x : ℝ => a + b * x) = fun _ => b := by simp

open OMA.S_mo_130072 MeasureTheory in
theorem OMA.solution : type_of% @OMA.S_mo_130072.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro L tau g0 g1 x hL ht u
    have du : deriv u = fun _ => robinB L tau g0 g1 := dlin _ _
    refine ⟨⟨by simp [du], ?_, ?_⟩, fun w hw h2 h0 h1 => ?_⟩
    iterate 2 rw [du]; simp only [u, robinSol, robinA, robinB]; field
    have d1 : Differentiable ℝ w := hw.differentiable (by norm_num)
    have c := is_const_of_deriv_eq_zero hw.differentiable_deriv_two h2
    have lin : ∀ s, w s = w 0 + deriv w 0 * s := fun s => by
      linarith [is_const_of_deriv_eq_zero (f := fun s => w s - s * deriv w 0) (by fun_prop)
        (fun t => by simp (disch := fun_prop) [c t 0]) s 0]
    have : w 0 * (tau * (2 + tau * L)) = 0 := by
      linear_combination h1 - c L 0 - tau * lin L + (1 + tau * L) * h0
    linear_combination lin x + (1 + tau * x) * (mul_eq_zero.1 this).resolve_right (by positivity)
      - x * h0
  · intro L tau w x hL ht hw hx
    have b : (2 * (w x - w 0)) ^ 2 - 4 * L * ∫ s in (0:ℝ)..L, deriv w s ^ 2 ≤ 0 :=
      discrim_le_zero fun t => by
        linarith [sqInt w hw t x,
          intervalIntegral.integral_nonneg (μ := volume) hx.1 fun s _ => sq_nonneg (t + deriv w s),
          intervalIntegral.integral_mono_interval (μ := volume) le_rfl hx.1 hx.2
            (ae_of_all _ fun s => sq_nonneg (deriv w s)) (Continuous.intervalIntegrable (by fun_prop) 0 L),
          mul_le_mul_of_nonneg_left hx.2 (mul_self_nonneg t)]
    refine (and_iff_left_of_imp fun key h => ?_).2 ?_
    · unfold robinQuad at h
      exact (sq_nonpos_iff _).1 (key.trans (mul_nonpos_of_nonneg_of_nonpos (by positivity) (by nlinarith)))
    rw [div_add' _ _ _ ht.ne', div_mul_eq_mul_div, le_div_iff₀ ht]
    nlinarith [sq_nonneg (w x - w 0 - tau * L * w 0), mul_pos ht hL]
  · intro L tau g0 g1 v hL ht hv
    refine (and_iff_left_of_imp fun main => ?_).2 ?_
    · linarith [show 0 ≤ robinQuad L tau v from
        add_nonneg (intervalIntegral.integral_nonneg hL.le fun s _ => sq_nonneg _) (by positivity)]
    have := hv.differentiable_one
    have e1 : deriv (fun s => robinSol L tau g0 g1 s + v s) = fun s => robinB L tau g0 g1 + deriv v s :=
      funext fun s => by simp (disch := fun_prop) [robinSol]
    have du : deriv (robinSol L tau g0 g1) = fun _ => robinB L tau g0 g1 := dlin _ _
    unfold robinEnergy robinQuad
    rw [e1, du, sqInt v hv]
    simp [robinSol, robinA, robinB]
    field
  · intro k R tau hk hR ht
    obtain _ | n := k
    · omega
    have df : deriv (fun r : ℝ => r ^ (n + 1)) = fun r => ((n + 1 : ℕ) : ℝ) * r ^ n :=
      funext fun r => by simp
    simp only [df, Nat.add_sub_cancel]
    refine ⟨?_, by ring, by positivity, ?_, by gcongr; nlinarith⟩
    · rcases n with _ | m <;> simp <;> ring
    · rw [div_eq_div_iff (by positivity) (by positivity)]; ring
