import OMAStatements.S_mo_198203
import Mathlib.Tactic.Linarith

open Filter MeasureTheory ProbabilityTheory Set OMA.S_mo_198203
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_198203.main := by
  intro E Ω m P _ ℱ x r D N X τ ℓ A dn tests hr hx hh hl hit u f g C hu hc hfm hp hd hn
  let Y := ito r X τ ℓ A dn u
  let F := fun (ω : Ω) (s : ℝ) => Real.exp (-r*s) * f (X ω s)
  let B := fun s : ℝ => Real.exp (-r*s) * C
  have hC : 0 ≤ C := (norm_nonneg _).trans (hc x).1
  have hB : IntegrableOn B (Ioi 0) :=
    (integrableOn_exp_mul_Ioi (neg_neg_of_pos hr) 0).mul_const C
  have domin (ω : Ω) (s : ℝ) : ‖F ω s‖ ≤ B s := by
    unfold F B
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hc _).2 (Real.exp_pos _).le
  have hY : Martingale Y ℱ P := hit u hu
  have pos (n : ℕ) (ω : Ω) : 0 ≤ cap n (τ ω) := by
    cases he : τ ω with
    | none => exact Nat.cast_nonneg _
    | some t => exact le_min (Nat.cast_nonneg _) (hh ω t he).1
  have rep (n : ℕ) (ω : Ω) :
      Y n ω = Real.exp (-r * cap n (τ ω)) * u (X ω (cap n (τ ω))) +
        ∫ s in Ioc (0:ℝ) (cap n (τ ω)), F ω s := by
    have hz : (∫ s in Ioo (0:ℝ) (cap n (τ ω)),
        Real.exp (-r*s) * dn u (X ω s) ∂ℓ ω) = 0 := by
      apply setIntegral_eq_zero_of_ae_eq_zero
      filter_upwards [hl ω n] with s hs h
      rw [hn _ (hs h), mul_zero]
    have eq (s : ℝ) : Real.exp (-r*s) * (A u (X ω s) - r * u (X ω s)) = - F ω s := by
      unfold F
      rw [← hp, ← neg_sub (r * u (X ω s)), mul_neg]
    simp only [Y, ito, hz, eq, integral_neg, add_zero, sub_neg_eq_add]
  have mean (n : ℕ) : (∫ ω, Y n ω ∂P) = u x := by
    have h0 : Y 0 = fun _ => u x := by
      funext ω
      have hcap : cap 0 (τ ω) = 0 := by
        cases he : τ ω with
        | none => simp [cap]
        | some t => simp [cap, (hh ω t he).1]
      rw [rep, hcap]
      simp [hx]
    simpa [h0] using (hY.setIntegral_eq (Nat.zero_le n) MeasurableSet.univ).symm
  have top (n : ℕ) (ω : Ω) :
      ‖Real.exp (-r * (n:ℝ)) * u (X ω n)‖ ≤ Real.exp (-r * (n:ℝ)) * C := by
    rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact mul_le_mul_of_nonneg_left (hc _).1 (Real.exp_pos _).le
  have lim (ω : Ω) : Tendsto (fun n => Y n ω) atTop (𝓝 (payoff r (X ω) f g (τ ω))) := by
    cases he : τ ω with
    | some t =>
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop t)] with n h
      rw [rep, he, cap, min_eq_right h, hd _ (hh ω t he).2]
      rfl
    | none =>
      have hzero : Tendsto (fun n : ℕ => Real.exp (-r * (n:ℝ)) * u (X ω n))
          atTop (𝓝 0) := by
        apply squeeze_zero_norm (fun n => top n ω)
        have h := Real.tendsto_exp_atBot.comp
          (tendsto_natCast_atTop_atTop.const_mul_atTop_of_neg (neg_neg_of_pos hr))
        simpa [Function.comp_def] using h.mul_const C
      have hf : IntegrableOn (F ω) (Ioi 0) := hB.mono'
        ((Real.measurable_exp.comp (measurable_const.mul measurable_id)).mul
          (hfm ω)).aestronglyMeasurable (ae_of_all _ (domin ω))
      have ht := intervalIntegral_tendsto_integral_Ioi 0 hf tendsto_natCast_atTop_atTop
      have hu' := hzero.add ht
      rw [zero_add] at hu'
      apply hu'.congr'
      filter_upwards with n
      rw [rep, he, cap, intervalIntegral.integral_of_le (Nat.cast_nonneg _)]
  suffices hh' : Tendsto (fun n => ∫ ω, Y n ω ∂P) atTop
      (𝓝 (∫ ω, payoff r (X ω) f g (τ ω) ∂P)) from
    tendsto_nhds_unique (by simp_rw [mean]; exact tendsto_const_nhds) hh'
  refine tendsto_integral_of_dominated_convergence (fun _ => C + ∫ s in Ioi 0, B s)
    (fun n => (hY.integrable n).aestronglyMeasurable) (integrable_const _) ?_ (ae_of_all _ lim)
  intro n
  apply ae_of_all
  intro ω
  rw [rep]
  apply (norm_add_le _ _).trans
  apply add_le_add
  · rw [norm_mul, Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    exact (mul_le_of_le_one_left (norm_nonneg _) (Real.exp_le_one_iff.mpr
      (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hr.le) (pos n ω)))).trans (hc _).1
  · have hs : Ioc (0:ℝ) (cap n (τ ω)) ⊆ Ioi 0 := fun _ h => h.1
    exact (norm_integral_le_of_norm_le (hB.mono_set hs)
      (ae_of_all _ (domin ω))).trans (setIntegral_mono_set hB
        (ae_of_all _ fun _ => mul_nonneg (Real.exp_pos _).le hC) (ae_of_all _ hs))
