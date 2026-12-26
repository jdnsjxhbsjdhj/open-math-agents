import OMAStatements.S_mo_268081

open Filter Topology Polynomial MeasureTheory Laplacian InnerProductSpace
open scoped ContDiff

namespace OMA.S_mo_268081

private theorem parametrization {m : ℕ} (hm : 2 ≤ m) (x y : ℂ) :
    y ^ m = x ^ (m + 1) ↔ ∃ t : ℂ, x = t ^ m ∧ y = t ^ (m + 1) := by
  constructor
  · intro h
    by_cases hx : x = 0
    · have hy : y = 0 := by
        apply eq_zero_of_pow_eq_zero (n := m)
        simpa [hx] using h
      exact ⟨0, by simp [hx, hy, zero_pow (show m ≠ 0 by omega)]⟩
    · have ht : (y / x) ^ m = x := by
        rw [div_pow, h, pow_succ, mul_div_cancel_left₀ _ (pow_ne_zero _ hx)]
      exact ⟨y / x, ht.symm, by rw [pow_succ, ht, mul_div_cancel₀ _ hx]⟩
  · rintro ⟨t, rfl, rfl⟩
    rw [← pow_mul, ← pow_mul, Nat.mul_comm]

private theorem nonnormal {m : ℕ} (hm : 2 ≤ m) :
    ¬ IsIntegrallyClosed (Algebra.adjoin ℂ ({X ^ m, X ^ (m + 1)} : Set ℂ[X])) := by
  let A := Algebra.adjoin ℂ ({X ^ m, X ^ (m + 1)} : Set ℂ[X])
  have hcoeff : ∀ p ∈ A, p.coeff 1 = 0 := by
    intro p hp
    unfold A at hp
    induction hp using Algebra.adjoin_induction with
    | mem q hq =>
      rcases hq with hq | hq
      · rw [hq, coeff_X_pow, if_neg (by omega)]
      · rw [Set.mem_singleton_iff.mp hq, coeff_X_pow, if_neg (by omega)]
    | algebraMap c => simp [Polynomial.algebraMap_eq]
    | add a b _ _ ha hb => simp [ha, hb]
    | mul a b _ _ ha hb => simp [mul_coeff_one, ha, hb]
  let a : A := ⟨X ^ m, Algebra.subset_adjoin (by simp)⟩
  let b : A := ⟨X ^ (m + 1), Algebra.subset_adjoin (by simp)⟩
  intro hnormal
  have : IsIntegrallyClosed A := hnormal
  have hd : a ^ m ∣ b ^ m := by
    refine ⟨a, ?_⟩
    apply Subtype.ext
    change (X ^ (m + 1) : ℂ[X]) ^ m = (X ^ m) ^ m * X ^ m
    rw [← pow_succ, ← pow_mul, ← pow_mul, Nat.mul_comm]
  obtain ⟨c, hc⟩ := (IsIntegrallyClosed.pow_dvd_pow_iff (show m ≠ 0 by omega)).mp hd
  have e := congrArg (fun p : A => (p : ℂ[X])) hc
  change (X ^ (m + 1) : ℂ[X]) = X ^ m * (c : ℂ[X]) at e
  rw [pow_succ] at e
  have he := mul_left_cancel₀ (pow_ne_zero m (X_ne_zero (R := ℂ))) e
  have h := hcoeff c c.property
  rw [← he, coeff_X_one] at h
  exact one_ne_zero h

private theorem regular_iff {m : ℕ} (hm : 2 ≤ m) {x y z : ℂ}
    (h : y ^ m * z = x ^ (m + 1)) : regular m x y z ↔ y ≠ 0 := by
  constructor
  · intro hr hy
    have hx : x = 0 := by
      apply eq_zero_of_pow_eq_zero (n := m + 1)
      rw [← h, hy, zero_pow (by omega), zero_mul]
    simp [regular, hx, hy, zero_pow (show m ≠ 0 by omega),
      zero_pow (show m - 1 ≠ 0 by omega)] at hr
  · exact fun hy => ⟨h, Or.inr (Or.inr (pow_ne_zero _ hy))⟩

private theorem change_lift (a x y z v : ℂ) (ha : a ≠ 0) :
    sqNorm (a * x) (a * y) (a * z) (a ^ 2 * v) = sqNorm x y z v := by
  have hs : fsSum (a * x) (a * y) (a * z) = ‖a‖ ^ 2 * fsSum x y z := by
    simp only [fsSum, norm_mul, mul_pow, mul_add]
  unfold sqNorm
  rw [hs, norm_mul, norm_mul, norm_pow, mul_pow, mul_pow,
    show ‖a‖ ^ 2 * ‖y‖ ^ 2 * (‖a‖ ^ 2 * fsSum x y z) =
      (‖a‖ ^ 2) ^ 2 * (‖y‖ ^ 2 * fsSum x y z) by ring]
  exact mul_div_mul_left _ _ (by positivity)

private theorem fs_pos (x y z : ℂ) (hy : y ≠ 0) : 0 < fsSum x y z := by
  unfold fsSum
  positivity

private theorem smooth_sq {n : ℕ∞ω} {f : ℂ → ℂ} {p : ℂ} (hf : AnalyticAt ℂ f p) :
    ContDiffAt ℝ n (fun t => ‖f t‖ ^ 2) p :=
  (hf.contDiffAt.restrict_scalars ℝ).norm_sq ℂ

-- 在每个全纯标架中，度量势与 Fubini–Study 势之差是调和函数。
private theorem curvature {x y z v : ℂ → ℂ} {p : ℂ}
    (hx : AnalyticAt ℂ x p) (hy : AnalyticAt ℂ y p) (hz : AnalyticAt ℂ z p)
    (hv : AnalyticAt ℂ v p) (hyp : y p ≠ 0) (hvp : v p ≠ 0) :
    0 < sqNorm (x p) (y p) (z p) (v p) ∧
    ContDiffAt ℝ ∞ (fun t => sqNorm (x t) (y t) (z t) (v t)) p ∧
    Δ (fun t => -Real.log (sqNorm (x t) (y t) (z t) (v t))) p =
      Δ (fun t => Real.log (fsSum (x t) (y t) (z t))) p := by
  have hp := fs_pos (x p) (y p) (z p) hyp
  have hs (n : ℕ∞ω) : ContDiffAt ℝ n (fun t => fsSum (x t) (y t) (z t)) p :=
    ((smooth_sq hx).add (smooth_sq hy)).add (smooth_sq hz)
  refine ⟨div_pos (by positivity) (mul_pos (by positivity) hp),
    (smooth_sq hv).div ((smooth_sq hy).mul (hs ∞)) (mul_ne_zero (by positivity) hp.ne'), ?_⟩
  let F := fun t => Real.log (fsSum (x t) (y t) (z t))
  let G := fun t => 2 * (Real.log ‖y t‖ - Real.log ‖v t‖)
  have hF : ContDiffAt ℝ 2 F p := (hs 2).log hp.ne'
  have hG : HarmonicAt G p :=
    ((hy.harmonicAt_log_norm hyp).sub (hv.harmonicAt_log_norm hvp)).const_smul (c := 2)
  have he : (fun t => -Real.log (sqNorm (x t) (y t) (z t) (v t))) =ᶠ[𝓝 p] F + G := by
    filter_upwards [hy.continuousAt.eventually_ne hyp, hv.continuousAt.eventually_ne hvp]
      with t hyt hvt
    have hf := fs_pos (x t) (y t) (z t) hyt
    simp only [sqNorm, Pi.add_apply, F, G]
    rw [Real.log_div (by positivity) (by positivity), Real.log_mul (by positivity) hf.ne',
      Real.log_pow, Real.log_pow]
    push_cast
    ring
  calc
    _ = Δ (F + G) p := (laplacian_congr_nhds he).eq_of_nhds
    _ = Δ F p := by rw [hF.laplacian_add hG.1, hG.2.eq_of_nhds, Pi.zero_apply, add_zero]

private theorem blowup (m : ℕ) :
    Tendsto (fun t : ℂ => sqNorm (t ^ m) (t ^ (m + 1)) 1 1) (𝓝[≠] 0) atTop := by
  let d := fun t : ℂ => ‖t ^ (m + 1)‖ ^ 2 * fsSum (t ^ m) (t ^ (m + 1)) 1
  have hc : Continuous d := by unfold d fsSum; fun_prop
  have hd : Tendsto d (𝓝[≠] 0) (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hz : d 0 = 0 := by simp [d]
      simpa only [hz] using (hc.tendsto 0).mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))
    · apply eventually_nhdsWithin_of_forall
      intro t ht
      have ht' : t ≠ 0 := ht
      have hn := pow_ne_zero (m + 1) ht'
      exact mul_pos (pow_pos (norm_pos_iff.mpr hn) 2) (fs_pos _ _ _ hn)
  simpa only [sqNorm, norm_one, one_pow, one_div, Function.comp_def, d] using
    tendsto_inv_nhdsGT_zero.comp hd

-- 在复平面的单位圆盘上，以 1 / ‖t‖ 控制 |log ‖t‖|。
private theorem log_integrable :
    IntegrableOn (fun t : ℂ => Real.log ‖t‖) (Metric.ball 0 1) volume := by
  refine integrableOn_ball_of_norm_le_rpow (C := 1) (α := 1) ?_ ?_ ?_ ?_
  · simp [Complex.finrank_real_complex]
  · norm_num [Complex.finrank_real_complex]
  · filter_upwards [ae_restrict_mem measurableSet_ball] with t ht
    have hn := (mem_ball_zero_iff.mp ht).le
    rw [Real.norm_eq_abs, abs_of_nonpos (Real.log_nonpos (norm_nonneg t) hn),
      one_mul, Real.rpow_neg_one, neg_le]
    exact Real.neg_inv_le_log (norm_nonneg t)
  · exact measurable_norm.log.aestronglyMeasurable

private theorem weight_integrable {m : ℕ} (hm : 2 ≤ m) :
    IntegrableOn (fun t : ℂ => Real.log (sqNorm (t ^ m) (t ^ (m + 1)) 1 1))
      (Metric.ball 0 1) volume := by
  let s := fun t : ℂ => fsSum (t ^ m) (t ^ (m + 1)) 1
  have hs : ∀ t, 0 < s t := by
    intro t
    simp only [s, fsSum, norm_one]
    positivity
  have hc : Continuous s := by unfold s fsSum; fun_prop
  have hi : IntegrableOn (fun t => Real.log (s t)) (Metric.ball 0 1) volume :=
    ((hc.log (fun t => (hs t).ne')).continuousOn.integrableOn_compact
      (isCompact_closedBall 0 1)).mono_set Metric.ball_subset_closedBall
  have hl : IntegrableOn (fun t : ℂ => 2 * (↑(m + 1) : ℝ) * Real.log ‖t‖)
      (Metric.ball 0 1) volume := log_integrable.integrable.const_mul _
  refine (hl.add hi).neg.congr_fun ?_ measurableSet_ball
  intro t _
  by_cases ht : t = 0
  · simp [ht, sqNorm, s, fsSum, zero_pow (show m ≠ 0 by omega)]
  · simp only [Pi.neg_apply, Pi.add_apply, sqNorm, norm_one, one_pow, one_div, Real.log_inv]
    have hn := norm_ne_zero_iff.mpr (pow_ne_zero (m + 1) ht)
    rw [Real.log_mul (pow_ne_zero 2 hn) (hs t).ne', Real.log_pow, norm_pow, Real.log_pow]
    simp only [s, Nat.cast_ofNat, mul_assoc]

end OMA.S_mo_268081

open OMA.S_mo_268081

theorem OMA.solution : type_of% @OMA.S_mo_268081.main := by
  intro m hm
  refine ⟨parametrization hm, nonnormal hm, fun _ _ _ h => regular_iff hm h,
    change_lift, ?_, blowup m, weight_integrable hm⟩
  intro x y z v p hx hy hz hv hr hvp
  exact curvature hx hy hz hv ((regular_iff hm hr.1).mp hr) hvp
