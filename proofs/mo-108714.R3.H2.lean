-- Credit: @GusEllerm
import OMAReductions.R_mo_108714_R3
import Mathlib

open OMA.S_mo_108714 OMA.R_mo_108714_R3
open Set Filter Topology Metric MeasureTheory
open scoped BigOperators Matrix

namespace OMA.P_mo_108714_R3_H2

/-! ### Part 1: Hyperbolic distance identities and integrability of exponential kernels -/

private lemma coshDistance_sub_one_eq {n : ℕ} (x y : Euclidean n) :
    2 * (coshDistance x y - 1) =
      ‖x - y‖ ^ 2 - (Real.sqrt (1 + ‖x‖ ^ 2) - Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 := by
  have hx : Real.sqrt (1 + ‖x‖ ^ 2) ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hy : Real.sqrt (1 + ‖y‖ ^ 2) ^ 2 = 1 + ‖y‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hnorm : ‖x - y‖ ^ 2 = ‖x‖ ^ 2 - 2 * inner ℝ x y + ‖y‖ ^ 2 := by
    rw [norm_sub_sq_real]
  dsimp [coshDistance]
  nlinarith

private lemma one_le_coshDistance {n : ℕ} (x y : Euclidean n) : 1 ≤ coshDistance x y := by
  have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have h1 : 0 ≤ Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) := by positivity
  have hsq : (1 + ‖x‖ * ‖y‖) ^ 2 ≤
      (Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith [sq_nonneg (‖x‖ - ‖y‖)]
  have h2 : 1 + ‖x‖ * ‖y‖ ≤ Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖y‖ ^ 2) := by
    nlinarith [norm_nonneg x, norm_nonneg y]
  dsimp [coshDistance]
  linarith

private lemma coshDistance_ge_mul_sqrt {n : ℕ} (x y : Euclidean n) :
    (Real.sqrt (1 + ‖x‖ ^ 2) - ‖x‖) * Real.sqrt (1 + ‖y‖ ^ 2) ≤ coshDistance x y := by
  have hcs : inner ℝ x y ≤ ‖x‖ * ‖y‖ := real_inner_le_norm x y
  have hy : ‖y‖ ≤ Real.sqrt (1 + ‖y‖ ^ 2) := by
    calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
      _ ≤ Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hmul : ‖x‖ * ‖y‖ ≤ ‖x‖ * Real.sqrt (1 + ‖y‖ ^ 2) :=
    mul_le_mul_of_nonneg_left hy (norm_nonneg x)
  dsimp [coshDistance]
  linarith

private lemma sqrt_one_add_sq_sub_pos (r : ℝ) (hr : 0 ≤ r) :
    0 < Real.sqrt (1 + r ^ 2) - r := by
  have hsq : r ^ 2 < 1 + r ^ 2 := by linarith
  have hlt : r < Real.sqrt (1 + r ^ 2) := by
    calc r = Real.sqrt (r ^ 2) := (Real.sqrt_sq hr).symm
      _ < Real.sqrt (1 + r ^ 2) := Real.sqrt_lt_sqrt (sq_nonneg r) hsq
  linarith

private lemma integrable_exp_neg_mul_abs_real {β : ℝ} (hβ : 0 < β) :
    Integrable (fun t : ℝ => Real.exp (-β * |t|)) volume := by
  have h1 : IntegrableOn (fun t : ℝ => Real.exp (-β * |t|)) (Set.Iic 0) volume := by
    have heq : EqOn (fun t : ℝ => Real.exp (-β * |t|)) (fun t : ℝ => Real.exp (β * t)) (Set.Iic 0) := by
      intro t ht
      dsimp only
      rw [abs_of_nonpos (Set.mem_Iic.mp ht)]
      ring_nf
    exact (integrableOn_exp_mul_Iic hβ 0).congr_fun heq.symm measurableSet_Iic
  have h2 : IntegrableOn (fun t : ℝ => Real.exp (-β * |t|)) (Set.Ioi 0) volume := by
    have heq : EqOn (fun t : ℝ => Real.exp (-β * |t|)) (fun t : ℝ => Real.exp ((-β) * t)) (Set.Ioi 0) := by
      intro t ht
      dsimp only
      rw [abs_of_pos (Set.mem_Ioi.mp ht)]
    exact (integrableOn_exp_mul_Ioi (by linarith : -β < 0) 0).congr_fun heq.symm measurableSet_Ioi
  rw [← integrableOn_univ, ← Set.Iic_union_Ioi (a := (0 : ℝ))]
  exact h1.union h2

private lemma integrable_exp_neg_mul_sqrt {n : ℕ} {α : ℝ} (hα : 0 < α) :
    Integrable (fun y : Euclidean n => Real.exp (-α * Real.sqrt (1 + ‖y‖ ^ 2))) volume := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · have _ : Finite (Euclidean 0) := Finite.of_fintype _
    exact Integrable.of_finite
  · let β : ℝ := α / Real.sqrt (n : ℝ)
    have hβ : 0 < β := div_pos hα (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn))
    have hprod_pi : Integrable (fun y : Fin n → ℝ => ∏ i : Fin n, Real.exp (-β * |y i|)) volume :=
      MeasureTheory.Integrable.fintype_prod
        (f := fun (_ : Fin n) (t : ℝ) => Real.exp (-β * |t|))
        (fun _ => integrable_exp_neg_mul_abs_real hβ)
    have hmp := PiLp.volume_preserving_ofLp (Fin n)
    have hprod : Integrable (fun y : Euclidean n => ∏ i : Fin n, Real.exp (-β * |y i|)) volume := by
      have hcont : Continuous (fun y : Euclidean n => ∏ i : Fin n, Real.exp (-β * |y i|)) :=
        continuous_finsetProd _ fun i _ =>
          Real.continuous_exp.comp (continuous_const.mul (continuous_abs.comp (PiLp.continuous_apply 2 _ i)))
      refine ⟨hcont.aestronglyMeasurable, ?_⟩
      rw [HasFiniteIntegral]
      have hlin := hmp.lintegral_comp_emb
        (MeasurableEquiv.toLp 2 (Fin n → ℝ)).symm.measurableEmbedding
        (fun y : Fin n → ℝ => ‖∏ i : Fin n, Real.exp (-β * |y i|)‖ₑ)
      exact hlin.trans_lt hprod_pi.hasFiniteIntegral
    refine hprod.mono' (by fun_prop) (ae_of_all _ fun y => ?_)
    rw [Real.norm_of_nonneg (Real.exp_nonneg _), ← Real.exp_sum]
    apply Real.exp_le_exp.mpr
    have hsum_abs : ∑ i : Fin n, |y i| ≤ Real.sqrt (n : ℝ) * ‖y‖ := by
      have hcs : (∑ i : Fin n, |y i| * (1 : ℝ)) ^ 2 ≤
          (∑ i : Fin n, |y i| ^ 2) * (∑ _i : Fin n, (1 : ℝ) ^ 2) :=
        Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => |y i|) (fun _ => (1 : ℝ))
      simp only [mul_one, sq_abs, one_pow, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul] at hcs
      have hnorm_sq : ∑ i : Fin n, (y i) ^ 2 = ‖y‖ ^ 2 := by
        rw [EuclideanSpace.norm_sq_eq]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Real.norm_eq_abs, sq_abs]
      rw [hnorm_sq] at hcs
      have hsq : (∑ i : Fin n, |y i|) ^ 2 ≤ (Real.sqrt (n : ℝ) * ‖y‖) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (Nat.cast_nonneg n)]
        linarith
      have hnn1 : 0 ≤ ∑ i : Fin n, |y i| := Finset.sum_nonneg fun i _ => abs_nonneg _
      have hnn2 : 0 ≤ Real.sqrt (n : ℝ) * ‖y‖ := by positivity
      nlinarith
    have hy_le : ‖y‖ ≤ Real.sqrt (1 + ‖y‖ ^ 2) := by
      calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
        _ ≤ Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
    have h1 : ∑ i : Fin n, (-β * |y i|) = -β * ∑ i : Fin n, |y i| := by
      rw [← Finset.mul_sum]
    rw [h1]
    have hβ_mul : β * (Real.sqrt (n : ℝ) * ‖y‖) = α * ‖y‖ := by
      dsimp [β]
      have hne : Real.sqrt (n : ℝ) ≠ 0 := (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hn)).ne'
      field_simp [hne]
    have h2 : β * ∑ i : Fin n, |y i| ≤ α * ‖y‖ := by
      calc β * ∑ i : Fin n, |y i| ≤ β * (Real.sqrt (n : ℝ) * ‖y‖) :=
            mul_le_mul_of_nonneg_left hsum_abs hβ.le
        _ = α * ‖y‖ := hβ_mul
    nlinarith [mul_le_mul_of_nonneg_left hy_le hα.le]

private lemma integrable_pow_mul_exp_neg_mul_sqrt {n : ℕ} {α : ℝ} (hα : 0 < α) (k : ℕ) :
    Integrable (fun y : Euclidean n =>
      Real.sqrt (1 + ‖y‖ ^ 2) ^ k * Real.exp (-α * Real.sqrt (1 + ‖y‖ ^ 2))) volume := by
  have hint := integrable_exp_neg_mul_sqrt (n := n) (α := α / 2) (half_pos hα)
  let C : ℝ := ((k.factorial : ℝ) / (α / 2) ^ k)
  refine (hint.const_mul C).mono' (by fun_prop) (ae_of_all _ fun y => ?_)
  set s := Real.sqrt (1 + ‖y‖ ^ 2)
  have hs : 0 ≤ s := Real.sqrt_nonneg _
  rw [Real.norm_of_nonneg (by positivity)]
  have hexp_ge : ((α / 2 * s) ^ k) / (k.factorial : ℝ) ≤ Real.exp (α / 2 * s) :=
    Real.pow_div_factorial_le_exp (α / 2 * s) (by positivity) k
  have hpow_le : s ^ k ≤ C * Real.exp (α / 2 * s) := by
    dsimp [C]
    rw [mul_pow] at hexp_ge
    have hpos1 : (0 : ℝ) < (α / 2) ^ k := pow_pos (half_pos hα) k
    have hpos2 : (0 : ℝ) < (k.factorial : ℝ) := Nat.cast_pos.mpr (Nat.factorial_pos k)
    have hmul : (α / 2) ^ k * s ^ k ≤ (k.factorial : ℝ) * Real.exp (α / 2 * s) := by
      rwa [div_le_iff₀ hpos2, mul_comm (Real.exp _)] at hexp_ge
    rw [div_mul_eq_mul_div, le_div_iff₀ hpos1, mul_comm (s ^ k)]
    exact hmul
  calc s ^ k * Real.exp (-α * s)
      ≤ (C * Real.exp (α / 2 * s)) * Real.exp (-α * s) :=
        mul_le_mul_of_nonneg_right hpow_le (Real.exp_nonneg _)
    _ = C * (Real.exp (α / 2 * s) * Real.exp (-α * s)) := mul_assoc _ _ _
    _ = C * Real.exp (-(α / 2) * s) := by rw [← Real.exp_add]; ring_nf

/-! ### Part 2: Hyperbolic metric preservation, Jacobian determinant, and measure invariance -/

private lemma tendsto_coshDistance_div_sq {n : ℕ} {c : ℝ → Euclidean n} {a w : Euclidean n}
    (hc0 : c 0 = a) (hcd : HasDerivAt c w 0) :
    Tendsto (fun t : ℝ => 2 * (coshDistance a (c t) - 1) / t ^ 2) (𝓝[≠] 0)
      (𝓝 (‖w‖ ^ 2 - (inner ℝ a w) ^ 2 / (1 + ‖a‖ ^ 2))) := by
  -- Difference quotient for `c`
  have hc_slope : Tendsto (fun t : ℝ => t⁻¹ • (c t - a)) (𝓝[≠] 0) (𝓝 w) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hcd
    refine h.congr fun t => ?_
    simp [slope_def_module, hc0]
  have hnorm_lim : Tendsto (fun t : ℝ => ‖t⁻¹ • (c t - a)‖ ^ 2) (𝓝[≠] 0) (𝓝 (‖w‖ ^ 2)) :=
    ((continuous_norm.pow 2).continuousAt.tendsto).comp hc_slope
  -- Derivative of `t ↦ √(1 + ‖c t‖²)` at `0`
  have hsq_deriv : HasDerivAt (fun t : ℝ => 1 + ‖c t‖ ^ 2) (2 * inner ℝ a w) 0 := by
    have h1 : HasDerivAt (fun t : ℝ => ‖c t‖ ^ 2) (2 * inner ℝ (c 0) w) 0 := by
      have hinner : HasDerivAt (fun t : ℝ => inner ℝ (c t) (c t))
          (inner ℝ (c 0) w + inner ℝ w (c 0)) 0 := hcd.inner ℝ hcd
      have heq : (fun t : ℝ => ‖c t‖ ^ 2) = fun t => inner ℝ (c t) (c t) :=
        funext fun t => (real_inner_self_eq_norm_sq (c t)).symm
      rw [heq, two_mul]
      simpa [real_inner_comm w (c 0)] using hinner
    rw [hc0] at h1
    simpa using (hasDerivAt_const (0 : ℝ) (1 : ℝ)).fun_add h1
  have hsqrt_deriv : HasDerivAt (fun t : ℝ => Real.sqrt (1 + ‖c t‖ ^ 2))
      (inner ℝ a w / Real.sqrt (1 + ‖a‖ ^ 2)) 0 := by
    have hpos : 1 + ‖c 0‖ ^ 2 ≠ 0 := by positivity
    have h := hsq_deriv.sqrt hpos
    rw [hc0] at h
    convert h using 1
    field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < 1 + ‖a‖ ^ 2)).ne']
  have hsqrt_slope : Tendsto
      (fun t : ℝ => (Real.sqrt (1 + ‖c t‖ ^ 2) - Real.sqrt (1 + ‖a‖ ^ 2)) / t)
      (𝓝[≠] 0) (𝓝 (inner ℝ a w / Real.sqrt (1 + ‖a‖ ^ 2))) := by
    have h := hasDerivAt_iff_tendsto_slope.mp hsqrt_deriv
    refine h.congr fun t => ?_
    simp [slope_def_field, hc0]
  have hsqrt_sq_lim : Tendsto
      (fun t : ℝ => ((Real.sqrt (1 + ‖c t‖ ^ 2) - Real.sqrt (1 + ‖a‖ ^ 2)) / t) ^ 2)
      (𝓝[≠] 0) (𝓝 ((inner ℝ a w) ^ 2 / (1 + ‖a‖ ^ 2))) := by
    have h := ((continuous_pow 2 : Continuous fun s : ℝ => s ^ 2).continuousAt.tendsto).comp
      hsqrt_slope
    rw [div_pow, Real.sq_sqrt (by positivity)] at h
    exact h
  have hsub := hnorm_lim.sub hsqrt_sq_lim
  refine hsub.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t (ht : t ≠ 0)
  rw [coshDistance_sub_one_eq, norm_smul, norm_inv, Real.norm_eq_abs,
    mul_pow, inv_pow, sq_abs, norm_sub_rev a (c t)]
  have h1 : (Real.sqrt (1 + ‖a‖ ^ 2) - Real.sqrt (1 + ‖c t‖ ^ 2)) ^ 2 =
      (Real.sqrt (1 + ‖c t‖ ^ 2) - Real.sqrt (1 + ‖a‖ ^ 2)) ^ 2 := by ring
  rw [h1]
  field_simp [ht]

private lemma isometry_metric_preserve {n : ℕ} {g : Euclidean n → Euclidean n}
    (hg_diff : Differentiable ℝ g)
    (hg_iso : ∀ u v, coshDistance (g u) (g v) = coshDistance u v)
    (y v : Euclidean n) :
    ‖fderiv ℝ g y v‖ ^ 2 - (inner ℝ (g y) (fderiv ℝ g y v)) ^ 2 / (1 + ‖g y‖ ^ 2) =
      ‖v‖ ^ 2 - (inner ℝ y v) ^ 2 / (1 + ‖y‖ ^ 2) := by
  have hc1 : HasDerivAt (fun t : ℝ => y + t • v) v 0 := by
    have h := (hasDerivAt_id (0 : ℝ)).smul_const v
    simpa using (hasDerivAt_const (0 : ℝ) y).fun_add h
  have hc2 : HasDerivAt (fun t : ℝ => g (y + t • v)) (fderiv ℝ g y v) 0 := by
    have hd : HasFDerivAt g (fderiv ℝ g y) (y + (0 : ℝ) • v) := by
      rw [zero_smul, add_zero]
      exact (hg_diff y).hasFDerivAt
    exact hd.comp_hasDerivAt (0 : ℝ) hc1
  have ht1 := tendsto_coshDistance_div_sq (a := y) (w := v) (by simp) hc1
  have ht2 := tendsto_coshDistance_div_sq (a := g y) (w := fderiv ℝ g y v) (by simp) hc2
  have heq : (fun t : ℝ => 2 * (coshDistance (g y) (g (y + t • v)) - 1) / t ^ 2) =
      (fun t : ℝ => 2 * (coshDistance y (y + t • v) - 1) / t ^ 2) := by
    ext t; rw [hg_iso]
  rw [heq] at ht2
  exact tendsto_nhds_unique ht2 ht1

private lemma isometry_norm_fderiv_le {n : ℕ} {g : Euclidean n → Euclidean n}
    (hg_diff : Differentiable ℝ g)
    (hg_iso : ∀ u v, coshDistance (g u) (g v) = coshDistance u v)
    (y : Euclidean n) :
    ‖fderiv ℝ g y‖ ≤ Real.sqrt (1 + ‖g y‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (Real.sqrt_nonneg _) fun v => ?_
  have hmet := isometry_metric_preserve hg_diff hg_iso y v
  set w := fderiv ℝ g y v
  have hcs : (inner ℝ (g y) w) ^ 2 ≤ ‖g y‖ ^ 2 * ‖w‖ ^ 2 := by
    have h := abs_real_inner_le_norm (g y) w
    have hsq : |inner ℝ (g y) w| ^ 2 ≤ (‖g y‖ * ‖w‖) ^ 2 :=
      pow_le_pow_left₀ (abs_nonneg _) h 2
    rw [sq_abs, mul_pow] at hsq
    exact hsq
  have hden : 0 < 1 + ‖g y‖ ^ 2 := by positivity
  have hlow : ‖w‖ ^ 2 / (1 + ‖g y‖ ^ 2) ≤
      ‖w‖ ^ 2 - (inner ℝ (g y) w) ^ 2 / (1 + ‖g y‖ ^ 2) := by
    have hdiv : (inner ℝ (g y) w) ^ 2 / (1 + ‖g y‖ ^ 2) ≤
        ‖g y‖ ^ 2 * ‖w‖ ^ 2 / (1 + ‖g y‖ ^ 2) :=
      div_le_div_of_nonneg_right hcs hden.le
    have hid : ‖w‖ ^ 2 - ‖g y‖ ^ 2 * ‖w‖ ^ 2 / (1 + ‖g y‖ ^ 2) = ‖w‖ ^ 2 / (1 + ‖g y‖ ^ 2) := by
      field_simp [hden.ne']
      ring
    linarith
  have hup : ‖v‖ ^ 2 - (inner ℝ y v) ^ 2 / (1 + ‖y‖ ^ 2) ≤ ‖v‖ ^ 2 := by
    have hnn : 0 ≤ (inner ℝ y v) ^ 2 / (1 + ‖y‖ ^ 2) := by positivity
    linarith
  have hsq_le : ‖w‖ ^ 2 ≤ (1 + ‖g y‖ ^ 2) * ‖v‖ ^ 2 := by
    have hle : ‖w‖ ^ 2 / (1 + ‖g y‖ ^ 2) ≤ ‖v‖ ^ 2 := by linarith
    rwa [div_le_iff₀ hden, mul_comm] at hle
  have hsq2 : ‖w‖ ^ 2 ≤ (Real.sqrt (1 + ‖g y‖ ^ 2) * ‖v‖) ^ 2 := by
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    exact hsq_le
  have hnn : 0 ≤ Real.sqrt (1 + ‖g y‖ ^ 2) * ‖v‖ := by positivity
  nlinarith [norm_nonneg w, hnn]

private noncomputable def hypMetricMat {n : ℕ} (y : Euclidean n) : Matrix (Fin n) (Fin n) ℝ :=
  1 - Matrix.of fun i j => (1 + ‖y‖ ^ 2)⁻¹ * y i * y j

private lemma det_hypMetricMat {n : ℕ} (y : Euclidean n) :
    (hypMetricMat y).det = (1 + ‖y‖ ^ 2)⁻¹ := by
  let u : Matrix (Fin n) (Fin 1) ℝ := Matrix.of fun i _ => -((1 + ‖y‖ ^ 2)⁻¹ * y i)
  let v : Matrix (Fin 1) (Fin n) ℝ := Matrix.of fun _ j => y j
  have hmat : hypMetricMat y = 1 + u * v := by
    ext i j
    simp only [hypMetricMat, u, v, Matrix.sub_apply, Matrix.add_apply, Matrix.mul_apply,
      Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton, Matrix.of_apply]
    ring
  rw [hmat, Matrix.det_one_add_mul_comm, Matrix.det_unique]
  simp only [Matrix.add_apply, Matrix.one_apply_eq, Matrix.mul_apply, u, v, Matrix.of_apply]
  have hsum : ∑ k : Fin n, y k * -((1 + ‖y‖ ^ 2)⁻¹ * y k) = -((1 + ‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2) := by
    have hnorm_sq : ∑ k : Fin n, y k * y k = ‖y‖ ^ 2 := by
      rw [EuclideanSpace.norm_sq_eq]
      refine Finset.sum_congr rfl fun k _ => ?_
      rw [Real.norm_eq_abs, sq_abs, sq]
    calc ∑ k : Fin n, y k * -((1 + ‖y‖ ^ 2)⁻¹ * y k)
        = -((1 + ‖y‖ ^ 2)⁻¹ * ∑ k : Fin n, y k * y k) := by
          rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
          refine Finset.sum_congr rfl fun k _ => by ring
      _ = -((1 + ‖y‖ ^ 2)⁻¹ * ‖y‖ ^ 2) := by rw [hnorm_sq]
  rw [hsum]
  have hne : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
  field_simp [hne]
  ring

private lemma isometry_abs_det_fderiv {n : ℕ} {g : Euclidean n → Euclidean n}
    (hg_diff : Differentiable ℝ g)
    (hg_iso : ∀ u v, coshDistance (g u) (g v) = coshDistance u v)
    (y : Euclidean n) :
    |(fderiv ℝ g y).det| = Real.sqrt (1 + ‖g y‖ ^ 2) / Real.sqrt (1 + ‖y‖ ^ 2) := by
  let b := EuclideanSpace.basisFun (Fin n) ℝ
  let A : Matrix (Fin n) (Fin n) ℝ := LinearMap.toMatrix b.toBasis b.toBasis (fderiv ℝ g y).toLinearMap
  have hpolar : ∀ u v : Euclidean n,
      inner ℝ (fderiv ℝ g y u) (fderiv ℝ g y v) -
        inner ℝ (g y) (fderiv ℝ g y u) * inner ℝ (g y) (fderiv ℝ g y v) / (1 + ‖g y‖ ^ 2) =
      inner ℝ u v - inner ℝ y u * inner ℝ y v / (1 + ‖y‖ ^ 2) := by
    intro u v
    have h1 := isometry_metric_preserve hg_diff hg_iso y (u + v)
    have h2 := isometry_metric_preserve hg_diff hg_iso y u
    have h3 := isometry_metric_preserve hg_diff hg_iso y v
    simp only [map_add, norm_add_sq_real, inner_add_right] at h1
    linear_combination (h1 - h2 - h3) / 2
  have hA_entry : ∀ i j : Fin n, A i j = (fderiv ℝ g y (b j)) i := by
    intro i j
    simp [A, b, LinearMap.toMatrix_apply, EuclideanSpace.basisFun_repr]
  have hmat_eq : Aᵀ * hypMetricMat (g y) * A = hypMetricMat y := by
    ext i j
    have hp := hpolar (b i) (b j)
    have hL : (Aᵀ * hypMetricMat (g y) * A) i j =
        inner ℝ (fderiv ℝ g y (b i)) (fderiv ℝ g y (b j)) -
          inner ℝ (g y) (fderiv ℝ g y (b i)) * inner ℝ (g y) (fderiv ℝ g y (b j)) /
            (1 + ‖g y‖ ^ 2) := by
      simp only [Matrix.mul_apply, Matrix.transpose_apply, hypMetricMat, Matrix.sub_apply,
        Matrix.one_apply, Matrix.of_apply, hA_entry]
      have h1 : ∑ k : Fin n, (∑ l : Fin n, (fderiv ℝ g y (b i)) l *
          ((if l = k then (1 : ℝ) else 0) - (1 + ‖g y‖ ^ 2)⁻¹ * g y l * g y k)) *
          (fderiv ℝ g y (b j)) k =
          (∑ k : Fin n, (fderiv ℝ g y (b i)) k * (fderiv ℝ g y (b j)) k) -
          (1 + ‖g y‖ ^ 2)⁻¹ *
            (∑ l : Fin n, g y l * (fderiv ℝ g y (b i)) l) *
            (∑ k : Fin n, g y k * (fderiv ℝ g y (b j)) k) := by
        simp only [mul_sub, Finset.sum_sub_distrib, mul_ite, mul_one, mul_zero,
          Finset.sum_ite_eq', Finset.mem_univ, ↓reduceIte, sub_mul]
        congr 1
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        rw [Finset.sum_mul]
        calc ∑ l : Fin n, (fderiv ℝ g y (b i)) l *
                ((1 + ‖g y‖ ^ 2)⁻¹ * g y l * g y k) * (fderiv ℝ g y (b j)) k
            = ∑ l : Fin n, ((1 + ‖g y‖ ^ 2)⁻¹ * (g y l * (fderiv ℝ g y (b i)) l)) *
                (g y k * (fderiv ℝ g y (b j)) k) :=
              Finset.sum_congr rfl fun l _ => by ring
          _ = (∑ l : Fin n, (1 + ‖g y‖ ^ 2)⁻¹ * (g y l * (fderiv ℝ g y (b i)) l)) *
                (g y k * (fderiv ℝ g y (b j)) k) := (Finset.sum_mul ..).symm
          _ = ((1 + ‖g y‖ ^ 2)⁻¹ * ∑ l : Fin n, g y l * (fderiv ℝ g y (b i)) l) *
                (g y k * (fderiv ℝ g y (b j)) k) := by rw [← Finset.mul_sum]
      rw [h1]
      have hin1 : inner ℝ (fderiv ℝ g y (b i)) (fderiv ℝ g y (b j)) =
          ∑ k : Fin n, (fderiv ℝ g y (b i)) k * (fderiv ℝ g y (b j)) k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
      have hin2 : inner ℝ (g y) (fderiv ℝ g y (b i)) =
          ∑ l : Fin n, g y l * (fderiv ℝ g y (b i)) l := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun l _ => by simp [mul_comm]
      have hin3 : inner ℝ (g y) (fderiv ℝ g y (b j)) =
          ∑ k : Fin n, g y k * (fderiv ℝ g y (b j)) k := by
        rw [EuclideanSpace.inner_eq_star_dotProduct, dotProduct]
        refine Finset.sum_congr rfl fun k _ => by simp [mul_comm]
      rw [hin1, hin2, hin3]
      ring
    have hR : hypMetricMat y i j =
        inner ℝ (b i) (b j) - inner ℝ y (b i) * inner ℝ y (b j) / (1 + ‖y‖ ^ 2) := by
      simp only [hypMetricMat, Matrix.sub_apply, Matrix.one_apply, Matrix.of_apply,
        b, EuclideanSpace.basisFun_apply, EuclideanSpace.inner_single_right,
        PiLp.single_apply, conj_trivial, one_mul]
      by_cases h : i = j
      · subst h; simp; ring
      · simp [h, Ne.symm h]; ring
    rw [hL, hR, hp]
  have hdet := congrArg Matrix.det hmat_eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, det_hypMetricMat, det_hypMetricMat] at hdet
  have hAdet : A.det = (fderiv ℝ g y).det := by
    dsimp [A]
    rw [LinearMap.det_toMatrix]
  rw [hAdet] at hdet
  have hsq : |(fderiv ℝ g y).det| ^ 2 = (1 + ‖g y‖ ^ 2) / (1 + ‖y‖ ^ 2) := by
    rw [sq_abs]
    have h1 : 1 + ‖g y‖ ^ 2 ≠ 0 := by positivity
    have h2 : 1 + ‖y‖ ^ 2 ≠ 0 := by positivity
    field_simp [h1, h2] at hdet ⊢
    linarith
  have hsq2 : |(fderiv ℝ g y).det| ^ 2 =
      (Real.sqrt (1 + ‖g y‖ ^ 2) / Real.sqrt (1 + ‖y‖ ^ 2)) ^ 2 := by
    rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), hsq]
  have hnn1 : 0 ≤ |(fderiv ℝ g y).det| := abs_nonneg _
  have hnn2 : 0 ≤ Real.sqrt (1 + ‖g y‖ ^ 2) / Real.sqrt (1 + ‖y‖ ^ 2) := by positivity
  nlinarith

private lemma integral_hyp_comp_isometry {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (g : Euclidean n ≃ₜ Euclidean n)
    (hg_diff : Differentiable ℝ g)
    (hg_iso : ∀ u v, coshDistance (g u) (g v) = coshDistance u v)
    (H : Euclidean n → E) :
    ∫ y : Euclidean n, (1 / Real.sqrt (1 + ‖y‖ ^ 2)) • H (g y) =
      ∫ z : Euclidean n, (1 / Real.sqrt (1 + ‖z‖ ^ 2)) • H z := by
  have hcov := MeasureTheory.integral_image_eq_integral_abs_det_fderiv_smul
    (μ := (volume : Measure (Euclidean n))) (s := Set.univ) MeasurableSet.univ
    (fun y _ => (hg_diff y).hasFDerivAt.hasFDerivWithinAt)
    g.injective.injOn (fun z => (1 / Real.sqrt (1 + ‖z‖ ^ 2)) • H z)
  rw [Set.image_univ, g.surjective.range_eq, Measure.restrict_univ] at hcov
  rw [hcov]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [isometry_abs_det_fderiv hg_diff hg_iso y, smul_smul]
  have hne : Real.sqrt (1 + ‖g y‖ ^ 2) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  congr 1
  field_simp [hne]

/-! ### Part 3: Explicit Lorentz boost `boost x w` -/

private noncomputable def boost {n : ℕ} (x w : Euclidean n) : Euclidean n :=
  w + (Real.sqrt (1 + ‖w‖ ^ 2) + inner ℝ x w / (1 + Real.sqrt (1 + ‖x‖ ^ 2))) • x

private lemma boost_zero_right {n : ℕ} (x : Euclidean n) : boost x 0 = x := by
  simp [boost]

private lemma boost_time {n : ℕ} (x w : Euclidean n) :
    Real.sqrt (1 + ‖boost x w‖ ^ 2) =
      Real.sqrt (1 + ‖x‖ ^ 2) * Real.sqrt (1 + ‖w‖ ^ 2) + inner ℝ x w := by
  set a := Real.sqrt (1 + ‖x‖ ^ 2)
  set b := Real.sqrt (1 + ‖w‖ ^ 2)
  set p := inner ℝ x w
  have ha2 : a ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have hb2 : b ^ 2 = 1 + ‖w‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ha1 : 1 + a ≠ 0 := by have := Real.sqrt_nonneg (1 + ‖x‖ ^ 2); linarith
  have habp_nn : 0 ≤ a * b + p := by
    have hcs : -p ≤ ‖x‖ * ‖w‖ := by
      have := real_inner_le_norm (-x) w
      simpa [inner_neg_left, norm_neg] using this
    have h1 : ‖x‖ ≤ a := by
      calc ‖x‖ = Real.sqrt (‖x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg x)).symm
        _ ≤ a := Real.sqrt_le_sqrt (by linarith)
    have h2 : ‖w‖ ≤ b := by
      calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
        _ ≤ b := Real.sqrt_le_sqrt (by linarith)
    nlinarith [norm_nonneg x, norm_nonneg w]
  have hnorm : 1 + ‖boost x w‖ ^ 2 = (a * b + p) ^ 2 := by
    dsimp [boost]
    rw [norm_add_sq_real, inner_smul_right, real_inner_comm x w, norm_smul, Real.norm_eq_abs,
      mul_pow, sq_abs]
    have hx : ‖x‖ ^ 2 = a ^ 2 - 1 := by linarith
    have hw : ‖w‖ ^ 2 = b ^ 2 - 1 := by linarith
    have : 1 + (‖w‖ ^ 2 + 2 * ((b + p / (1 + a)) * p) + (b + p / (1 + a)) ^ 2 * ‖x‖ ^ 2) =
      (a * b + p) ^ 2 := by
      rw [hx, hw]
      field_simp [ha1]
      ring
    simpa [a, b, p] using this
  rw [hnorm, Real.sqrt_sq habp_nn]

private lemma boost_isometry {n : ℕ} (x u v : Euclidean n) :
    coshDistance (boost x u) (boost x v) = coshDistance u v := by
  set a := Real.sqrt (1 + ‖x‖ ^ 2)
  set b1 := Real.sqrt (1 + ‖u‖ ^ 2)
  set b2 := Real.sqrt (1 + ‖v‖ ^ 2)
  set p1 := inner ℝ x u
  set p2 := inner ℝ x v
  have ha2 : a ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ha1 : 1 + a ≠ 0 := by have := Real.sqrt_nonneg (1 + ‖x‖ ^ 2); linarith
  have hx : ‖x‖ ^ 2 = a ^ 2 - 1 := by linarith
  dsimp [coshDistance]
  rw [boost_time x u, boost_time x v]
  dsimp [boost]
  simp only [inner_add_left, inner_add_right, inner_smul_left, inner_smul_right,
    conj_trivial, real_inner_self_eq_norm_sq, real_inner_comm x u]
  have : (a * b1 + p1) * (a * b2 + p2) -
      (inner ℝ u v + (b1 + p1 / (1 + a)) * p2 +
        (b2 + p2 / (1 + a)) * (p1 + (b1 + p1 / (1 + a)) * ‖x‖ ^ 2)) =
    b1 * b2 - inner ℝ u v := by
    rw [hx]
    field_simp [ha1]
    ring
  simpa [a, b1, b2, p1, p2] using this

private lemma boost_neg_left_cancel {n : ℕ} (x w : Euclidean n) :
    boost (-x) (boost x w) = w := by
  set a := Real.sqrt (1 + ‖x‖ ^ 2)
  set b := Real.sqrt (1 + ‖w‖ ^ 2)
  set p := inner ℝ x w
  have ha2 : a ^ 2 = 1 + ‖x‖ ^ 2 := Real.sq_sqrt (by positivity)
  have ha1 : 1 + a ≠ 0 := by have := Real.sqrt_nonneg (1 + ‖x‖ ^ 2); linarith
  have hx : ‖x‖ ^ 2 = a ^ 2 - 1 := by linarith
  have htime := boost_time x w
  have hinner : inner ℝ (-x) (boost x w) = -(a * p + b * ‖x‖ ^ 2) := by
    dsimp [boost]
    rw [inner_neg_left, inner_add_right, inner_smul_right, real_inner_self_eq_norm_sq]
    have : -(p + (b + p / (1 + a)) * ‖x‖ ^ 2) = -(a * p + b * ‖x‖ ^ 2) := by
      rw [hx]
      field_simp [ha1]
      ring
    simpa [a, b, p] using this
  have hcoeff : (Real.sqrt (1 + ‖boost x w‖ ^ 2) +
      inner ℝ (-x) (boost x w) / (1 + Real.sqrt (1 + ‖-x‖ ^ 2))) =
      b + p / (1 + a) := by
    rw [htime, hinner, norm_neg]
    have : (a * b + p) + -(a * p + b * ‖x‖ ^ 2) / (1 + a) = b + p / (1 + a) := by
      rw [hx]
      field_simp [ha1]
      ring
    simpa [a, b, p] using this
  dsimp [boost] at hcoeff ⊢
  rw [hcoeff, smul_neg, add_assoc, add_neg_cancel, add_zero]

private noncomputable def boostHomeomorph {n : ℕ} (x : Euclidean n) :
    Euclidean n ≃ₜ Euclidean n where
  toFun := boost x
  invFun := boost (-x)
  left_inv := boost_neg_left_cancel x
  right_inv := fun w => by simpa [neg_neg] using boost_neg_left_cancel (-x) w
  continuous_toFun := by unfold boost; fun_prop (disch := positivity)
  continuous_invFun := by unfold boost; fun_prop (disch := positivity)

private lemma contDiff_boost_uncurry {n : ℕ} :
    ContDiff ℝ ⊤ (fun p : Euclidean n × Euclidean n => boost p.1 p.2) := by
  unfold boost
  have h1 : ContDiff ℝ ⊤ (fun p : Euclidean n × Euclidean n => Real.sqrt (1 + ‖p.2‖ ^ 2)) :=
    (contDiff_const.add (ContDiff.norm_sq ℝ contDiff_snd)).sqrt (fun _ => by positivity)
  have h2 : ContDiff ℝ ⊤ (fun p : Euclidean n × Euclidean n => inner ℝ p.1 p.2) :=
    ContDiff.inner ℝ contDiff_fst contDiff_snd
  have h3 : ContDiff ℝ ⊤ (fun p : Euclidean n × Euclidean n => 1 + Real.sqrt (1 + ‖p.1‖ ^ 2)) :=
    contDiff_const.add ((contDiff_const.add (ContDiff.norm_sq ℝ contDiff_fst)).sqrt
      (fun _ => by positivity))
  exact contDiff_snd.add ((h1.add (h2.div h3 (fun p => by
    have := Real.sqrt_nonneg (1 + ‖p.1‖ ^ 2); linarith))).smul contDiff_fst)

private lemma differentiable_boost_right {n : ℕ} (x : Euclidean n) :
    Differentiable ℝ (boost x) :=
  (contDiff_boost_uncurry.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)

private lemma fderiv_boost_left_zero {n : ℕ} (x : Euclidean n) :
    fderiv ℝ (fun z : Euclidean n => boost z 0) x = ContinuousLinearMap.id ℝ (Euclidean n) := by
  have heq : (fun z : Euclidean n => boost z 0) = id := funext boost_zero_right
  rw [heq, fderiv_id]

private lemma norm_fderiv_boost_left_le {n : ℕ} {R : ℝ} (hR : 0 ≤ R) :
    ∃ C : ℝ, 0 < C ∧ ∀ x w : Euclidean n, ‖x‖ ≤ R →
      ‖fderiv ℝ (fun z => boost z w) x‖ ≤ C * Real.sqrt (1 + ‖w‖ ^ 2) := by
  -- Express `boost z w = w + √(1+‖w‖²) • z + inner ℝ z w • ((1 + √(1+‖z‖²))⁻¹ • z)`
  let ψ : Euclidean n → Euclidean n := fun z => (1 + Real.sqrt (1 + ‖z‖ ^ 2))⁻¹ • z
  have hψ_smooth : ContDiff ℝ ⊤ ψ := by
    have hd : ContDiff ℝ ⊤ (fun z : Euclidean n => 1 + Real.sqrt (1 + ‖z‖ ^ 2)) :=
      contDiff_const.add ((contDiff_const.add (ContDiff.norm_sq ℝ contDiff_id)).sqrt
        (fun _ => by positivity))
    exact (hd.inv (fun z => by have := Real.sqrt_nonneg (1 + ‖z‖ ^ 2); linarith)).smul contDiff_id
  have hψ_bound : ∃ M1 : ℝ, 0 ≤ M1 ∧ ∀ x : Euclidean n, ‖x‖ ≤ R →
      ‖ψ x‖ ≤ M1 ∧ ‖fderiv ℝ ψ x‖ ≤ M1 := by
    have hK : IsCompact (closedBall (0 : Euclidean n) R) := isCompact_closedBall 0 R
    obtain ⟨M1a, hM1a⟩ := hK.exists_bound_of_continuousOn hψ_smooth.continuous.continuousOn
    obtain ⟨M1b, hM1b⟩ := hK.exists_bound_of_continuousOn
      (hψ_smooth.continuous_fderiv (by simp)).continuousOn
    refine ⟨max (max M1a M1b) 0, le_max_right _ _, fun x hx => ?_⟩
    have hx' : x ∈ closedBall (0 : Euclidean n) R := by simpa [mem_closedBall_zero_iff] using hx
    exact ⟨(hM1a x hx').trans ((le_max_left _ _).trans (le_max_left _ _)),
      (hM1b x hx').trans ((le_max_right _ _).trans (le_max_left _ _))⟩
  obtain ⟨M1, hM1_nn, hM1⟩ := hψ_bound
  refine ⟨1 + M1 + R * M1, by positivity, fun x w hx => ?_⟩
  have h1 : HasFDerivAt (fun z : Euclidean n => w + Real.sqrt (1 + ‖w‖ ^ 2) • z)
      (Real.sqrt (1 + ‖w‖ ^ 2) • ContinuousLinearMap.id ℝ (Euclidean n)) x := by
    have hsm := (hasFDerivAt_id (𝕜 := ℝ) x).const_smul (Real.sqrt (1 + ‖w‖ ^ 2))
    simpa using (hasFDerivAt_const w x).fun_add hsm
  have h2 : HasFDerivAt (fun z : Euclidean n => inner ℝ z w • ψ z)
      (inner ℝ x w • fderiv ℝ ψ x + (innerSL ℝ w).smulRight (ψ x)) x := by
    have hin : HasFDerivAt (fun z : Euclidean n => inner ℝ z w) (innerSL ℝ w) x := by
      have : (fun z : Euclidean n => inner ℝ z w) = fun z => innerSL ℝ w z :=
        funext fun z => by simp [innerSL_apply_apply, real_inner_comm]
      rw [this]
      exact (innerSL ℝ w).hasFDerivAt
    exact hin.smul (hψ_smooth.differentiable (by simp) x).hasFDerivAt
  have heq : (fun z : Euclidean n => boost z w) =
      fun z => (w + Real.sqrt (1 + ‖w‖ ^ 2) • z) + inner ℝ z w • ψ z :=
    funext fun z => by
      dsimp [boost, ψ]
      rw [add_smul, smul_smul, div_eq_mul_inv, add_assoc]
  rw [heq, (h1.fun_add h2).fderiv]
  have hw_le : ‖w‖ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := by
    calc ‖w‖ = Real.sqrt (‖w‖ ^ 2) := (Real.sqrt_sq (norm_nonneg w)).symm
      _ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have hcs : |inner ℝ x w| ≤ R * Real.sqrt (1 + ‖w‖ ^ 2) := by
    calc |inner ℝ x w| ≤ ‖x‖ * ‖w‖ := abs_real_inner_le_norm x w
      _ ≤ R * Real.sqrt (1 + ‖w‖ ^ 2) := mul_le_mul hx hw_le (norm_nonneg w) hR
  have hn1 : ‖Real.sqrt (1 + ‖w‖ ^ 2) • ContinuousLinearMap.id ℝ (Euclidean n)‖ ≤
      1 * Real.sqrt (1 + ‖w‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (Real.sqrt_nonneg _)]
    have hid : ‖ContinuousLinearMap.id ℝ (Euclidean n)‖ ≤ 1 := ContinuousLinearMap.norm_id_le
    nlinarith [Real.sqrt_nonneg (1 + ‖w‖ ^ 2)]
  have hn2 : ‖inner ℝ x w • fderiv ℝ ψ x‖ ≤ R * M1 * Real.sqrt (1 + ‖w‖ ^ 2) := by
    rw [norm_smul, Real.norm_eq_abs]
    have hle := mul_le_mul hcs (hM1 x hx).2 (norm_nonneg _) (by positivity)
    linarith
  have hn3 : ‖(innerSL ℝ w).smulRight (ψ x)‖ ≤ M1 * Real.sqrt (1 + ‖w‖ ^ 2) := by
    rw [ContinuousLinearMap.norm_smulRight_apply]
    have hin_le : ‖innerSL ℝ w‖ ≤ ‖w‖ := by
      have h1 : ‖innerSL ℝ w‖ ≤ ‖innerSL ℝ‖ * ‖w‖ := (innerSL ℝ).le_opNorm w
      have h2 : ‖innerSL ℝ (E := Euclidean n)‖ ≤ 1 := norm_innerSL_le ℝ
      nlinarith [norm_nonneg w]
    have hle := mul_le_mul hin_le (hM1 x hx).1 (norm_nonneg _) (norm_nonneg w)
    have hle2 : ‖w‖ * M1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) * M1 :=
      mul_le_mul_of_nonneg_right hw_le hM1_nn
    linarith
  calc ‖Real.sqrt (1 + ‖w‖ ^ 2) • ContinuousLinearMap.id ℝ (Euclidean n) +
          (inner ℝ x w • fderiv ℝ ψ x + (innerSL ℝ w).smulRight (ψ x))‖
      ≤ ‖Real.sqrt (1 + ‖w‖ ^ 2) • ContinuousLinearMap.id ℝ (Euclidean n)‖ +
          ‖inner ℝ x w • fderiv ℝ ψ x + (innerSL ℝ w).smulRight (ψ x)‖ := norm_add_le _ _
    _ ≤ ‖Real.sqrt (1 + ‖w‖ ^ 2) • ContinuousLinearMap.id ℝ (Euclidean n)‖ +
          (‖inner ℝ x w • fderiv ℝ ψ x‖ + ‖(innerSL ℝ w).smulRight (ψ x)‖) := by
            linarith [norm_add_le (inner ℝ x w • fderiv ℝ ψ x) ((innerSL ℝ w).smulRight (ψ x))]
    _ ≤ (1 + M1 + R * M1) * Real.sqrt (1 + ‖w‖ ^ 2) := by linarith

/-! ### Part 4: Hyperbolic Gaussian mollifier, invariance, and boost representation -/

private noncomputable def hypNormConst (n : ℕ) (lam : ℝ) : ℝ :=
  ∫ w : Euclidean n, Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)

private noncomputable def hypSmooth {n m : ℕ} (f : Euclidean n → Euclidean m) (lam : ℝ)
    (x : Euclidean n) : Euclidean m :=
  (hypNormConst n lam)⁻¹ •
    ∫ y : Euclidean n,
      (Real.exp (-lam * (coshDistance x y - 1)) / Real.sqrt (1 + ‖y‖ ^ 2)) • f y

private lemma integrable_hypKernel_origin {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun w : Euclidean n =>
      Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)) volume := by
  have hint := integrable_exp_neg_mul_sqrt (n := n) hlam
  have hcont : Continuous (fun w : Euclidean n =>
      Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)) :=
    (Real.continuous_exp.comp (continuous_const.mul
      ((Continuous.sqrt (continuous_const.add (continuous_norm.pow 2))).sub continuous_const))).div
      (Continuous.sqrt (continuous_const.add (continuous_norm.pow 2)))
      (fun w => (Real.sqrt_pos.mpr (by positivity)).ne')
  refine (hint.const_mul (Real.exp lam)).mono' hcont.aestronglyMeasurable (ae_of_all _ fun w => ?_)
  rw [Real.norm_of_nonneg (by positivity)]
  have hge1 : 1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) := by
    calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
      _ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖w‖])
  calc Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)
      ≤ Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) := div_le_self (Real.exp_nonneg _) hge1
    _ = Real.exp lam * Real.exp (-lam * Real.sqrt (1 + ‖w‖ ^ 2)) := by
        rw [← Real.exp_add]; ring_nf

private lemma hypNormConst_pos {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    0 < hypNormConst n lam := by
  dsimp [hypNormConst]
  have hint := integrable_hypKernel_origin (n := n) hlam
  have hpos : ∀ w : Euclidean n,
      0 < Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2) := fun w =>
    div_pos (Real.exp_pos _) (Real.sqrt_pos.mpr (by positivity))
  have hball_pos : 0 < volume (ball (0 : Euclidean n) 1) :=
    Metric.measure_ball_pos volume 0 zero_lt_one
  have hlt := MeasureTheory.setIntegral_pos_iff_support_of_nonneg_ae
    (f := fun w : Euclidean n =>
      Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2))
    (ae_of_all _ fun w => (hpos w).le) hint.integrableOn (s := Set.univ)
  rw [Measure.restrict_univ] at hlt
  apply hlt.mpr
  have hsupp : Function.support (fun w : Euclidean n =>
      Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)) = Set.univ :=
    Set.eq_univ_of_forall fun w => (hpos w).ne'
  rw [hsupp, Set.inter_univ]
  exact hball_pos.trans_le (measure_mono (Set.subset_univ _))

private lemma hypSmooth_inv {n m : ℕ} {Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)}
    (hΓ : IsHyperbolicAction Γ) (hΓ_smooth : ∀ g : Γ, ContDiff ℝ ⊤ g.val)
    {f : Euclidean n → Euclidean m} (hf_inv : ∀ (g : Γ) x, f (g.val x) = f x)
    (lam : ℝ) (g : Γ) (x : Euclidean n) :
    hypSmooth f lam (g.val x) = hypSmooth f lam x := by
  dsimp [hypSmooth]
  congr 1
  have hch := integral_hyp_comp_isometry g.val ((hΓ_smooth g).differentiable (by simp)) (hΓ.1 g)
    (fun z => Real.exp (-lam * (coshDistance (g.val x) z - 1)) • f z)
  have hL : (∫ y : Euclidean n, (Real.exp (-lam * (coshDistance (g.val x) y - 1)) /
      Real.sqrt (1 + ‖y‖ ^ 2)) • f y) =
      ∫ z : Euclidean n, (1 / Real.sqrt (1 + ‖z‖ ^ 2)) •
        (Real.exp (-lam * (coshDistance (g.val x) z - 1)) • f z) :=
    integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [smul_smul]; congr 1; ring)
  rw [hL, ← hch]
  refine integral_congr_ae (ae_of_all _ fun y => ?_)
  dsimp only
  rw [hΓ.1 g x y, hf_inv g y, smul_smul]
  congr 1; ring

private lemma hypSmooth_eq_boost {n m : ℕ} (f : Euclidean n → Euclidean m) (lam : ℝ)
    (x : Euclidean n) :
    hypSmooth f lam x =
      (hypNormConst n lam)⁻¹ •
        ∫ w : Euclidean n,
          (Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)) •
            f (boost x w) := by
  dsimp [hypSmooth]
  congr 1
  have hch := integral_hyp_comp_isometry (boostHomeomorph x) (differentiable_boost_right x)
    (boost_isometry x) (fun z => Real.exp (-lam * (coshDistance x z - 1)) • f z)
  have hL : (∫ y : Euclidean n, (Real.exp (-lam * (coshDistance x y - 1)) /
      Real.sqrt (1 + ‖y‖ ^ 2)) • f y) =
      ∫ z : Euclidean n, (1 / Real.sqrt (1 + ‖z‖ ^ 2)) •
        (Real.exp (-lam * (coshDistance x z - 1)) • f z) :=
    integral_congr_ae (ae_of_all _ fun y => by dsimp only; rw [smul_smul]; congr 1; ring)
  rw [hL, ← hch]
  refine integral_congr_ae (ae_of_all _ fun w => ?_)
  have hdist : coshDistance x (boost x w) = Real.sqrt (1 + ‖w‖ ^ 2) := by
    have := boost_isometry x 0 w
    rw [boost_zero_right] at this
    simpa [coshDistance] using this
  change (1 / Real.sqrt (1 + ‖w‖ ^ 2)) •
      (Real.exp (-lam * (coshDistance x (boost x w) - 1)) • f (boost x w)) = _
  rw [hdist, smul_smul]
  congr 1; ring

/-! ### Part 5: Real-analyticity (`ContDiff ℝ ⊤`) of `hypSmooth f lam` -/

private lemma hasSum_pow_div_factorial_real (z : ℝ) :
    HasSum (fun k : ℕ => z ^ k / (k.factorial : ℝ)) (Real.exp z) := by
  rw [Real.exp_eq_exp_ℝ]
  exact NormedSpace.expSeries_div_hasSum_exp z

private noncomputable def hypL {n : ℕ} (lam : ℝ) (y : Euclidean n) : (ℝ × Euclidean n) →L[ℝ] ℝ :=
  (-lam) • ((Real.sqrt (1 + ‖y‖ ^ 2) • ContinuousLinearMap.fst ℝ ℝ (Euclidean n)) -
    (innerSL ℝ y).comp (ContinuousLinearMap.snd ℝ ℝ (Euclidean n)))

private lemma hypL_apply {n : ℕ} (lam : ℝ) (y : Euclidean n) (δ : ℝ × Euclidean n) :
    hypL lam y δ = -lam * (δ.1 * Real.sqrt (1 + ‖y‖ ^ 2) - inner ℝ δ.2 y) := by
  simp [hypL, real_inner_comm y δ.2, mul_comm]

private lemma hypL_norm_le {n : ℕ} {lam : ℝ} (hlam : 0 < lam) (y : Euclidean n) :
    ‖hypL lam y‖ ≤ 2 * lam * Real.sqrt (1 + ‖y‖ ^ 2) := by
  refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun δ => ?_
  rw [hypL_apply, Real.norm_eq_abs, abs_mul, abs_neg, abs_of_pos hlam]
  have h1 : |δ.1| ≤ ‖δ‖ := norm_fst_le δ
  have h2 : ‖δ.2‖ ≤ ‖δ‖ := norm_snd_le δ
  have hy : ‖y‖ ≤ Real.sqrt (1 + ‖y‖ ^ 2) := by
    calc ‖y‖ = Real.sqrt (‖y‖ ^ 2) := (Real.sqrt_sq (norm_nonneg y)).symm
      _ ≤ Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_le_sqrt (by linarith)
  have htri : |δ.1 * Real.sqrt (1 + ‖y‖ ^ 2) - inner ℝ δ.2 y| ≤
      2 * Real.sqrt (1 + ‖y‖ ^ 2) * ‖δ‖ := by
    calc |δ.1 * Real.sqrt (1 + ‖y‖ ^ 2) - inner ℝ δ.2 y|
        ≤ |δ.1 * Real.sqrt (1 + ‖y‖ ^ 2)| + |inner ℝ δ.2 y| := abs_sub _ _
      _ ≤ ‖δ‖ * Real.sqrt (1 + ‖y‖ ^ 2) + ‖δ.2‖ * ‖y‖ := by
          rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
          exact add_le_add (mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _))
            (abs_real_inner_le_norm δ.2 y)
      _ ≤ ‖δ‖ * Real.sqrt (1 + ‖y‖ ^ 2) + ‖δ‖ * Real.sqrt (1 + ‖y‖ ^ 2) := by gcongr
      _ = 2 * Real.sqrt (1 + ‖y‖ ^ 2) * ‖δ‖ := by ring
  calc lam * |δ.1 * Real.sqrt (1 + ‖y‖ ^ 2) - inner ℝ δ.2 y|
      ≤ lam * (2 * Real.sqrt (1 + ‖y‖ ^ 2) * ‖δ‖) :=
        mul_le_mul_of_nonneg_left htri hlam.le
    _ = 2 * lam * Real.sqrt (1 + ‖y‖ ^ 2) * ‖δ‖ := by ring

private noncomputable def hypQ {n m : ℕ} (g : Euclidean n → Euclidean m) (lam : ℝ)
    (x₀ : Euclidean n) (k : ℕ) (y : Euclidean n) :
    ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ × Euclidean n) (Euclidean m) :=
  (ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
    (((k.factorial : ℝ)⁻¹ * Real.exp (-lam * (coshDistance x₀ y - 1))) • g y)).compContinuousLinearMap
    (fun _ => hypL lam y)

private lemma hypQ_norm_le {n m : ℕ} {g : Euclidean n → Euclidean m} {Cg lam : ℝ}
    (hlam : 0 < lam) (hg_bound : ∀ y, ‖g y‖ ≤ Cg) (x₀ : Euclidean n) (k : ℕ) (y : Euclidean n) :
    ‖hypQ g lam x₀ k y‖ ≤
      (Cg * Real.exp lam) * ((2 * lam) ^ k / (k.factorial : ℝ)) *
        (Real.sqrt (1 + ‖y‖ ^ 2) ^ k *
          Real.exp (-lam * (Real.sqrt (1 + ‖x₀‖ ^ 2) - ‖x₀‖) * Real.sqrt (1 + ‖y‖ ^ 2))) := by
  have hCg_nn : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hg_bound 0)
  dsimp [hypQ]
  have h1 := ContinuousMultilinearMap.norm_compContinuousLinearMap_le
    (ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
      (((k.factorial : ℝ)⁻¹ * Real.exp (-lam * (coshDistance x₀ y - 1))) • g y))
    (fun _ : Fin k => hypL lam y)
  rw [ContinuousMultilinearMap.norm_mkPiRing, Finset.prod_const, Finset.card_univ,
    Fintype.card_fin, norm_smul, Real.norm_of_nonneg (by positivity)] at h1
  have hcosh := coshDistance_ge_mul_sqrt x₀ y
  have hexp_le : Real.exp (-lam * (coshDistance x₀ y - 1)) ≤
      Real.exp lam *
        Real.exp (-lam * (Real.sqrt (1 + ‖x₀‖ ^ 2) - ‖x₀‖) * Real.sqrt (1 + ‖y‖ ^ 2)) := by
    rw [← Real.exp_add]
    apply Real.exp_le_exp.mpr
    nlinarith
  have hL_pow : ‖hypL lam y‖ ^ k ≤ (2 * lam) ^ k * Real.sqrt (1 + ‖y‖ ^ 2) ^ k := by
    rw [← mul_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hypL_norm_le hlam y) k
  have hcoeff : ((k.factorial : ℝ)⁻¹ * Real.exp (-lam * (coshDistance x₀ y - 1))) * ‖g y‖ ≤
      (k.factorial : ℝ)⁻¹ *
        (Real.exp lam *
          Real.exp (-lam * (Real.sqrt (1 + ‖x₀‖ ^ 2) - ‖x₀‖) * Real.sqrt (1 + ‖y‖ ^ 2))) * Cg := by
    gcongr
    exact hg_bound y
  calc ‖hypQ g lam x₀ k y‖
      ≤ ((k.factorial : ℝ)⁻¹ * Real.exp (-lam * (coshDistance x₀ y - 1))) * ‖g y‖ *
          ‖hypL lam y‖ ^ k := h1
    _ ≤ ((k.factorial : ℝ)⁻¹ *
          (Real.exp lam *
            Real.exp (-lam * (Real.sqrt (1 + ‖x₀‖ ^ 2) - ‖x₀‖) * Real.sqrt (1 + ‖y‖ ^ 2))) * Cg) *
          ((2 * lam) ^ k * Real.sqrt (1 + ‖y‖ ^ 2) ^ k) :=
        mul_le_mul hcoeff hL_pow (by positivity) (by positivity)
    _ = (Cg * Real.exp lam) * ((2 * lam) ^ k / (k.factorial : ℝ)) *
          (Real.sqrt (1 + ‖y‖ ^ 2) ^ k *
            Real.exp (-lam * (Real.sqrt (1 + ‖x₀‖ ^ 2) - ‖x₀‖) * Real.sqrt (1 + ‖y‖ ^ 2))) := by
        ring

private lemma hypQ_continuous {n m : ℕ} {g : Euclidean n → Euclidean m} (hg_cont : Continuous g)
    (lam : ℝ) (x₀ : Euclidean n) (k : ℕ) :
    Continuous (hypQ g lam x₀ k) := by
  have hL_cont : Continuous (hypL (n := n) lam) := by
    unfold hypL
    have h1 : Continuous (fun y : Euclidean n =>
        Real.sqrt (1 + ‖y‖ ^ 2) • ContinuousLinearMap.fst ℝ ℝ (Euclidean n)) :=
      (Continuous.sqrt (continuous_const.add (continuous_norm.pow 2))).smul continuous_const
    have h2 : Continuous (fun y : Euclidean n =>
        (innerSL ℝ y).comp (ContinuousLinearMap.snd ℝ ℝ (Euclidean n))) :=
      ((ContinuousLinearMap.compL ℝ (ℝ × Euclidean n) (Euclidean n) ℝ).flip
        (ContinuousLinearMap.snd ℝ ℝ (Euclidean n))).continuous.comp
        (innerSL ℝ : Euclidean n →L[ℝ] Euclidean n →L[ℝ] ℝ).continuous
    exact (continuous_const : Continuous fun _ : Euclidean n => (-lam : ℝ)).smul (h1.sub h2)
  have hmk_cont : Continuous (fun y : Euclidean n =>
      ContinuousMultilinearMap.mkPiRing ℝ (Fin k)
        (((k.factorial : ℝ)⁻¹ * Real.exp (-lam * (coshDistance x₀ y - 1))) • g y)) := by
    have hcosh_cont : Continuous (fun y : Euclidean n => coshDistance x₀ y) := by
      dsimp [coshDistance]
      exact (continuous_const.mul (Continuous.sqrt (continuous_const.add (continuous_norm.pow 2)))).sub
        (continuous_const.inner continuous_id)
    have hvec : Continuous (fun y : Euclidean n =>
        ((k.factorial : ℝ)⁻¹ * Real.exp (-lam * (coshDistance x₀ y - 1))) • g y) :=
      (continuous_const.mul (Real.continuous_exp.comp
        (continuous_const.mul (hcosh_cont.sub continuous_const)))).smul hg_cont
    have hmk_isom : Continuous (ContinuousMultilinearMap.mkPiRing ℝ (Fin k) :
        Euclidean m → ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) (Euclidean m)) :=
      (Isometry.of_dist_eq fun z₁ z₂ => by
        rw [dist_eq_norm, dist_eq_norm]
        have hsub : ContinuousMultilinearMap.mkPiRing ℝ (Fin k) z₁ -
            ContinuousMultilinearMap.mkPiRing ℝ (Fin k) z₂ =
            ContinuousMultilinearMap.mkPiRing ℝ (Fin k) (z₁ - z₂) := by
          ext v; simp [smul_sub]
        rw [hsub, ContinuousMultilinearMap.norm_mkPiRing]).continuous
    exact hmk_isom.comp hvec
  have hbilin : Continuous (fun p :
      ContinuousMultilinearMap ℝ (fun _ : Fin k => ℝ) (Euclidean m) ×
        (Fin k → (ℝ × Euclidean n) →L[ℝ] ℝ) =>
      p.1.compContinuousLinearMap p.2) := by
    have h1 : Continuous (fun f : Fin k → (ℝ × Euclidean n) →L[ℝ] ℝ =>
        (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
          (𝕜 := ℝ) (E := fun _ : Fin k => ℝ × Euclidean n) (E₁ := fun _ : Fin k => ℝ)
          (G := Euclidean m)) f) :=
      (ContinuousMultilinearMap.compContinuousLinearMapContinuousMultilinear
        (𝕜 := ℝ) (E := fun _ : Fin k => ℝ × Euclidean n) (E₁ := fun _ : Fin k => ℝ)
        (G := Euclidean m)).coe_continuous
    exact (isBoundedBilinearMap_apply (𝕜 := ℝ)).continuous.comp
      ((h1.comp continuous_snd).prodMk continuous_fst)
  exact hbilin.comp (hmk_cont.prodMk (continuous_pi fun _ => hL_cont))

private lemma hypQ_summable_and_tsum_le {n m : ℕ} {g : Euclidean n → Euclidean m} {Cg lam : ℝ}
    (hlam : 0 < lam) (hg_bound : ∀ y, ‖g y‖ ≤ Cg) (x₀ y : Euclidean n) :
    let c₀ := Real.sqrt (1 + ‖x₀‖ ^ 2) - ‖x₀‖
    let r := c₀ / 4
    Summable (fun k : ℕ => ‖hypQ g lam x₀ k y‖ * r ^ k) ∧
      ∑' k : ℕ, ‖hypQ g lam x₀ k y‖ * r ^ k ≤
        (Cg * Real.exp lam) * Real.exp (-(lam * (c₀ / 2)) * Real.sqrt (1 + ‖y‖ ^ 2)) := by
  intro c₀ r
  have hc₀_pos : 0 < c₀ := sqrt_one_add_sq_sub_pos ‖x₀‖ (norm_nonneg x₀)
  have hr_pos : 0 < r := by dsimp [r]; positivity
  set s := Real.sqrt (1 + ‖y‖ ^ 2)
  have hterm : ∀ k : ℕ, ‖hypQ g lam x₀ k y‖ * r ^ k ≤
      (Cg * Real.exp lam * Real.exp (-lam * c₀ * s)) * ((2 * lam * r * s) ^ k / (k.factorial : ℝ)) := by
    intro k
    have h := mul_le_mul_of_nonneg_right (hypQ_norm_le hlam hg_bound x₀ k y) (pow_nonneg hr_pos.le k)
    calc ‖hypQ g lam x₀ k y‖ * r ^ k
        ≤ (Cg * Real.exp lam) * ((2 * lam) ^ k / (k.factorial : ℝ)) *
            (s ^ k * Real.exp (-lam * c₀ * s)) * r ^ k := h
      _ = (Cg * Real.exp lam * Real.exp (-lam * c₀ * s)) *
            ((2 * lam * r * s) ^ k / (k.factorial : ℝ)) := by
          rw [mul_pow, mul_pow]; ring
  have hsum_exp : HasSum (fun k : ℕ =>
      (Cg * Real.exp lam * Real.exp (-lam * c₀ * s)) * ((2 * lam * r * s) ^ k / (k.factorial : ℝ)))
      ((Cg * Real.exp lam * Real.exp (-lam * c₀ * s)) * Real.exp (2 * lam * r * s)) :=
    (hasSum_pow_div_factorial_real (2 * lam * r * s)).mul_left _
  have hsumm : Summable (fun k : ℕ => ‖hypQ g lam x₀ k y‖ * r ^ k) :=
    Summable.of_nonneg_of_le (fun k => by positivity) hterm hsum_exp.summable
  refine ⟨hsumm, ?_⟩
  calc ∑' k : ℕ, ‖hypQ g lam x₀ k y‖ * r ^ k
      ≤ (Cg * Real.exp lam * Real.exp (-lam * c₀ * s)) * Real.exp (2 * lam * r * s) :=
        (hsumm.tsum_le_tsum hterm hsum_exp.summable).trans_eq hsum_exp.tsum_eq
    _ = (Cg * Real.exp lam) * Real.exp (-(lam * (c₀ / 2)) * s) := by
        rw [mul_assoc, ← Real.exp_add]
        congr 2
        dsimp [r]
        ring

private lemma analyticAt_hypPhi {n m : ℕ} {g : Euclidean n → Euclidean m}
    (hg_cont : Continuous g) {Cg lam : ℝ} (hlam : 0 < lam)
    (hg_bound : ∀ y, ‖g y‖ ≤ Cg) (x₀ : Euclidean n) :
    AnalyticAt ℝ
      (fun p : ℝ × Euclidean n =>
        ∫ y : Euclidean n, Real.exp (-lam * (p.1 * Real.sqrt (1 + ‖y‖ ^ 2) - inner ℝ p.2 y - 1)) • g y)
      (Real.sqrt (1 + ‖x₀‖ ^ 2), x₀) := by
  let Φ : ℝ × Euclidean n → Euclidean m := fun p =>
    ∫ y : Euclidean n, Real.exp (-lam * (p.1 * Real.sqrt (1 + ‖y‖ ^ 2) - inner ℝ p.2 y - 1)) • g y
  let p₀ : ℝ × Euclidean n := (Real.sqrt (1 + ‖x₀‖ ^ 2), x₀)
  let c₀ : ℝ := Real.sqrt (1 + ‖x₀‖ ^ 2) - ‖x₀‖
  have hc₀_pos : 0 < c₀ := sqrt_one_add_sq_sub_pos ‖x₀‖ (norm_nonneg x₀)
  let r : ℝ := c₀ / 4
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hCg_nn : 0 ≤ Cg := (norm_nonneg (g 0)).trans (hg_bound 0)
  have hQ_int : ∀ k, Integrable (hypQ g lam x₀ k) volume := by
    intro k
    have hint := integrable_pow_mul_exp_neg_mul_sqrt (n := n) (α := lam * c₀)
      (mul_pos hlam hc₀_pos) k
    refine (hint.const_mul ((Cg * Real.exp lam) * ((2 * lam) ^ k / (k.factorial : ℝ)))).mono'
      (hypQ_continuous hg_cont lam x₀ k).aestronglyMeasurable (ae_of_all _ fun y => ?_)
    have h := hypQ_norm_le hlam hg_bound x₀ k y
    simpa [c₀, neg_mul] using h
  let p : FormalMultilinearSeries ℝ (ℝ × Euclidean n) (Euclidean m) := fun k => ∫ y, hypQ g lam x₀ k y
  have hrad_int : Integrable (fun y : Euclidean n =>
      (Cg * Real.exp lam) * Real.exp (-(lam * (c₀ / 2)) * Real.sqrt (1 + ‖y‖ ^ 2))) volume :=
    (integrable_exp_neg_mul_sqrt (n := n) (α := lam * (c₀ / 2))
      (mul_pos hlam (half_pos hc₀_pos))).const_mul (Cg * Real.exp lam)
  have hle_radius : ENNReal.ofReal r ≤ p.radius := by
    let rNN : NNReal := ⟨r, hr_pos.le⟩
    rw [ENNReal.ofReal_eq_coe_nnreal hr_pos.le]
    refine FormalMultilinearSeries.le_radius_of_bound p
      (∫ y : Euclidean n, (Cg * Real.exp lam) * Real.exp (-(lam * (c₀ / 2)) * Real.sqrt (1 + ‖y‖ ^ 2)))
      fun k => ?_
    have hpk : ‖p k‖ * (rNN : ℝ) ^ k ≤ ∫ y : Euclidean n, ‖hypQ g lam x₀ k y‖ * r ^ k := by
      calc ‖p k‖ * (rNN : ℝ) ^ k
          ≤ (∫ y, ‖hypQ g lam x₀ k y‖) * r ^ k :=
            mul_le_mul_of_nonneg_right (norm_integral_le_integral_norm _) (pow_nonneg hr_pos.le k)
        _ = ∫ y, ‖hypQ g lam x₀ k y‖ * r ^ k := (MeasureTheory.integral_mul_const _ _).symm
    refine hpk.trans (MeasureTheory.integral_mono ((hQ_int k).norm.mul_const _) hrad_int fun y => ?_)
    obtain ⟨hsumm, htsum⟩ := hypQ_summable_and_tsum_le hlam hg_bound x₀ y
    exact (hsumm.le_tsum k fun j _ => by positivity).trans htsum
  have hfps : HasFPowerSeriesOnBall Φ p p₀ (ENNReal.ofReal r) := by
    refine ⟨hle_radius, ENNReal.ofReal_pos.mpr hr_pos, fun {δ} hδ => ?_⟩
    have hδ_lt : ‖δ‖ < r := by
      rw [Metric.mem_eball, edist_zero_right, ← ofReal_norm] at hδ
      exact (ENNReal.ofReal_lt_ofReal_iff hr_pos).mp hδ
    have hterm_eq : ∀ k : ℕ, p k (fun _ => δ) = ∫ y, hypQ g lam x₀ k y (fun _ => δ) := fun k =>
      ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × Euclidean n)
        (Euclidean m) (fun _ => δ)).integral_comp_comm (hQ_int k)).symm
    have htsum_ne_top : (∑' k : ℕ, ∫⁻ y : Euclidean n, ‖hypQ g lam x₀ k y (fun _ => δ)‖ₑ) ≠ ⊤ := by
      have hstep : ∀ k : ℕ, ∫⁻ y : Euclidean n, ‖hypQ g lam x₀ k y (fun _ => δ)‖ₑ ≤
          ∫⁻ y : Euclidean n, ENNReal.ofReal (‖hypQ g lam x₀ k y‖ * r ^ k) := by
        intro k
        refine MeasureTheory.lintegral_mono fun y => ?_
        rw [← ofReal_norm]
        apply ENNReal.ofReal_le_ofReal
        calc ‖hypQ g lam x₀ k y (fun _ => δ)‖
            ≤ ‖hypQ g lam x₀ k y‖ * ∏ _ : Fin k, ‖δ‖ := (hypQ g lam x₀ k y).le_opNorm _
          _ = ‖hypQ g lam x₀ k y‖ * ‖δ‖ ^ k := by simp
          _ ≤ ‖hypQ g lam x₀ k y‖ * r ^ k :=
              mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg δ) hδ_lt.le k) (norm_nonneg _)
      have hlt_top : ∑' k : ℕ, ∫⁻ y : Euclidean n, ‖hypQ g lam x₀ k y (fun _ => δ)‖ₑ < ⊤ :=
        calc ∑' k : ℕ, ∫⁻ y : Euclidean n, ‖hypQ g lam x₀ k y (fun _ => δ)‖ₑ
            ≤ ∑' k : ℕ, ∫⁻ y : Euclidean n, ENNReal.ofReal (‖hypQ g lam x₀ k y‖ * r ^ k) :=
              ENNReal.tsum_le_tsum hstep
          _ = ∫⁻ y : Euclidean n, ∑' k : ℕ, ENNReal.ofReal (‖hypQ g lam x₀ k y‖ * r ^ k) :=
              (MeasureTheory.lintegral_tsum fun k =>
                ((hypQ_continuous hg_cont lam x₀ k).norm.mul continuous_const).aemeasurable.ennreal_ofReal).symm
          _ ≤ ∫⁻ y : Euclidean n, ENNReal.ofReal
                ((Cg * Real.exp lam) * Real.exp (-(lam * (c₀ / 2)) * Real.sqrt (1 + ‖y‖ ^ 2))) := by
              refine MeasureTheory.lintegral_mono fun y => ?_
              obtain ⟨hsumm, htsum⟩ := hypQ_summable_and_tsum_le hlam hg_bound x₀ y
              rw [← ENNReal.ofReal_tsum_of_nonneg (fun j => by positivity) hsumm]
              exact ENNReal.ofReal_le_ofReal htsum
          _ < ⊤ := by
              have h := hrad_int.hasFiniteIntegral
              rw [HasFiniteIntegral] at h
              refine lt_of_le_of_lt (MeasureTheory.lintegral_mono fun y => ?_) h
              rw [← ofReal_norm, Real.norm_of_nonneg (by positivity)]
      exact ne_of_lt hlt_top
    have hpointwise : ∀ y : Euclidean n,
        (∑' k : ℕ, hypQ g lam x₀ k y (fun _ => δ)) =
          Real.exp (-lam * ((p₀ + δ).1 * Real.sqrt (1 + ‖y‖ ^ 2) - inner ℝ (p₀ + δ).2 y - 1)) • g y := by
      intro y
      have hQeval : ∀ k : ℕ, hypQ g lam x₀ k y (fun _ => δ) =
          (((hypL lam y δ) ^ k / (k.factorial : ℝ)) * Real.exp (-lam * (coshDistance x₀ y - 1))) • g y := by
        intro k
        simp only [hypQ, ContinuousMultilinearMap.compContinuousLinearMap_apply,
          ContinuousMultilinearMap.mkPiRing_apply, Finset.prod_const, Finset.card_univ,
          Fintype.card_fin, smul_smul]
        congr 1; ring
      simp_rw [hQeval]
      have hhs := ((hasSum_pow_div_factorial_real (hypL lam y δ)).mul_right
        (Real.exp (-lam * (coshDistance x₀ y - 1)))).smul_const (g y)
      rw [hhs.tsum_eq, ← Real.exp_add]
      congr 2
      rw [hypL_apply]
      dsimp [p₀, coshDistance]
      rw [inner_add_left]
      ring
    have hint_tsum := MeasureTheory.integral_tsum (μ := (volume : Measure (Euclidean n)))
      (f := fun k y => hypQ g lam x₀ k y (fun _ => δ))
      (fun k => ((ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × Euclidean n)
        (Euclidean m) (fun _ => δ)).continuous.comp (hypQ_continuous hg_cont lam x₀ k)).aestronglyMeasurable)
      htsum_ne_top
    have hsumm_eval : Summable (fun k : ℕ => p k (fun _ => δ)) := by
      refine Summable.of_norm ?_
      have hfinite : (∑' k : ℕ, (‖p k (fun _ => δ)‖₊ : ENNReal)) ≠ ⊤ := by
        refine ne_of_lt (lt_of_le_of_lt (ENNReal.tsum_le_tsum fun k => ?_)
          (lt_top_iff_ne_top.mpr htsum_ne_top))
        rw [hterm_eq k]
        calc (‖∫ y, hypQ g lam x₀ k y (fun _ => δ)‖₊ : ENNReal)
            = ENNReal.ofReal ‖∫ y, hypQ g lam x₀ k y (fun _ => δ)‖ := (ofReal_norm _).symm
          _ ≤ ENNReal.ofReal (∫ y, ‖hypQ g lam x₀ k y (fun _ => δ)‖) :=
              ENNReal.ofReal_le_ofReal (norm_integral_le_integral_norm _)
          _ = ∫⁻ y, ‖hypQ g lam x₀ k y (fun _ => δ)‖ₑ := by
              rw [ofReal_integral_norm_eq_lintegral_enorm]
              exact (ContinuousMultilinearMap.apply ℝ (fun _ : Fin k => ℝ × Euclidean n)
                (Euclidean m) (fun _ => δ)).integrable_comp (hQ_int k)
      exact NNReal.summable_coe.mpr (ENNReal.tsum_coe_ne_top_iff_summable.mp hfinite)
    have hsum_eq : (∑' k : ℕ, p k (fun _ => δ)) = Φ (p₀ + δ) := by
      dsimp [Φ]
      simp_rw [hterm_eq]
      rw [← hint_tsum]
      exact congrArg (fun fn => ∫ y, fn y) (funext hpointwise)
    exact hsum_eq ▸ hsumm_eval.hasSum
  exact hfps.analyticAt

private lemma contDiff_omega_hypSmooth {n m : ℕ} {f : Euclidean n → Euclidean m}
    (hf_cont : Continuous f) {Mf : ℝ} (hMf : ∀ y, ‖f y‖ ≤ Mf) {lam : ℝ} (hlam : 0 < lam) :
    ContDiff ℝ ⊤ (hypSmooth f lam) := by
  let g : Euclidean n → Euclidean m := fun y =>
    ((hypNormConst n lam)⁻¹ / Real.sqrt (1 + ‖y‖ ^ 2)) • f y
  let Cg : ℝ := |(hypNormConst n lam)⁻¹| * Mf
  have hg_bound : ∀ y : Euclidean n, ‖g y‖ ≤ Cg := by
    intro y
    dsimp [g, Cg]
    rw [norm_smul, Real.norm_eq_abs, abs_div, abs_of_pos (Real.sqrt_pos.mpr (by positivity))]
    have hge1 : 1 ≤ Real.sqrt (1 + ‖y‖ ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ‖y‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖y‖])
    calc |(hypNormConst n lam)⁻¹| / Real.sqrt (1 + ‖y‖ ^ 2) * ‖f y‖
        ≤ |(hypNormConst n lam)⁻¹| * ‖f y‖ :=
          mul_le_mul_of_nonneg_right (div_le_self (abs_nonneg _) hge1) (norm_nonneg _)
      _ ≤ |(hypNormConst n lam)⁻¹| * Mf :=
          mul_le_mul_of_nonneg_left (hMf y) (abs_nonneg _)
  have hg_cont : Continuous g := by
    dsimp [g]
    exact (continuous_const.div (Continuous.sqrt (continuous_const.add (continuous_norm.pow 2)))
      (fun y => (Real.sqrt_pos.mpr (by positivity : 0 < 1 + ‖y‖ ^ 2)).ne')).smul hf_cont
  let X : Euclidean n → ℝ × Euclidean n := fun x => (Real.sqrt (1 + ‖x‖ ^ 2), x)
  have hX_smooth : ContDiff ℝ ⊤ X :=
    ((contDiff_const.add (ContDiff.norm_sq ℝ contDiff_id)).sqrt (fun _ => by positivity)).prodMk
      contDiff_id
  let Φ : ℝ × Euclidean n → Euclidean m := fun p =>
    ∫ y : Euclidean n, Real.exp (-lam * (p.1 * Real.sqrt (1 + ‖y‖ ^ 2) - inner ℝ p.2 y - 1)) • g y
  have hcomp : hypSmooth f lam = Φ ∘ X := funext fun x => by
    dsimp [hypSmooth, Φ, X, g, coshDistance]
    rw [← MeasureTheory.integral_smul]
    refine integral_congr_ae (ae_of_all _ fun y => ?_)
    dsimp only
    rw [smul_smul, smul_smul]
    congr 1; ring
  rw [hcomp, contDiff_iff_contDiffAt]
  intro x₀
  have hΦ_at : ContDiffAt ℝ ⊤ Φ (X x₀) := (analyticAt_hypPhi hg_cont hlam hg_bound x₀).contDiffAt
  exact hΦ_at.comp x₀ hX_smooth.contDiffAt

/-! ### Part 6: Derivative of `hypSmooth`, tail concentration, and uniform C¹ approximation -/

private lemma hypSmooth_fderiv_boost {n m : ℕ} {f : Euclidean n → Euclidean m}
    (hf_C1 : ContDiff ℝ 1 f) {Mf Mdf : ℝ}
    (hMf : ∀ y, ‖f y‖ ≤ Mf) (hMdf : ∀ y, ‖fderiv ℝ f y‖ ≤ Mdf)
    {lam : ℝ} (hlam : 0 < lam) (x : Euclidean n) :
    fderiv ℝ (hypSmooth f lam) x =
      (hypNormConst n lam)⁻¹ •
        ∫ w : Euclidean n,
          (Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)) •
            (fderiv ℝ f (boost x w)).comp (fderiv ℝ (fun z => boost z w) x) := by
  have heq : hypSmooth f lam = fun z =>
      (hypNormConst n lam)⁻¹ •
        ∫ w : Euclidean n,
          (Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)) •
            f (boost z w) := funext (hypSmooth_eq_boost f lam)
  rw [heq]
  have hMdf_nn : 0 ≤ Mdf := (norm_nonneg (fderiv ℝ f 0)).trans (hMdf 0)
  obtain ⟨Cb, hCb_pos, hCb⟩ := norm_fderiv_boost_left_le (n := n) (R := ‖x‖ + 1) (by positivity)
  let F : Euclidean n → Euclidean n → Euclidean m := fun z w =>
    (Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)) • f (boost z w)
  let F' : Euclidean n → Euclidean n → (Euclidean n →L[ℝ] Euclidean m) := fun z w =>
    (Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)) •
      (fderiv ℝ f (boost z w)).comp (fderiv ℝ (fun u => boost u w) z)
  let bound : Euclidean n → ℝ := fun w =>
    (Mdf * Cb * Real.exp lam) * Real.exp (-lam * Real.sqrt (1 + ‖w‖ ^ 2))
  have hfd : HasFDerivAt (fun z => ∫ w, F z w) (∫ w, F' x w) x := by
    refine hasFDerivAt_integral_of_dominated_of_fderiv_le (bound := bound) (s := ball x 1)
      (ball_mem_nhds x zero_lt_one) ?_ ?_ ?_ ?_ ?_ ?_
    · refine Eventually.of_forall fun z => ?_
      exact (integrable_hypKernel_origin (n := n) hlam).aestronglyMeasurable.smul
        (hf_C1.continuous.comp (contDiff_boost_uncurry.continuous.comp
          (continuous_const.prodMk continuous_id))).aestronglyMeasurable
    · refine ((integrable_hypKernel_origin (n := n) hlam).mul_const Mf).mono' ?_ (ae_of_all _ fun w => ?_)
      · exact (integrable_hypKernel_origin (n := n) hlam).aestronglyMeasurable.smul
          (hf_C1.continuous.comp (contDiff_boost_uncurry.continuous.comp
            (continuous_const.prodMk continuous_id))).aestronglyMeasurable
      · dsimp [F]
        rw [norm_smul, Real.norm_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left (hMf _) (by positivity)
    · have hboost_x : Continuous (fun w => boost x w) :=
        contDiff_boost_uncurry.continuous.comp (continuous_const.prodMk continuous_id)
      have hdf_w : Continuous (fun w => fderiv ℝ f (boost x w)) :=
        (hf_C1.continuous_fderiv one_ne_zero).comp hboost_x
      have hdb_w : Continuous (fun w => fderiv ℝ (fun u => boost u w) x) := by
        have hpair : Continuous (fun w : Euclidean n =>
            (fderiv ℝ (fun p : Euclidean n × Euclidean n => boost p.1 p.2) (x, w)).comp
              (ContinuousLinearMap.inl ℝ (Euclidean n) (Euclidean n))) :=
          ((ContinuousLinearMap.compL ℝ (Euclidean n) (Euclidean n × Euclidean n)
            (Euclidean n)).flip (ContinuousLinearMap.inl ℝ (Euclidean n) (Euclidean n))).continuous.comp
            ((contDiff_boost_uncurry.continuous_fderiv (by simp)).comp
              (continuous_const.prodMk continuous_id))
        refine hpair.congr fun w => ?_
        have hinl : HasFDerivAt (fun u : Euclidean n => (u, w))
            (ContinuousLinearMap.inl ℝ (Euclidean n) (Euclidean n)) x :=
          (hasFDerivAt_id (𝕜 := ℝ) x).prodMk (hasFDerivAt_const w x)
        have hd1 : HasFDerivAt ((fun p : Euclidean n × Euclidean n => boost p.1 p.2) ∘ fun u => (u, w))
            ((fderiv ℝ (fun p : Euclidean n × Euclidean n => boost p.1 p.2) (x, w)).comp
              (ContinuousLinearMap.inl ℝ (Euclidean n) (Euclidean n))) x :=
          ((contDiff_boost_uncurry.differentiable (by simp) (x, w)).hasFDerivAt).comp x hinl
        exact hd1.fderiv.symm
      exact (integrable_hypKernel_origin (n := n) hlam).aestronglyMeasurable.smul
        ((ContinuousLinearMap.compL ℝ (Euclidean n) (Euclidean n) (Euclidean m)).continuous₂.comp₂
          hdf_w hdb_w).aestronglyMeasurable
    · refine ae_of_all _ fun w z hz => ?_
      have hz_norm : ‖z‖ ≤ ‖x‖ + 1 := by
        have hdist : ‖z - x‖ < 1 := by simpa [dist_eq_norm] using mem_ball.mp hz
        linarith [norm_sub_norm_le z x]
      dsimp [F', bound]
      rw [norm_smul, Real.norm_of_nonneg (by positivity)]
      have hcomp_norm : ‖(fderiv ℝ f (boost z w)).comp (fderiv ℝ (fun u => boost u w) z)‖ ≤
          Mdf * (Cb * Real.sqrt (1 + ‖w‖ ^ 2)) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hMdf _) (hCb z w hz_norm) (norm_nonneg _) hMdf_nn)
      have hsqrt_pos : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      calc Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2) *
              ‖(fderiv ℝ f (boost z w)).comp (fderiv ℝ (fun u => boost u w) z)‖
          ≤ Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2) *
              (Mdf * (Cb * Real.sqrt (1 + ‖w‖ ^ 2))) :=
            mul_le_mul_of_nonneg_left hcomp_norm (by positivity)
        _ = Mdf * Cb * Real.exp lam * Real.exp (-lam * Real.sqrt (1 + ‖w‖ ^ 2)) := by
            rw [mul_assoc (Mdf * Cb), ← Real.exp_add]
            field_simp [hsqrt_pos.ne']
            ring_nf
    · exact (integrable_exp_neg_mul_sqrt (n := n) hlam).const_mul (Mdf * Cb * Real.exp lam)
    · refine ae_of_all _ fun w z _ => ?_
      dsimp [F, F']
      have hboost_z : DifferentiableAt ℝ (fun u => boost u w) z :=
        (contDiff_boost_uncurry.comp (contDiff_id.prodMk contDiff_const)).differentiable
          (by simp) z
      have hf_bz : DifferentiableAt ℝ f (boost z w) :=
        (hf_C1.differentiable one_ne_zero) (boost z w)
      exact (hf_bz.hasFDerivAt.comp z hboost_z.hasFDerivAt).const_smul
        (Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2))
  exact (hfd.const_smul (hypNormConst n lam)⁻¹).fderiv

private lemma hypKernel_tail_tendsto_zero {n : ℕ} {δ : ℝ} (hδ : 0 < δ) :
    Tendsto (fun lam : ℝ =>
      (hypNormConst n lam)⁻¹ *
        ∫ w in {w : Euclidean n | δ ≤ ‖w‖},
          Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1))) atTop (𝓝 0) := by
  let η1 : ℝ := Real.sqrt (1 + (δ / 2) ^ 2) - 1
  let η2 : ℝ := Real.sqrt (1 + δ ^ 2) - 1
  have hη1_lt_η2 : η1 < η2 := by
    dsimp [η1, η2]
    have hlt : 1 + (δ / 2) ^ 2 < 1 + δ ^ 2 := by nlinarith
    linarith [Real.sqrt_lt_sqrt (by positivity) hlt]
  have hgap : 0 < η2 - η1 := sub_pos.mpr hη1_lt_η2
  let cB : ℝ := volume.real (ball (0 : Euclidean n) (δ / 2)) / Real.sqrt (1 + (δ / 2) ^ 2)
  have hcB_pos : 0 < cB := by
    dsimp [cB]
    have hv_pos : 0 < volume.real (ball (0 : Euclidean n) (δ / 2)) := by
      rw [Measure.real, ENNReal.toReal_pos_iff]
      exact ⟨Metric.measure_ball_pos volume 0 (half_pos hδ),
        MeasureTheory.measure_ball_lt_top⟩
    exact div_pos hv_pos (Real.sqrt_pos.mpr (by positivity))
  let Ctail : ℝ := ∫ w : Euclidean n, Real.exp (-(Real.sqrt (1 + ‖w‖ ^ 2) - 1))
  have htail_int : Integrable (fun w : Euclidean n =>
      Real.exp (-(Real.sqrt (1 + ‖w‖ ^ 2) - 1))) volume := by
    have h := (integrable_exp_neg_mul_sqrt (n := n) (α := 1) zero_lt_one).const_mul (Real.exp 1)
    refine h.congr (ae_of_all _ fun w => ?_)
    dsimp only
    rw [← Real.exp_add]
    congr 1
    ring
  have hCtail_nn : 0 ≤ Ctail := integral_nonneg fun _ => Real.exp_nonneg _
  have hdom : Tendsto (fun lam : ℝ => (Ctail * Real.exp η2 / cB) * Real.exp (-(η2 - η1) * lam))
      atTop (𝓝 0) := by
    have h1 : Tendsto (fun lam : ℝ => -(η2 - η1) * lam) atTop atBot :=
      Filter.Tendsto.const_mul_atTop_of_neg (by linarith) tendsto_id
    simpa using (Real.tendsto_exp_atBot.comp h1).const_mul (Ctail * Real.exp η2 / cB)
  refine squeeze_zero' ?_ ?_ hdom
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
    have hc_pos : 0 < hypNormConst n lam := hypNormConst_pos (by linarith)
    exact mul_nonneg (inv_nonneg.mpr hc_pos.le) (integral_nonneg fun _ => Real.exp_nonneg _)
  · filter_upwards [eventually_gt_atTop (1 : ℝ)] with lam hlam
    have hlam_pos : 0 < lam := by linarith
    -- Lower bound on `hypNormConst n lam`
    have hlow : cB * Real.exp (-lam * η1) ≤ hypNormConst n lam := by
      dsimp [hypNormConst]
      have h1 : ∫ w in ball (0 : Euclidean n) (δ / 2),
          Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2) ≤
          ∫ w : Euclidean n,
          Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2) :=
        MeasureTheory.setIntegral_le_integral (integrable_hypKernel_origin hlam_pos)
          (ae_of_all _ fun w => by positivity)
      have hconst : ∫ _w in ball (0 : Euclidean n) (δ / 2),
          (Real.exp (-lam * η1) / Real.sqrt (1 + (δ / 2) ^ 2)) =
          cB * Real.exp (-lam * η1) := by
        rw [MeasureTheory.setIntegral_const, smul_eq_mul]
        dsimp [cB]
        ring
      rw [← hconst]
      refine le_trans ?_ h1
      refine MeasureTheory.setIntegral_mono_on
        (integrableOn_const (hs := MeasureTheory.measure_ball_lt_top.ne))
        (integrable_hypKernel_origin hlam_pos).integrableOn measurableSet_ball fun w hw => ?_
      have hw_le : ‖w‖ ≤ δ / 2 := (mem_ball_zero_iff.mp hw).le
      have hsqrt_le : Real.sqrt (1 + ‖w‖ ^ 2) ≤ Real.sqrt (1 + (δ / 2) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w])
      have hexp_le : Real.exp (-lam * η1) ≤ Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) := by
        apply Real.exp_le_exp.mpr
        dsimp [η1]
        nlinarith
      exact div_le_div₀ (Real.exp_nonneg _) hexp_le (Real.sqrt_pos.mpr (by positivity)) hsqrt_le
    -- Upper bound on tail integral
    have htail_le : ∫ w in {w : Euclidean n | δ ≤ ‖w‖},
        Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) ≤
        Real.exp (-(lam - 1) * η2) * Ctail := by
      have hmeas : MeasurableSet {w : Euclidean n | δ ≤ ‖w‖} :=
        isClosed_le continuous_const continuous_norm |>.measurableSet
      have hint_lam : Integrable (fun w : Euclidean n =>
          Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1))) volume := by
        have h := (integrable_exp_neg_mul_sqrt (n := n) hlam_pos).const_mul (Real.exp lam)
        refine h.congr (ae_of_all _ fun w => ?_)
        dsimp only
        rw [← Real.exp_add]; congr 1; ring
      calc ∫ w in {w : Euclidean n | δ ≤ ‖w‖},
              Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1))
          ≤ ∫ w in {w : Euclidean n | δ ≤ ‖w‖},
              Real.exp (-(lam - 1) * η2) * Real.exp (-(Real.sqrt (1 + ‖w‖ ^ 2) - 1)) := by
            refine MeasureTheory.setIntegral_mono_on hint_lam.integrableOn
              (htail_int.const_mul _).integrableOn hmeas fun w (hw : δ ≤ ‖w‖) => ?_
            rw [← Real.exp_add]
            apply Real.exp_le_exp.mpr
            have hsqrt_ge : Real.sqrt (1 + δ ^ 2) ≤ Real.sqrt (1 + ‖w‖ ^ 2) :=
              Real.sqrt_le_sqrt (by nlinarith [norm_nonneg w])
            dsimp [η2]
            nlinarith
        _ ≤ ∫ w : Euclidean n,
              Real.exp (-(lam - 1) * η2) * Real.exp (-(Real.sqrt (1 + ‖w‖ ^ 2) - 1)) :=
            MeasureTheory.setIntegral_le_integral (htail_int.const_mul _)
              (ae_of_all _ fun _ => by positivity)
        _ = Real.exp (-(lam - 1) * η2) * Ctail := MeasureTheory.integral_const_mul _ _
    have hlow_pos : 0 < cB * Real.exp (-lam * η1) := mul_pos hcB_pos (Real.exp_pos _)
    calc (hypNormConst n lam)⁻¹ *
            ∫ w in {w : Euclidean n | δ ≤ ‖w‖},
              Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1))
        ≤ (cB * Real.exp (-lam * η1))⁻¹ * (Real.exp (-(lam - 1) * η2) * Ctail) :=
          mul_le_mul (inv_anti₀ hlow_pos hlow) htail_le
            (integral_nonneg fun _ => Real.exp_nonneg _) (inv_nonneg.mpr hlow_pos.le)
      _ = (Ctail * Real.exp η2 / cB) * Real.exp (-(η2 - η1) * lam) := by
          rw [mul_inv, ← Real.exp_neg]
          have hexp_comb : Real.exp (-(-lam * η1)) * Real.exp (-(lam - 1) * η2) =
              Real.exp η2 * Real.exp (-(η2 - η1) * lam) := by
            rw [← Real.exp_add, ← Real.exp_add]
            congr 1; ring
          calc cB⁻¹ * Real.exp (-(-lam * η1)) * (Real.exp (-(lam - 1) * η2) * Ctail)
              = (Ctail * cB⁻¹) * (Real.exp (-(-lam * η1)) * Real.exp (-(lam - 1) * η2)) := by ring
            _ = (Ctail * cB⁻¹) * (Real.exp η2 * Real.exp (-(η2 - η1) * lam)) := by rw [hexp_comb]
            _ = (Ctail * Real.exp η2 / cB) * Real.exp (-(η2 - η1) * lam) := by ring

private lemma invariant_f_and_fderiv_bounded {n m : ℕ}
    {Γ : Subgroup (Euclidean n ≃ₜ Euclidean n)}
    (hΓ : IsHyperbolicAction Γ) (hΓ_smooth : ∀ g : Γ, ContDiff ℝ ⊤ g.val)
    {K : Set (Euclidean n)} (hK : IsCompact K)
    (hK_cov : ∀ x : Euclidean n, ∃ y ∈ K, ∃ g : Γ, g.val y = x)
    {f : Euclidean n → Euclidean m} (hf_C1 : ContDiff ℝ 1 f)
    (hf_inv : ∀ (g : Γ) x, f (g.val x) = f x) :
    ∃ Mf Mdf : ℝ, 0 ≤ Mf ∧ 0 ≤ Mdf ∧ (∀ y, ‖f y‖ ≤ Mf) ∧ (∀ y, ‖fderiv ℝ f y‖ ≤ Mdf) := by
  obtain ⟨MK, hMK⟩ := hK.exists_bound_of_continuousOn hf_C1.continuous.continuousOn
  obtain ⟨MdK, hMdK⟩ := hK.exists_bound_of_continuousOn
    (hf_C1.continuous_fderiv one_ne_zero).continuousOn
  obtain ⟨RK, hRK⟩ := hK.isBounded.subset_closedBall (0 : Euclidean n)
  let RK' : ℝ := max RK 0
  let Mf : ℝ := max MK 0
  let Mdf : ℝ := max MdK 0 * Real.sqrt (1 + RK' ^ 2)
  refine ⟨Mf, Mdf, le_max_right _ _, by positivity, ?_, ?_⟩
  · intro x
    obtain ⟨y, hyK, g, rfl⟩ := hK_cov x
    rw [hf_inv g y]
    exact (hMK y hyK).trans (le_max_left _ _)
  · intro x
    obtain ⟨y, hyK, g, hgy⟩ := hK_cov x
    have hg_inv_x : g⁻¹.val x = y := by
      have := congrArg g⁻¹.val hgy
      simpa using this.symm
    have hcomp : f = f ∘ g⁻¹.val := funext fun z => (hf_inv g⁻¹ z).symm
    have hfd : fderiv ℝ f x = (fderiv ℝ f y).comp (fderiv ℝ g⁻¹.val x) := by
      have hd := (hf_C1.differentiable one_ne_zero (g⁻¹.val x)).hasFDerivAt.comp x
        (((hΓ_smooth g⁻¹).differentiable (by simp) x).hasFDerivAt)
      rw [← hcomp, hg_inv_x] at hd
      exact hd.fderiv
    rw [hfd]
    have hy_norm : ‖y‖ ≤ RK' :=
      (mem_closedBall_zero_iff.mp (hRK hyK)).trans (le_max_left _ _)
    have hdg : ‖fderiv ℝ g⁻¹.val x‖ ≤ Real.sqrt (1 + RK' ^ 2) := by
      have h1 := isometry_norm_fderiv_le ((hΓ_smooth g⁻¹).differentiable (by simp)) (hΓ.1 g⁻¹) x
      rw [hg_inv_x] at h1
      exact h1.trans (Real.sqrt_le_sqrt (by nlinarith [norm_nonneg y]))
    calc ‖(fderiv ℝ f y).comp (fderiv ℝ g⁻¹.val x)‖
        ≤ ‖fderiv ℝ f y‖ * ‖fderiv ℝ g⁻¹.val x‖ := ContinuousLinearMap.opNorm_comp_le _ _
      _ ≤ max MdK 0 * Real.sqrt (1 + RK' ^ 2) :=
          mul_le_mul ((hMdK y hyK).trans (le_max_left _ _)) hdg (norm_nonneg _) (le_max_right _ _)

/-! ### Part 7: Final theorem `OMA.solution` -/

private lemma integrable_exp_neg_sub_one {n : ℕ} {lam : ℝ} (hlam : 0 < lam) :
    Integrable (fun w : Euclidean n => Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1))) volume := by
  have h := (integrable_exp_neg_mul_sqrt (n := n) hlam).const_mul (Real.exp lam)
  refine h.congr (ae_of_all _ fun w => ?_)
  dsimp only
  rw [← Real.exp_add]; congr 1; ring

private lemma hypSmooth_avg_error_le {n : ℕ} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {lam δ ε Ktail : ℝ} (hlam : 0 < lam) (hε : 0 < ε) (hKtail : 0 < Ktail)
    (htail : (hypNormConst n lam)⁻¹ *
      ∫ w in {w : Euclidean n | δ ≤ ‖w‖},
        Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) < ε / (2 * Ktail))
    (G : Euclidean n → E) (hG_cont : Continuous G)
    (hG_small : ∀ w : Euclidean n, ‖w‖ < δ → ‖G w‖ ≤ ε / 2)
    (hG_tail : ∀ w : Euclidean n,
      (Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)) * ‖G w‖ ≤
        Ktail * Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1))) :
    ‖(hypNormConst n lam)⁻¹ •
        ∫ w : Euclidean n,
          (Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)) • G w‖ ≤ ε := by
  have hc_pos : 0 < hypNormConst n lam := hypNormConst_pos hlam
  let ker : Euclidean n → ℝ := fun w =>
    Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)
  have hker_nn : ∀ w, 0 ≤ ker w := fun w => by dsimp [ker]; positivity
  have hker_int : Integrable ker volume := integrable_hypKernel_origin hlam
  have hint_exp : Integrable (fun w : Euclidean n =>
      Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1))) volume := integrable_exp_neg_sub_one hlam
  have hint_norm : Integrable (fun w => ker w * ‖G w‖) volume :=
    (hint_exp.const_mul Ktail).mono'
      (hker_int.aestronglyMeasurable.mul hG_cont.norm.aestronglyMeasurable)
      (ae_of_all _ fun w => by
        rw [Real.norm_of_nonneg (mul_nonneg (hker_nn w) (norm_nonneg _))]
        exact hG_tail w)
  have hmeas_ball : MeasurableSet {w : Euclidean n | ‖w‖ < δ} :=
    isOpen_lt continuous_norm continuous_const |>.measurableSet
  have hcompl_eq : {w : Euclidean n | ‖w‖ < δ}ᶜ = {w : Euclidean n | δ ≤ ‖w‖} := by
    ext w; simp [not_lt]
  have hsplit := MeasureTheory.integral_add_compl hmeas_ball hint_norm
  rw [hcompl_eq] at hsplit
  have hpart1 : ∫ w in {w : Euclidean n | ‖w‖ < δ}, ker w * ‖G w‖ ≤
      (ε / 2) * hypNormConst n lam := by
    calc ∫ w in {w : Euclidean n | ‖w‖ < δ}, ker w * ‖G w‖
        ≤ ∫ w in {w : Euclidean n | ‖w‖ < δ}, ker w * (ε / 2) :=
          MeasureTheory.setIntegral_mono_on hint_norm.integrableOn
            (hker_int.mul_const (ε / 2)).integrableOn hmeas_ball fun w (hw : ‖w‖ < δ) =>
              mul_le_mul_of_nonneg_left (hG_small w hw) (hker_nn w)
      _ ≤ ∫ w : Euclidean n, ker w * (ε / 2) :=
          MeasureTheory.setIntegral_le_integral (hker_int.mul_const _)
            (ae_of_all _ fun w => mul_nonneg (hker_nn w) (by positivity))
      _ = (ε / 2) * hypNormConst n lam := by
          rw [MeasureTheory.integral_mul_const, mul_comm]; rfl
  have hpart2 : ∫ w in {w : Euclidean n | δ ≤ ‖w‖}, ker w * ‖G w‖ ≤
      Ktail * ∫ w in {w : Euclidean n | δ ≤ ‖w‖},
        Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) := by
    rw [← MeasureTheory.integral_const_mul]
    refine MeasureTheory.setIntegral_mono_on hint_norm.integrableOn
      (hint_exp.const_mul Ktail).integrableOn (hcompl_eq ▸ hmeas_ball.compl) ?_
    intro w _
    exact hG_tail w
  rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hc_pos.le)]
  calc (hypNormConst n lam)⁻¹ * ‖∫ w, ker w • G w‖
      ≤ (hypNormConst n lam)⁻¹ * ∫ w, ‖ker w • G w‖ :=
        mul_le_mul_of_nonneg_left (norm_integral_le_integral_norm _) (inv_nonneg.mpr hc_pos.le)
    _ = (hypNormConst n lam)⁻¹ * ∫ w, ker w * ‖G w‖ := by
        congr 1; refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only
        rw [norm_smul, Real.norm_of_nonneg (hker_nn w)]
    _ = (hypNormConst n lam)⁻¹ *
          ((∫ w in {w : Euclidean n | ‖w‖ < δ}, ker w * ‖G w‖) +
           (∫ w in {w : Euclidean n | δ ≤ ‖w‖}, ker w * ‖G w‖)) := by rw [hsplit]
    _ ≤ (hypNormConst n lam)⁻¹ *
          ((ε / 2) * hypNormConst n lam +
           Ktail * ∫ w in {w : Euclidean n | δ ≤ ‖w‖},
             Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1))) :=
        mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) (inv_nonneg.mpr hc_pos.le)
    _ = ε / 2 + Ktail * ((hypNormConst n lam)⁻¹ *
          ∫ w in {w : Euclidean n | δ ≤ ‖w‖},
            Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1))) := by
        rw [mul_add]
        have h1 : (hypNormConst n lam)⁻¹ * ((ε / 2) * hypNormConst n lam) = ε / 2 := by
          field_simp [hc_pos.ne']
        rw [h1]; ring
    _ ≤ ε / 2 + Ktail * (ε / (2 * Ktail)) := by
        linarith [mul_le_mul_of_nonneg_left htail.le hKtail.le]
    _ = ε := by field_simp [hKtail.ne']; ring

private theorem h2_proof : OMA.R_mo_108714_R3.H2 := by
  intro n m Γ hΓ hΓ_smooth ⟨K, hK, hK_cov⟩ f hf_C1 hf_inv C hC ε hε
  obtain ⟨Mf, Mdf, hMf_nn, hMdf_nn, hMf, hMdf⟩ :=
    invariant_f_and_fderiv_bounded hΓ hΓ_smooth hK hK_cov hf_C1 hf_inv
  obtain ⟨RC, hRC⟩ := hC.isBounded.subset_closedBall (0 : Euclidean n)
  let RC' : ℝ := max RC 0
  have hRC'_nn : 0 ≤ RC' := le_max_right _ _
  have hC_norm : ∀ x ∈ C, ‖x‖ ≤ RC' := fun x hx =>
    (mem_closedBall_zero_iff.mp (hRC hx)).trans (le_max_left _ _)
  obtain ⟨Cb, hCb_pos, hCb⟩ := norm_fderiv_boost_left_le (n := n) hRC'_nn
  let G0 : Euclidean n × Euclidean n → Euclidean m := fun p => f (boost p.1 p.2) - f p.1
  let G1 : Euclidean n × Euclidean n → (Euclidean n →L[ℝ] Euclidean m) := fun p =>
    (fderiv ℝ f (boost p.1 p.2)).comp (fderiv ℝ (fun z => boost z p.2) p.1) - fderiv ℝ f p.1
  have hG0_cont : Continuous G0 :=
    (hf_C1.continuous.comp contDiff_boost_uncurry.continuous).sub
      (hf_C1.continuous.comp continuous_fst)
  have hG1_cont : Continuous G1 := by
    have hdf : Continuous (fun p : Euclidean n × Euclidean n => fderiv ℝ f (boost p.1 p.2)) :=
      (hf_C1.continuous_fderiv one_ne_zero).comp contDiff_boost_uncurry.continuous
    have hdb : Continuous (fun p : Euclidean n × Euclidean n =>
        fderiv ℝ (fun z => boost z p.2) p.1) := by
      have hpair : Continuous (fun p : Euclidean n × Euclidean n =>
          (fderiv ℝ (fun q : Euclidean n × Euclidean n => boost q.1 q.2) p).comp
            (ContinuousLinearMap.inl ℝ (Euclidean n) (Euclidean n))) :=
        ((ContinuousLinearMap.compL ℝ (Euclidean n) (Euclidean n × Euclidean n)
          (Euclidean n)).flip (ContinuousLinearMap.inl ℝ (Euclidean n) (Euclidean n))).continuous.comp
          (contDiff_boost_uncurry.continuous_fderiv (by simp))
      refine hpair.congr fun p => ?_
      have hd1 : HasFDerivAt (fun z => boost z p.2)
          ((fderiv ℝ (fun q : Euclidean n × Euclidean n => boost q.1 q.2) p).comp
            (ContinuousLinearMap.inl ℝ (Euclidean n) (Euclidean n))) p.1 := by
        have hcomp := ((contDiff_boost_uncurry.differentiable (by simp) p).hasFDerivAt).comp p.1
          ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMk (hasFDerivAt_const p.2 p.1))
        exact hcomp
      exact hd1.fderiv.symm
    exact ((ContinuousLinearMap.compL ℝ (Euclidean n) (Euclidean n) (Euclidean m)).continuous₂.comp₂
      hdf hdb).sub ((hf_C1.continuous_fderiv one_ne_zero).comp continuous_fst)
  have hG0_zero : ∀ x, G0 (x, 0) = 0 := fun x => by simp [G0, boost_zero_right]
  have hG1_zero : ∀ x, G1 (x, 0) = 0 := fun x => by
    simp [G1, boost_zero_right]
  have hU_open : IsOpen {p : Euclidean n × Euclidean n | ‖G0 p‖ < ε / 2 ∧ ‖G1 p‖ < ε / 2} :=
    (isOpen_lt hG0_cont.norm continuous_const).inter (isOpen_lt hG1_cont.norm continuous_const)
  have hδ_exists : ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ C, ∀ w : Euclidean n, ‖w‖ < δ →
      ‖G0 (x, w)‖ ≤ ε / 2 ∧ ‖G1 (x, w)‖ ≤ ε / 2 := by
    have hcov : ∀ x ∈ C, ∃ r > 0, ball x r ×ˢ ball (0 : Euclidean n) r ⊆
        {p : Euclidean n × Euclidean n | ‖G0 p‖ < ε / 2 ∧ ‖G1 p‖ < ε / 2} := by
      intro x _
      have hmem : (x, (0 : Euclidean n)) ∈
          {p : Euclidean n × Euclidean n | ‖G0 p‖ < ε / 2 ∧ ‖G1 p‖ < ε / 2} := by
        simp [hG0_zero, hG1_zero, half_pos hε]
      obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hU_open (x, 0) hmem
      refine ⟨r, hr, fun p hp => hball ?_⟩
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff]
      exact ⟨mem_ball.mp hp.1, mem_ball.mp hp.2⟩
    choose r hr hball using hcov
    have hC_sub : C ⊆ ⋃ x : C, ball x.1 (r x.1 x.2) := fun x hx =>
      mem_iUnion.mpr ⟨⟨x, hx⟩, mem_ball_self (hr x hx)⟩
    obtain ⟨t, ht_cov⟩ := hC.elim_finite_subcover (fun x : C => ball x.1 (r x.1 x.2))
      (fun _ => isOpen_ball) hC_sub
    let δ : ℝ := if hne : t.Nonempty then t.inf' hne (fun x => r x.1 x.2) else 1
    have hδ_pos : 0 < δ := by
      dsimp [δ]
      split_ifs with hne
      · exact (Finset.lt_inf'_iff hne).mpr fun x _ => hr x.1 x.2
      · exact zero_lt_one
    refine ⟨δ, hδ_pos, fun x hx w hw => ?_⟩
    rcases mem_iUnion₂.mp (ht_cov hx) with ⟨y, hyt, hxy⟩
    have hδ_le : δ ≤ r y.1 y.2 := by
      dsimp [δ]
      rw [dif_pos ⟨y, hyt⟩]
      exact Finset.inf'_le _ hyt
    have hmem := hball y.1 y.2 (show (x, w) ∈ ball y.1 (r y.1 y.2) ×ˢ ball 0 (r y.1 y.2) from
      ⟨hxy, by rw [mem_ball_zero_iff]; exact hw.trans_le hδ_le⟩)
    exact ⟨hmem.1.le, hmem.2.le⟩
  obtain ⟨δ, hδ_pos, hsmall⟩ := hδ_exists
  let Ktail : ℝ := max (2 * Mf) (Mdf * Cb + Mdf) + 1
  have hKtail_pos : 0 < Ktail := by
    have h1 : 0 ≤ 2 * Mf := by linarith
    have h2 : 0 ≤ max (2 * Mf) (Mdf * Cb + Mdf) := le_trans h1 (le_max_left _ _)
    dsimp [Ktail]
    linarith
  have htend := hypKernel_tail_tendsto_zero (n := n) hδ_pos
  have hev := (tendsto_order.mp htend).2 (ε / (2 * Ktail)) (by positivity)
  have hlam_ex : ∃ lam : ℝ, 1 < lam ∧
      (hypNormConst n lam)⁻¹ *
        ∫ w in {w : Euclidean n | δ ≤ ‖w‖},
          Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) < ε / (2 * Ktail) :=
    ((hev.and (eventually_gt_atTop (1 : ℝ))).exists).imp fun lam h => ⟨h.2, h.1⟩
  obtain ⟨lam, hlam1, htail_lt⟩ := hlam_ex
  have hlam_pos : 0 < lam := by linarith
  have hc_pos : 0 < hypNormConst n lam := hypNormConst_pos hlam_pos
  refine ⟨hypSmooth f lam, contDiff_omega_hypSmooth hf_C1.continuous hMf hlam_pos,
    hypSmooth_inv hΓ hΓ_smooth hf_inv lam, ?_⟩
  intro x hxC
  let ker : Euclidean n → ℝ := fun w =>
    Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) / Real.sqrt (1 + ‖w‖ ^ 2)
  have hker_nn : ∀ w, 0 ≤ ker w := fun w => by dsimp [ker]; positivity
  have hker_int : Integrable ker volume := integrable_hypKernel_origin hlam_pos
  have hker_sum : (hypNormConst n lam)⁻¹ * ∫ w, ker w = 1 := inv_mul_cancel₀ hc_pos.ne'
  constructor
  · have hfx : f x = (hypNormConst n lam)⁻¹ • ∫ w : Euclidean n, ker w • f x := by
      rw [integral_smul_const, smul_smul, hker_sum, one_smul]
    have hdiff_eq : hypSmooth f lam x - f x =
        (hypNormConst n lam)⁻¹ • ∫ w : Euclidean n, ker w • G0 (x, w) := by
      rw [hypSmooth_eq_boost f lam x]
      conv_lhs => rw [hfx]
      rw [← smul_sub (hypNormConst n lam)⁻¹, ← MeasureTheory.integral_sub]
      · refine congrArg ((hypNormConst n lam)⁻¹ • ·) (integral_congr_ae (ae_of_all _ fun w => ?_))
        dsimp [ker, G0]; rw [smul_sub]
      · exact (hker_int.mul_const Mf).mono'
          (hker_int.aestronglyMeasurable.smul
            (hf_C1.continuous.comp (contDiff_boost_uncurry.continuous.comp
              (continuous_const.prodMk continuous_id))).aestronglyMeasurable)
          (ae_of_all _ fun w => by
            rw [norm_smul, Real.norm_of_nonneg (hker_nn w)]
            exact mul_le_mul_of_nonneg_left (hMf _) (hker_nn w))
      · exact hker_int.smul_const (f x)
    rw [hdiff_eq]
    refine hypSmooth_avg_error_le hlam_pos hε hKtail_pos htail_lt (fun w => G0 (x, w))
      (hG0_cont.comp (continuous_const.prodMk continuous_id))
      (fun w hw => (hsmall x hxC w hw).1) fun w => ?_
    have hge1 : 1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) := by
      calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
        _ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖w‖])
    have hker_le : ker w ≤ Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) :=
      div_le_self (Real.exp_nonneg _) hge1
    have hG0_K : ‖G0 (x, w)‖ ≤ Ktail := by
      have h1 : ‖G0 (x, w)‖ ≤ 2 * Mf := (norm_sub_le _ _).trans (by linarith [hMf (boost x w), hMf x])
      have h2 := h1.trans (le_max_left (2 * Mf) (Mdf * Cb + Mdf))
      dsimp [Ktail]; linarith
    calc ker w * ‖G0 (x, w)‖
        ≤ Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) * Ktail :=
          mul_le_mul hker_le hG0_K (norm_nonneg _) (Real.exp_nonneg _)
      _ = Ktail * Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) := mul_comm _ _
  · have hG1_tail : ∀ w, ker w * ‖G1 (x, w)‖ ≤
        Ktail * Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) := by
      intro w
      have hge1 : 1 ≤ Real.sqrt (1 + ‖w‖ ^ 2) := by
        calc (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
          _ ≤ Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg ‖w‖])
      have h1 : ‖(fderiv ℝ f (boost x w)).comp (fderiv ℝ (fun z => boost z w) x)‖ ≤
          Mdf * (Cb * Real.sqrt (1 + ‖w‖ ^ 2)) :=
        (ContinuousLinearMap.opNorm_comp_le _ _).trans
          (mul_le_mul (hMdf _) (hCb x w (hC_norm x hxC)) (norm_nonneg _) hMdf_nn)
      have h2 : ‖fderiv ℝ f x‖ ≤ Mdf * Real.sqrt (1 + ‖w‖ ^ 2) :=
        (hMdf x).trans (le_mul_of_one_le_right hMdf_nn hge1)
      have hG1_le : ‖G1 (x, w)‖ ≤ (Mdf * Cb + Mdf) * Real.sqrt (1 + ‖w‖ ^ 2) :=
        (norm_sub_le _ _).trans (by linarith)
      have hpos : 0 < Real.sqrt (1 + ‖w‖ ^ 2) := Real.sqrt_pos.mpr (by positivity)
      have hK_ge : Mdf * Cb + Mdf ≤ Ktail := by
        have := le_max_right (2 * Mf) (Mdf * Cb + Mdf)
        dsimp [Ktail]; linarith
      calc ker w * ‖G1 (x, w)‖
          ≤ ker w * ((Mdf * Cb + Mdf) * Real.sqrt (1 + ‖w‖ ^ 2)) :=
            mul_le_mul_of_nonneg_left hG1_le (hker_nn w)
        _ = (Mdf * Cb + Mdf) * Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) := by
            dsimp [ker]; field_simp [hpos.ne']
        _ ≤ Ktail * Real.exp (-lam * (Real.sqrt (1 + ‖w‖ ^ 2) - 1)) :=
            mul_le_mul_of_nonneg_right hK_ge (Real.exp_nonneg _)
    have hG1_cont_w : Continuous (fun w => G1 (x, w)) :=
      hG1_cont.comp (continuous_const.prodMk continuous_id)
    have hint_G1 : Integrable (fun w => ker w • G1 (x, w)) volume :=
      ((integrable_exp_neg_sub_one (n := n) hlam_pos).const_mul Ktail).mono'
        (hker_int.aestronglyMeasurable.smul hG1_cont_w.aestronglyMeasurable)
        (ae_of_all _ fun w => by
          rw [norm_smul, Real.norm_of_nonneg (hker_nn w)]
          exact hG1_tail w)
    have hfx : fderiv ℝ f x = (hypNormConst n lam)⁻¹ • ∫ w : Euclidean n, ker w • fderiv ℝ f x := by
      rw [integral_smul_const, smul_smul, hker_sum, one_smul]
    have hdiff_eq : fderiv ℝ (hypSmooth f lam) x - fderiv ℝ f x =
        (hypNormConst n lam)⁻¹ • ∫ w : Euclidean n, ker w • G1 (x, w) := by
      rw [hypSmooth_fderiv_boost hf_C1 hMf hMdf hlam_pos x]
      conv_lhs => rw [hfx]
      symm
      have hcomp_int : Integrable (fun w =>
          ker w • (fderiv ℝ f (boost x w)).comp (fderiv ℝ (fun z => boost z w) x)) volume := by
        refine (hint_G1.add (hker_int.smul_const (fderiv ℝ f x))).congr (ae_of_all _ fun w => ?_)
        simp only [Pi.add_apply, ker, G1, smul_sub, sub_add_cancel]
      have hsub_int : ∫ w : Euclidean n, ker w • G1 (x, w) =
          (∫ w : Euclidean n, ker w • (fderiv ℝ f (boost x w)).comp (fderiv ℝ (fun z => boost z w) x)) -
          ∫ w : Euclidean n, ker w • fderiv ℝ f x := by
        rw [← MeasureTheory.integral_sub hcomp_int (hker_int.smul_const (fderiv ℝ f x))]
        refine integral_congr_ae (ae_of_all _ fun w => ?_)
        dsimp only [G1]; rw [smul_sub]
      rw [hsub_int, smul_sub]
    rw [hdiff_eq]
    exact hypSmooth_avg_error_le hlam_pos hε hKtail_pos htail_lt (fun w => G1 (x, w))
      hG1_cont_w (fun w hw => (hsmall x hxC w hw).2) hG1_tail

end OMA.P_mo_108714_R3_H2

theorem OMA.solution : OMA.R_mo_108714_R3.H2 :=
  OMA.P_mo_108714_R3_H2.h2_proof
