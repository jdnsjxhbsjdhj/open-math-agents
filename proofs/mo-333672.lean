import OMAStatements.S_mo_333672

/-!
# Complete Proof of MO 333672: Capacity Deficit Equivalences and Non-Equivalence

Source: https://mathoverflow.net/questions/333672

We establish exact Fourier-energy identities for the three rotation-invariant circle avatars
(`Cap1`, `Cap2Per`, `Cap3`) using Poisson regularization, Fatou's lemma, and a 4-line
integration-by-parts recurrence for the Fourier coefficients of `|e^{iθ} - 1|^{-1/2}`.
Comparing their positive-frequency Fourier weights immediately proves both capacity equivalence
and universal capacity-deficit equivalence for `Cap1`, `Cap2Per`, and `Cap3` across all compact
subsets `E ⊆ [0, 2π]`. For the non-periodic interval kernel `Cap2Int`, we prove avatar
equivalence `Cap2Per E ≤ Cap2Int E ≤ 4 Cap3 E` and refute deficit equivalence on single closed
arcs `E_ε = [ε, 2π - ε]` via exact affine scale-invariance of the interior Riesz energy.
-/

namespace Mo333672Proof

open MeasureTheory ENNReal Filter Topology OMA.S_mo_333672

/-! ## Section 1: Chordal distance, real Fourier moments, and the Poisson kernel -/

private lemma exp_I_re (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).re = Real.cos x := by
  rw [Complex.exp_re]; simp

private lemma exp_I_im (x : ℝ) : (Complex.exp (Complex.I * (x : ℂ))).im = Real.sin x := by
  rw [Complex.exp_im]; simp

private lemma circleDist_sq (s t : ℝ) :
    circleDist s t ^ 2 = 2 - 2 * Real.cos (s - t) := by
  unfold circleDist
  rw [Complex.norm_eq_sqrt_sq_add_sq]
  have hnn : 0 ≤ (Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))).re ^ 2 +
      (Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))).im ^ 2 := by
    positivity
  rw [Real.sq_sqrt hnn]
  simp only [Complex.sub_re, Complex.sub_im, exp_I_re, exp_I_im]
  have h1 := Real.sin_sq_add_cos_sq s
  have h2 := Real.sin_sq_add_cos_sq t
  have h3 := Real.cos_sub s t
  nlinarith

private lemma circleDist_eq_two_abs_sin (s t : ℝ) :
    circleDist s t = 2 * |Real.sin ((s - t) / 2)| := by
  have hsq : circleDist s t ^ 2 = (2 * |Real.sin ((s - t) / 2)|) ^ 2 := by
    rw [circleDist_sq, mul_pow, sq_abs]
    have hcos : Real.cos (s - t) = 1 - 2 * Real.sin ((s - t) / 2) ^ 2 := by
      have h := Real.cos_two_mul ((s - t) / 2)
      have hsc := Real.sin_sq_add_cos_sq ((s - t) / 2)
      have h2 : 2 * ((s - t) / 2) = s - t := by ring
      rw [h2] at h
      linarith
    linarith
  have h1 : 0 ≤ circleDist s t := norm_nonneg _
  have h2 : 0 ≤ 2 * |Real.sin ((s - t) / 2)| := by positivity
  nlinarith [sq_nonneg (circleDist s t - 2 * |Real.sin ((s - t) / 2)|)]

private lemma circleDist_nonneg (s t : ℝ) : 0 ≤ circleDist s t :=
  norm_nonneg _

private lemma circleDist_le_two (s t : ℝ) : circleDist s t ≤ 2 := by
  rw [circleDist_eq_two_abs_sin]
  have := Real.abs_sin_le_one ((s - t) / 2)
  linarith

private lemma circleDist_le_abs_sub (s t : ℝ) : circleDist s t ≤ |s - t| := by
  rw [circleDist_eq_two_abs_sin]
  have h := Real.abs_sin_le_abs (x := (s - t) / 2)
  rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2)] at h
  linarith

private lemma circleDist_comm (s t : ℝ) : circleDist s t = circleDist t s := by
  unfold circleDist; exact norm_sub_rev _ _

private lemma circleDist_triangle (s t u : ℝ) :
    circleDist s u ≤ circleDist s t + circleDist t u := by
  unfold circleDist
  calc ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (u : ℂ))‖
      = ‖(Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))) +
          (Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (u : ℂ)))‖ := by
        congr 1; ring
    _ ≤ ‖Complex.exp (Complex.I * (s : ℂ)) - Complex.exp (Complex.I * (t : ℂ))‖ +
        ‖Complex.exp (Complex.I * (t : ℂ)) - Complex.exp (Complex.I * (u : ℂ))‖ :=
        norm_add_le _ _

private lemma circleDist_sub_zero (s t : ℝ) : circleDist s t = circleDist (s - t) 0 := by
  rw [circleDist_eq_two_abs_sin, circleDist_eq_two_abs_sin, sub_zero]

private lemma circleDist_periodic_left (s t : ℝ) :
    circleDist (s + 2 * Real.pi) t = circleDist s t := by
  rw [circleDist_eq_two_abs_sin, circleDist_eq_two_abs_sin]
  have h : (s + 2 * Real.pi - t) / 2 = (s - t) / 2 + Real.pi := by ring
  rw [h, Real.sin_add_pi, abs_neg]

private lemma circleDist_neg_zero (θ : ℝ) : circleDist (-θ) 0 = circleDist θ 0 := by
  rw [circleDist_eq_two_abs_sin, circleDist_eq_two_abs_sin]
  simp [neg_div, Real.sin_neg]

private lemma circleDist_eq_zero_iff (s t : ℝ) :
    circleDist s t = 0 ↔ Real.sin ((s - t) / 2) = 0 := by
  rw [circleDist_eq_two_abs_sin]
  constructor
  · intro h; exact abs_eq_zero.mp (by linarith)
  · intro h; simp [h]

private lemma continuous_circleDist : Continuous (fun p : ℝ × ℝ => circleDist p.1 p.2) := by
  unfold circleDist
  exact ((Complex.continuous_exp.comp
    (continuous_const.mul (Complex.continuous_ofReal.comp continuous_fst))).sub
    (Complex.continuous_exp.comp
      (continuous_const.mul (Complex.continuous_ofReal.comp continuous_snd)))).norm

private lemma measurable_logKernel : Measurable (fun p : ℝ × ℝ => logKernel p.1 p.2) := by
  unfold logKernel
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_eq_fun continuous_circleDist.measurable measurable_const
  · exact ENNReal.measurable_ofReal.comp
      (Real.measurable_log.comp (measurable_const.div continuous_circleDist.measurable))

private lemma measurable_rieszPerKernel :
    Measurable (fun p : ℝ × ℝ => rieszPerKernel p.1 p.2) := by
  unfold rieszPerKernel
  refine Measurable.ite ?_ measurable_const ?_
  · exact measurableSet_eq_fun continuous_circleDist.measurable measurable_const
  · exact ENNReal.measurable_ofReal.comp
      ((Real.continuous_sqrt.measurable.comp continuous_circleDist.measurable).inv)

private lemma measurable_rieszIntKernel :
    Measurable (fun p : ℝ × ℝ => rieszIntKernel p.1 p.2) := by
  unfold rieszIntKernel
  have hsub : Measurable (fun p : ℝ × ℝ => |p.2 - p.1|) :=
    (continuous_snd.sub continuous_fst).abs.measurable
  refine Measurable.ite (measurableSet_eq_fun hsub measurable_const) measurable_const ?_
  exact ENNReal.measurable_ofReal.comp ((Real.continuous_sqrt.measurable.comp hsub).inv)

private lemma measurableSet_fullCircle : MeasurableSet fullCircle :=
  measurableSet_Icc

private lemma isCompact_fullCircle : IsCompact fullCircle :=
  isCompact_Icc

private lemma isFiniteMeasure_volume_fullCircle :
    IsFiniteMeasure (volume.restrict fullCircle) :=
  ⟨by rw [Measure.restrict_apply_univ, fullCircle, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩

private lemma integral_tsum_of_dom_mul {μ : Measure ℝ} {S : Set ℝ}
    (hS_meas : MeasurableSet S)
    {f : ℕ → ℝ → ℝ} {c : ℕ → ℝ} {g : ℝ → ℝ}
    (hc : Summable c) (hc_nn : ∀ k, 0 ≤ c k)
    (hg_int : IntegrableOn g S μ) (hg_nn : ∀ x, x ∈ S → 0 ≤ g x)
    (hf_int : ∀ k, IntegrableOn (f k) S μ)
    (hf_bound : ∀ k x, x ∈ S → ‖f k x‖ ≤ c k * g x) :
    ∫ x in S, (∑' k, f k x) ∂μ = ∑' k, ∫ x in S, f k x ∂μ := by
  let F : ℕ → ℝ → ℝ := fun N x => ∑ k ∈ Finset.range N, f k x
  have hF_tendsto : Tendsto (fun N => ∫ x in S, F N x ∂μ) atTop
      (𝓝 (∫ x in S, (∑' k, f k x) ∂μ)) := by
    refine tendsto_integral_of_dominated_convergence (fun x => (∑' k, c k) * g x)
      (fun N => Finset.aestronglyMeasurable_fun_sum _ fun k _ => (hf_int k).aestronglyMeasurable)
      (hg_int.const_mul _) (fun N => ?_) ?_
    · filter_upwards [ae_restrict_mem hS_meas] with x hx
      calc ‖F N x‖ ≤ ∑ k ∈ Finset.range N, ‖f k x‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ Finset.range N, c k * g x := Finset.sum_le_sum fun k _ => hf_bound k x hx
        _ = (∑ k ∈ Finset.range N, c k) * g x := (Finset.sum_mul _ _ _).symm
        _ ≤ (∑' k, c k) * g x := mul_le_mul_of_nonneg_right
            (hc.sum_le_tsum (Finset.range N) (fun k _ => hc_nn k)) (hg_nn x hx)
    · filter_upwards [ae_restrict_mem hS_meas] with x hx
      have hsum : Summable (fun k => f k x) :=
        Summable.of_norm (Summable.of_nonneg_of_le (fun k => norm_nonneg _)
          (fun k => hf_bound k x hx) (hc.mul_right (g x)))
      exact hsum.hasSum.tendsto_sum_nat
  have hF_eq : ∀ N, ∫ x in S, F N x ∂μ = ∑ k ∈ Finset.range N, ∫ x in S, f k x ∂μ :=
    fun N => integral_finsetSum _ fun k _ => hf_int k
  have hsum_int : Summable (fun k => ∫ x in S, f k x ∂μ) := by
    refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
      (hc.mul_right (∫ x in S, g x ∂μ)))
    calc ‖∫ x in S, f k x ∂μ‖
        ≤ ∫ x in S, ‖f k x‖ ∂μ := norm_integral_le_integral_norm _
      _ ≤ ∫ x in S, c k * g x ∂μ := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
            (hg_int.const_mul _) ?_
          filter_upwards [ae_restrict_mem hS_meas] with x hx
          exact hf_bound k x hx
      _ = c k * ∫ x in S, g x ∂μ := integral_const_mul _ _
  have hF_tendsto2 : Tendsto (fun N => ∫ x in S, F N x ∂μ) atTop
      (𝓝 (∑' k, ∫ x in S, f k x ∂μ)) := by
    simp_rw [hF_eq]
    exact hsum_int.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hF_tendsto hF_tendsto2

private lemma integral_tsum_of_uniform_bound {μ : Measure ℝ} {S : Set ℝ}
    (hS_meas : MeasurableSet S) (hμ : μ S ≠ ⊤)
    {f : ℕ → ℝ → ℝ} {c : ℕ → ℝ} (hc : Summable c) (hc_nn : ∀ k, 0 ≤ c k)
    (hf_int : ∀ k, IntegrableOn (f k) S μ)
    (hf_bound : ∀ k x, x ∈ S → ‖f k x‖ ≤ c k) :
    ∫ x in S, (∑' k, f k x) ∂μ = ∑' k, ∫ x in S, f k x ∂μ := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa [Measure.restrict_apply_univ] using hμ.lt_top⟩
  exact integral_tsum_of_dom_mul hS_meas hc hc_nn (integrable_const (1 : ℝ))
    (fun _ _ => zero_le_one) hf_int (fun k x hx => by simpa using hf_bound k x hx)

/-- Real cosine Fourier moment of a measure on `[0, 2π]`. -/
private noncomputable def muCos (μ : Measure ℝ) (k : ℕ) : ℝ :=
  ∫ s in fullCircle, Real.cos ((k : ℝ) * s) ∂μ

/-- Real sine Fourier moment of a measure on `[0, 2π]`. -/
private noncomputable def muSin (μ : Measure ℝ) (k : ℕ) : ℝ :=
  ∫ s in fullCircle, Real.sin ((k : ℝ) * s) ∂μ

/-- Squared amplitude of the `k`-th Fourier moment of `μ` on `[0, 2π]`. -/
private noncomputable def muModeSq (μ : Measure ℝ) (k : ℕ) : ℝ :=
  muCos μ k ^ 2 + muSin μ k ^ 2

private lemma muModeSq_nonneg (μ : Measure ℝ) (k : ℕ) : 0 ≤ muModeSq μ k := by
  unfold muModeSq; positivity

private lemma muModeSq_zero (μ : Measure ℝ) [IsFiniteMeasure μ] :
    muModeSq μ 0 = (μ fullCircle).toReal ^ 2 := by
  simp [muModeSq, muCos, muSin, Measure.real]

private lemma abs_muCos_le (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) :
    |muCos μ k| ≤ (μ fullCircle).toReal := by
  unfold muCos
  calc |∫ s in fullCircle, Real.cos ((k : ℝ) * s) ∂μ|
      ≤ ∫ s in fullCircle, |Real.cos ((k : ℝ) * s)| ∂μ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun s => Real.cos ((k : ℝ) * s))
    _ ≤ ∫ _ in fullCircle, (1 : ℝ) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const 1) (ae_of_all _ fun s => Real.abs_cos_le_one _)
    _ = (μ fullCircle).toReal := by simp [Measure.real]

private lemma abs_muSin_le (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) :
    |muSin μ k| ≤ (μ fullCircle).toReal := by
  unfold muSin
  calc |∫ s in fullCircle, Real.sin ((k : ℝ) * s) ∂μ|
      ≤ ∫ s in fullCircle, |Real.sin ((k : ℝ) * s)| ∂μ := by
        simpa [Real.norm_eq_abs] using
          norm_integral_le_integral_norm (fun s => Real.sin ((k : ℝ) * s))
    _ ≤ ∫ _ in fullCircle, (1 : ℝ) ∂μ :=
        integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
          (integrable_const 1) (ae_of_all _ fun s => Real.abs_sin_le_one _)
    _ = (μ fullCircle).toReal := by simp [Measure.real]

private lemma muModeSq_le (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) :
    muModeSq μ k ≤ 2 * (μ fullCircle).toReal ^ 2 := by
  have h1 : muCos μ k ^ 2 ≤ (μ fullCircle).toReal ^ 2 := by
    rw [← sq_abs (muCos μ k)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_muCos_le μ k) 2
  have h2 : muSin μ k ^ 2 ≤ (μ fullCircle).toReal ^ 2 := by
    rw [← sq_abs (muSin μ k)]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_muSin_le μ k) 2
  unfold muModeSq; linarith

private lemma integral_cos_sub_eq_linear (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) (t : ℝ) :
    ∫ s in fullCircle, Real.cos ((k : ℝ) * (s - t)) ∂μ =
      muCos μ k * Real.cos ((k : ℝ) * t) + muSin μ k * Real.sin ((k : ℝ) * t) := by
  have heq : (fun s => Real.cos ((k : ℝ) * (s - t))) =
      fun s => Real.cos ((k : ℝ) * s) * Real.cos ((k : ℝ) * t) +
        Real.sin ((k : ℝ) * s) * Real.sin ((k : ℝ) * t) := by
    funext s; rw [mul_sub, Real.cos_sub]
  rw [heq]
  have hi1 : IntegrableOn (fun s => Real.cos ((k : ℝ) * s) * Real.cos ((k : ℝ) * t))
      fullCircle μ :=
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).mul
      continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun s => Real.sin ((k : ℝ) * s) * Real.sin ((k : ℝ) * t))
      fullCircle μ :=
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).mul
      continuous_const).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_add hi1 hi2, integral_mul_const, integral_mul_const]
  rfl

private lemma integral_cos_sub_eq_muModeSq (μ : Measure ℝ) [IsFiniteMeasure μ] (k : ℕ) :
    ∫ t in fullCircle, (∫ s in fullCircle, Real.cos ((k : ℝ) * (s - t)) ∂μ) ∂μ =
      muModeSq μ k := by
  simp_rw [integral_cos_sub_eq_linear μ k]
  have hi1 : IntegrableOn (fun t => muCos μ k * Real.cos ((k : ℝ) * t)) fullCircle μ :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun t => muSin μ k * Real.sin ((k : ℝ) * t)) fullCircle μ :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  unfold muModeSq muCos muSin; ring

private lemma volume_fullCircle : volume fullCircle = ENNReal.ofReal (2 * Real.pi) := by
  simp [fullCircle, Real.volume_Icc]

private lemma volume_fullCircle_ne_top : volume fullCircle ≠ ⊤ := by
  rw [volume_fullCircle]; exact ENNReal.ofReal_ne_top

private lemma integral_cos_nat_mul_fullCircle (m : ℕ) (hm : 0 < m) :
    ∫ θ in fullCircle, Real.cos ((m : ℝ) * θ) = 0 := by
  rw [fullCircle, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => Real.sin ((m : ℝ) * t) / (m : ℝ)) (Real.cos ((m : ℝ) * x)) x := by
    intro x _
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have h := ((Real.hasDerivAt_sin ((m : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (m : ℝ))).div_const (m : ℝ)
    exact h.congr_deriv (by simp [hm0])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have hsin : Real.sin ((m : ℝ) * (2 * Real.pi)) = 0 := by
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
    exact Real.sin_nat_mul_pi (2 * m)
  simp [hsin]

private lemma integral_sin_nat_mul_fullCircle (m : ℕ) (hm : 0 < m) :
    ∫ θ in fullCircle, Real.sin ((m : ℝ) * θ) = 0 := by
  rw [fullCircle, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
      HasDerivAt (fun t => -Real.cos ((m : ℝ) * t) / (m : ℝ)) (Real.sin ((m : ℝ) * x)) x := by
    intro x _
    have hm0 : (m : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    have h := (((Real.hasDerivAt_cos ((m : ℝ) * x)).comp x
      ((hasDerivAt_id x).const_mul (m : ℝ))).neg).div_const (m : ℝ)
    exact h.congr_deriv (by simp [hm0])
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
  have hcos : Real.cos ((m : ℝ) * (2 * Real.pi)) = 1 := by
    rw [show (m : ℝ) * (2 * Real.pi) = ((2 * m : ℕ) : ℝ) * Real.pi by push_cast; ring]
    rw [Real.cos_nat_mul_pi]; simp
  simp [hcos]

private lemma integral_cos_sub_fullCircle (m : ℕ) (hm : 0 < m) (t : ℝ) :
    ∫ u in fullCircle, Real.cos ((m : ℝ) * (t - u)) = 0 := by
  have heq : (fun u => Real.cos ((m : ℝ) * (t - u))) =
      fun u => Real.cos ((m : ℝ) * t) * Real.cos ((m : ℝ) * u) +
        Real.sin ((m : ℝ) * t) * Real.sin ((m : ℝ) * u) := by
    funext u; rw [mul_sub, Real.cos_sub]
  rw [heq]
  have hi1 : IntegrableOn (fun u => Real.cos ((m : ℝ) * t) * Real.cos ((m : ℝ) * u))
      fullCircle volume :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun u => Real.sin ((m : ℝ) * t) * Real.sin ((m : ℝ) * u))
      fullCircle volume :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_cos_nat_mul_fullCircle m hm, integral_sin_nat_mul_fullCircle m hm]
  ring

private lemma integral_cos_mul_cos_fullCircle (m n : ℕ) :
    ∫ θ in fullCircle, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      if m = n then (if m = 0 then 2 * Real.pi else Real.pi) else 0 := by
  have hprod : ∀ θ, Real.cos ((m : ℝ) * θ) * Real.cos ((n : ℝ) * θ) =
      (1 / 2 : ℝ) * Real.cos ((((m + n : ℕ) : ℝ)) * θ) +
      (1 / 2 : ℝ) * Real.cos ((((m - n : ℤ) : ℝ)) * θ) := by
    intro θ
    have h1 := Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h2 := Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
    have ha : (m : ℝ) * θ + (n : ℝ) * θ = ((m + n : ℕ) : ℝ) * θ := by push_cast; ring
    have hb : (m : ℝ) * θ - (n : ℝ) * θ = ((m - n : ℤ) : ℝ) * θ := by push_cast; ring
    rw [ha] at h1; rw [hb] at h2; linarith
  simp_rw [hprod]
  have hi1 : IntegrableOn (fun θ => (1 / 2 : ℝ) * Real.cos (((m + n : ℕ) : ℝ) * θ))
      fullCircle volume :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun θ => (1 / 2 : ℝ) * Real.cos (((m - n : ℤ) : ℝ) * θ))
      fullCircle volume :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
  have hsub : ∫ θ in fullCircle, Real.cos (((m - n : ℤ) : ℝ) * θ) =
      if m = n then 2 * Real.pi else 0 := by
    by_cases hmn : m = n
    · subst hmn
      simp [fullCircle, Measure.real, Real.pi_pos.le]
    · simp only [hmn, ↓reduceIte]
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have heq : ∀ θ, Real.cos (((m - n : ℤ) : ℝ) * θ) =
            Real.cos (((n - m : ℕ) : ℝ) * θ) := by
          intro θ
          rw [← Real.cos_neg]
          congr 1
          rw [Nat.cast_sub hlt.le]; push_cast; ring
        simp_rw [heq]
        exact integral_cos_nat_mul_fullCircle (n - m) (Nat.sub_pos_of_lt hlt)
      · have heq : ∀ θ, Real.cos (((m - n : ℤ) : ℝ) * θ) =
            Real.cos (((m - n : ℕ) : ℝ) * θ) := by
          intro θ; congr 1; rw [Nat.cast_sub hgt.le]; push_cast; ring
        simp_rw [heq]
        exact integral_cos_nat_mul_fullCircle (m - n) (Nat.sub_pos_of_lt hgt)
  rw [hsub]
  by_cases hmn : m = n
  · subst hmn
    by_cases hm0 : m = 0
    · subst hm0
      simp [fullCircle, Measure.real, Real.pi_pos.le]; ring
    · simp only [↓reduceIte, hm0]
      rw [integral_cos_nat_mul_fullCircle (m + m) (by omega)]; ring
  · simp only [hmn, ↓reduceIte]
    rw [integral_cos_nat_mul_fullCircle (m + n) (by omega)]; ring

private lemma integral_sin_mul_sin_fullCircle (m n : ℕ) :
    ∫ θ in fullCircle, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      if m = n then (if m = 0 then 0 else Real.pi) else 0 := by
  have hprod : ∀ θ, Real.sin ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      (1 / 2 : ℝ) * Real.cos ((((m - n : ℤ) : ℝ)) * θ) -
      (1 / 2 : ℝ) * Real.cos ((((m + n : ℕ) : ℝ)) * θ) := by
    intro θ
    have h1 := Real.cos_add ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h2 := Real.cos_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
    have ha : (m : ℝ) * θ + (n : ℝ) * θ = ((m + n : ℕ) : ℝ) * θ := by push_cast; ring
    have hb : (m : ℝ) * θ - (n : ℝ) * θ = ((m - n : ℤ) : ℝ) * θ := by push_cast; ring
    rw [ha] at h1; rw [hb] at h2; linarith
  simp_rw [hprod]
  have hi1 : IntegrableOn (fun θ => (1 / 2 : ℝ) * Real.cos (((m - n : ℤ) : ℝ) * θ))
      fullCircle volume :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun θ => (1 / 2 : ℝ) * Real.cos (((m + n : ℕ) : ℝ) * θ))
      fullCircle volume :=
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
  have hsub : ∫ θ in fullCircle, Real.cos (((m - n : ℤ) : ℝ) * θ) =
      if m = n then 2 * Real.pi else 0 := by
    by_cases hmn : m = n
    · subst hmn; simp [fullCircle, Measure.real, Real.pi_pos.le]
    · simp only [hmn, ↓reduceIte]
      rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have heq : ∀ θ, Real.cos (((m - n : ℤ) : ℝ) * θ) =
            Real.cos (((n - m : ℕ) : ℝ) * θ) := by
          intro θ; rw [← Real.cos_neg]; congr 1; rw [Nat.cast_sub hlt.le]; push_cast; ring
        simp_rw [heq]
        exact integral_cos_nat_mul_fullCircle (n - m) (Nat.sub_pos_of_lt hlt)
      · have heq : ∀ θ, Real.cos (((m - n : ℤ) : ℝ) * θ) =
            Real.cos (((m - n : ℕ) : ℝ) * θ) := by
          intro θ; congr 1; rw [Nat.cast_sub hgt.le]; push_cast; ring
        simp_rw [heq]
        exact integral_cos_nat_mul_fullCircle (m - n) (Nat.sub_pos_of_lt hgt)
  rw [hsub]
  by_cases hmn : m = n
  · subst hmn
    by_cases hm0 : m = 0
    · subst hm0; simp [fullCircle, Measure.real, Real.pi_pos.le]
    · simp only [↓reduceIte, hm0]
      rw [integral_cos_nat_mul_fullCircle (m + m) (by omega)]; ring
  · simp only [hmn, ↓reduceIte]
    rw [integral_cos_nat_mul_fullCircle (m + n) (by omega)]; ring

private lemma integral_cos_mul_sin_fullCircle (m n : ℕ) :
    ∫ θ in fullCircle, Real.cos ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) = 0 := by
  have hprod : ∀ θ, Real.cos ((m : ℝ) * θ) * Real.sin ((n : ℝ) * θ) =
      (1 / 2 : ℝ) * Real.sin ((((m + n : ℕ) : ℝ)) * θ) -
      (1 / 2 : ℝ) * Real.sin ((((m - n : ℤ) : ℝ)) * θ) := by
    intro θ
    have h1 := Real.sin_add ((m : ℝ) * θ) ((n : ℝ) * θ)
    have h2 := Real.sin_sub ((m : ℝ) * θ) ((n : ℝ) * θ)
    have ha : (m : ℝ) * θ + (n : ℝ) * θ = ((m + n : ℕ) : ℝ) * θ := by push_cast; ring
    have hb : (m : ℝ) * θ - (n : ℝ) * θ = ((m - n : ℤ) : ℝ) * θ := by push_cast; ring
    rw [ha] at h1; rw [hb] at h2; linarith
  simp_rw [hprod]
  have hi1 : IntegrableOn (fun θ => (1 / 2 : ℝ) * Real.sin (((m + n : ℕ) : ℝ) * θ))
      fullCircle volume :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun θ => (1 / 2 : ℝ) * Real.sin (((m - n : ℤ) : ℝ) * θ))
      fullCircle volume :=
    (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact isCompact_Icc
  rw [integral_sub hi1 hi2, integral_const_mul, integral_const_mul]
  have h1 : ∫ θ in fullCircle, Real.sin (((m + n : ℕ) : ℝ) * θ) = 0 := by
    by_cases h0 : m + n = 0
    · simp [h0]
    · exact integral_sin_nat_mul_fullCircle (m + n) (Nat.pos_of_ne_zero h0)
  have h2 : ∫ θ in fullCircle, Real.sin (((m - n : ℤ) : ℝ) * θ) = 0 := by
    by_cases hmn : m = n
    · subst hmn; simp
    · rcases lt_or_gt_of_ne hmn with hlt | hgt
      · have heq : ∀ θ, Real.sin (((m - n : ℤ) : ℝ) * θ) =
            -Real.sin (((n - m : ℕ) : ℝ) * θ) := by
          intro θ; rw [← Real.sin_neg]; congr 1; rw [Nat.cast_sub hlt.le]; push_cast; ring
        simp_rw [heq, integral_neg, integral_sin_nat_mul_fullCircle (n - m) (Nat.sub_pos_of_lt hlt)]
        ring
      · have heq : ∀ θ, Real.sin (((m - n : ℤ) : ℝ) * θ) =
            Real.sin (((m - n : ℕ) : ℝ) * θ) := by
          intro θ; congr 1; rw [Nat.cast_sub hgt.le]; push_cast; ring
        simp_rw [heq]
        exact integral_sin_nat_mul_fullCircle (m - n) (Nat.sub_pos_of_lt hgt)
  rw [h1, h2]; ring

/-- The Poisson kernel `P_r(θ) = (1 - r²) / (1 - 2r cos θ + r²)` for `0 ≤ r < 1`. -/
private noncomputable def poissonK (r θ : ℝ) : ℝ :=
  (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)

private lemma poissonDenom_eq (r θ : ℝ) :
    1 - 2 * r * Real.cos θ + r ^ 2 = (1 - r) ^ 2 + r * circleDist θ 0 ^ 2 := by
  rw [circleDist_sq, sub_zero]; ring

private lemma poissonDenom_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < 1 - 2 * r * Real.cos θ + r ^ 2 := by
  rw [poissonDenom_eq]
  have h1 : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
  have h2 : 0 ≤ r * circleDist θ 0 ^ 2 := by positivity
  linarith

private lemma poissonK_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < poissonK r θ :=
  div_pos (by nlinarith) (poissonDenom_pos hr0 hr1 θ)

private lemma poissonK_le_bound {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    poissonK r θ ≤ (1 + r) / (1 - r) := by
  unfold poissonK
  have h1r : 0 < 1 - r := by linarith
  have hden : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos θ + r ^ 2 := by
    rw [poissonDenom_eq]; linarith [mul_nonneg hr0 (sq_nonneg (circleDist θ 0))]
  calc (1 - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2)
      ≤ (1 - r ^ 2) / (1 - r) ^ 2 :=
        div_le_div_of_nonneg_left (by nlinarith) (sq_pos_of_pos h1r) hden
    _ = (1 + r) / (1 - r) := by
        rw [div_eq_div_iff (pow_ne_zero 2 h1r.ne') h1r.ne']; ring

private lemma poissonK_tail_le {r δ : ℝ} (hr : (1 / 2 : ℝ) ≤ r) (hr1 : r < 1)
    (hδ : 0 < δ) {t u : ℝ} (hdist : δ ≤ circleDist t u) :
    poissonK r (t - u) ≤ 4 * (1 - r) / δ ^ 2 := by
  unfold poissonK
  have hden : (1 / 2 : ℝ) * δ ^ 2 ≤ 1 - 2 * r * Real.cos (t - u) + r ^ 2 := by
    rw [poissonDenom_eq, ← circleDist_sub_zero]
    have h1 : 0 ≤ (1 - r) ^ 2 := sq_nonneg _
    have h2 : δ ^ 2 ≤ circleDist t u ^ 2 := pow_le_pow_left₀ hδ.le hdist 2
    nlinarith
  have hnum : 1 - r ^ 2 ≤ 2 * (1 - r) := by nlinarith
  have hpos : 0 < (1 / 2 : ℝ) * δ ^ 2 := by positivity
  calc (1 - r ^ 2) / (1 - 2 * r * Real.cos (t - u) + r ^ 2)
      ≤ (2 * (1 - r)) / ((1 / 2 : ℝ) * δ ^ 2) :=
        div_le_div₀ (by linarith) hnum hpos hden
    _ = 4 * (1 - r) / δ ^ 2 := by ring

private lemma continuous_poissonK_sub {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    Continuous (fun u => poissonK r (t - u)) := by
  unfold poissonK
  refine continuous_const.div ?_ (fun u => (poissonDenom_pos hr0 hr1 (t - u)).ne')
  exact (continuous_const.sub (continuous_const.mul
    (Real.continuous_cos.comp (continuous_const.sub continuous_id)))).add continuous_const

private lemma continuous_poissonK_prod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun p : ℝ × ℝ => poissonK r (p.1 - p.2)) := by
  unfold poissonK
  refine continuous_const.div ?_ (fun p => (poissonDenom_pos hr0 hr1 (p.1 - p.2)).ne')
  exact (continuous_const.sub (continuous_const.mul
    (Real.continuous_cos.comp (continuous_fst.sub continuous_snd)))).add continuous_const

private lemma hasSum_poissonK {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    HasSum (fun k : ℕ => r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * θ))
      ((poissonK r θ - 1) / 2) := by
  set z : ℂ := (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ))
  have hz : ‖z‖ < 1 := by
    simp only [z, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hr0,
      Complex.norm_exp_I_mul_ofReal, mul_one]
    exact hr1
  have hgeom : HasSum (fun k : ℕ => z ^ (k + 1)) (z * (1 - z)⁻¹) := by
    have h0 := hasSum_geometric_of_norm_lt_one hz
    have h1 := h0.mul_left z
    simpa [pow_succ'] using h1
  have hre : HasSum (fun k : ℕ => (z ^ (k + 1)).re) (z * (1 - z)⁻¹).re :=
    Complex.reCLM.hasSum hgeom
  have hterm : ∀ k : ℕ, (z ^ (k + 1)).re = r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * θ) := by
    intro k
    have hpow : z ^ (k + 1) = ((r ^ (k + 1) : ℝ) : ℂ) *
        Complex.exp (Complex.I * (((k + 1 : ℕ) : ℝ) * θ : ℝ)) := by
      simp only [z, mul_pow, ← Complex.exp_nat_mul]
      push_cast; ring_nf
    rw [hpow, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, exp_I_re]
    push_cast; ring
  have hval : (z * (1 - z)⁻¹).re = (poissonK r θ - 1) / 2 := by
    have hden : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := poissonDenom_pos hr0 hr1 θ
    have h1z : (1 - z).re = 1 - r * Real.cos θ := by
      simp [z, exp_I_re, exp_I_im]
    have h1zi : (1 - z).im = -r * Real.sin θ := by
      simp [z, exp_I_re, exp_I_im]
    have hns : Complex.normSq (1 - z) = 1 - 2 * r * Real.cos θ + r ^ 2 := by
      rw [Complex.normSq_apply, h1z, h1zi]
      have hsc := Real.sin_sq_add_cos_sq θ
      nlinarith
    rw [Complex.mul_re, Complex.inv_re, Complex.inv_im, hns, h1z, h1zi]
    have hzr : z.re = r * Real.cos θ := by simp [z, exp_I_re, exp_I_im]
    have hzi : z.im = r * Real.sin θ := by simp [z, exp_I_re, exp_I_im]
    rw [hzr, hzi, poissonK]
    have hsc := Real.sin_sq_add_cos_sq θ
    have hden_ne : 1 - 2 * r * Real.cos θ + r ^ 2 ≠ 0 := hden.ne'
    have hlhs : r * Real.cos θ * ((1 - r * Real.cos θ) / (1 - 2 * r * Real.cos θ + r ^ 2)) -
        r * Real.sin θ * (-(-r * Real.sin θ) / (1 - 2 * r * Real.cos θ + r ^ 2)) =
        (r * Real.cos θ - r ^ 2) / (1 - 2 * r * Real.cos θ + r ^ 2) := by
      rw [← mul_div_assoc, ← mul_div_assoc, ← sub_div]
      congr 1; nlinarith
    rw [hlhs, _root_.eq_div_iff two_ne_zero, div_mul_eq_mul_div, div_sub_one hden_ne,
      div_eq_div_iff hden_ne hden_ne]
    ring
  rw [hval] at hre
  exact hre.congr_fun fun k => (hterm k).symm

private lemma poissonK_eq_tsum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    poissonK r θ = 1 + 2 * ∑' k : ℕ, r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * θ) := by
  rw [(hasSum_poissonK hr0 hr1 θ).tsum_eq]; ring

private lemma integral_poissonK_fullCircle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ u in fullCircle, poissonK r (t - u) = 1 := by
  have := isFiniteMeasure_volume_fullCircle
  have hsum :
      ∫ u in fullCircle, (∑' k : ℕ, r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u))) = 0 := by
    have hf_int : ∀ k : ℕ, IntegrableOn
        (fun u => r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u))) fullCircle volume :=
      fun k => (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul
          (continuous_const.sub continuous_id)))).continuousOn.integrableOn_compact
        isCompact_fullCircle
    rw [integral_tsum_of_uniform_bound measurableSet_fullCircle volume_fullCircle_ne_top
      (f := fun k u => r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u)))
      ((summable_geometric_of_lt_one hr0 hr1).mul_left r)
      (fun k => by positivity) hf_int
      (fun k u _ => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _),
          pow_succ']
        exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _))]
    have h0 : ∀ k : ℕ, ∫ u in fullCircle, r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u)) = 0 := by
      intro k
      rw [integral_const_mul]
      have := integral_cos_sub_fullCircle (k + 1) (Nat.succ_pos k) t
      push_cast at this
      rw [this, mul_zero]
    simp [h0]
  have heq : (fun u => poissonK r (t - u)) =
      fun u => 1 + 2 * ∑' k : ℕ, r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u)) :=
    funext fun u => poissonK_eq_tsum hr0 hr1 (t - u)
  have hint_p : IntegrableOn (fun u => poissonK r (t - u)) fullCircle volume := by
    refine ContinuousOn.integrableOn_compact isCompact_fullCircle ?_
    refine (continuous_const.div ?_ (fun u => (poissonDenom_pos hr0 hr1 (t - u)).ne')).continuousOn
    exact (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.sub continuous_id)))).add continuous_const
  have hint_s : IntegrableOn (fun u => 2 * ∑' k : ℕ, r ^ (k + 1) *
      Real.cos ((k + 1 : ℝ) * (t - u))) fullCircle volume := by
    have hsub : (fun u => 2 * ∑' k : ℕ, r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u))) =
        fun u => poissonK r (t - u) - 1 := by
      funext u; rw [poissonK_eq_tsum hr0 hr1]; ring
    rw [hsub]
    exact hint_p.sub (integrable_const 1)
  rw [heq, integral_add (integrable_const 1) hint_s, integral_const_mul, hsum, mul_zero, add_zero,
    integral_const, smul_eq_mul, mul_one, Measure.real, Measure.restrict_apply_univ,
    volume_fullCircle, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  exact inv_mul_cancel₀ (by positivity)

private lemma lintegral_poissonK_fullCircle {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    ∫⁻ u in fullCircle, ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK r (t - u)) = 1 := by
  have hint : IntegrableOn (fun u => (2 * Real.pi)⁻¹ * poissonK r (t - u)) fullCircle volume := by
    refine ContinuousOn.integrableOn_compact isCompact_Icc ?_
    refine (continuous_const.mul (continuous_const.div ?_
      (fun u => (poissonDenom_pos hr0 hr1 (t - u)).ne'))).continuousOn
    exact (continuous_const.sub (continuous_const.mul
      (Real.continuous_cos.comp (continuous_const.sub continuous_id)))).add continuous_const
  rw [← ofReal_integral_eq_lintegral_ofReal hint
    (ae_of_all _ fun u => mul_nonneg (by positivity) (poissonK_pos hr0 hr1 _).le),
    integral_const_mul, integral_poissonK_fullCircle hr0 hr1 t, ENNReal.ofReal_one]

/-- Sequence `r_n = 1 - 1 / (n + 2) ∈ [1/2, 1)` converging to `1⁻`. -/
private noncomputable def rSeq (n : ℕ) : ℝ :=
  1 - 1 / ((n : ℝ) + 2)

private lemma rSeq_ge_half (n : ℕ) : (1 / 2 : ℝ) ≤ rSeq n := by
  unfold rSeq
  have h : (2 : ℝ) ≤ (n : ℝ) + 2 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hdiv : 1 / ((n : ℝ) + 2) ≤ 1 / 2 := one_div_le_one_div_of_le (by norm_num) h
  linarith

private lemma rSeq_nonneg (n : ℕ) : 0 ≤ rSeq n :=
  le_trans (by norm_num) (rSeq_ge_half n)

private lemma rSeq_pos (n : ℕ) : 0 < rSeq n :=
  lt_of_lt_of_le (by norm_num) (rSeq_ge_half n)

private lemma rSeq_lt_one (n : ℕ) : rSeq n < 1 := by
  unfold rSeq
  have h : (0 : ℝ) < 1 / ((n : ℝ) + 2) := by positivity
  linarith

private lemma tendsto_rSeq : Tendsto rSeq atTop (𝓝 (1 : ℝ)) := by
  have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 2)) atTop (𝓝 (0 : ℝ)) := by
    refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp (tendsto_add_atTop_nat 1)).congr
      fun n => ?_
    simp only [Function.comp_apply, Nat.cast_add, Nat.cast_one]; ring_nf
  have h2 : Tendsto (fun n : ℕ => (1 : ℝ) - 1 / ((n : ℝ) + 2)) atTop (𝓝 ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub h
  rw [sub_zero] at h2
  exact h2

private lemma exists_period_shift_dist_le {t u : ℝ} (ht : t ∈ fullCircle) (hu : u ∈ fullCircle) :
    ∃ k : ℤ, |(u + (k : ℝ) * (2 * Real.pi)) - t| ≤ (Real.pi / 2) * circleDist t u := by
  have ht0 : 0 ≤ t := ht.1
  have ht1 : t ≤ 2 * Real.pi := ht.2
  have hu0 : 0 ≤ u := hu.1
  have hu1 : u ≤ 2 * Real.pi := hu.2
  set x := (t - u) / 2
  have hx1 : -Real.pi ≤ x := by simp only [x]; linarith
  have hx2 : x ≤ Real.pi := by simp only [x]; linarith
  have hcd : circleDist t u = 2 * |Real.sin x| := circleDist_eq_two_abs_sin t u
  by_cases hmid : |x| ≤ Real.pi / 2
  · refine ⟨0, ?_⟩
    have hsin : (2 / Real.pi) * |x| ≤ |Real.sin x| := by
      rcases le_total 0 x with hx0 | hx0
      · rw [abs_of_nonneg hx0, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hx0 (by linarith))]
        exact Real.mul_le_sin hx0 (by rw [abs_of_nonneg hx0] at hmid; exact hmid)
      · have hnx : 0 ≤ -x := by linarith
        have hnx_le : -x ≤ Real.pi / 2 := by rw [abs_of_nonpos hx0] at hmid; exact hmid
        rw [abs_of_nonpos hx0, ← abs_neg, ← Real.sin_neg,
          abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hnx (by linarith))]
        exact Real.mul_le_sin hnx hnx_le
    rw [hcd]
    have hpi : 0 < Real.pi := Real.pi_pos
    have habs : |u + ((0 : ℤ) : ℝ) * (2 * Real.pi) - t| = 2 * |x| := by
      simp only [Int.cast_zero, zero_mul, add_zero, x]
      rw [abs_div, abs_of_pos (by norm_num : (0 : ℝ) < 2), abs_sub_comm]; ring
    rw [habs]
    have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ Real.pi)
    have hsimp : Real.pi * ((2 / Real.pi) * |x|) = 2 * |x| := by field_simp
    linarith
  · push Not at hmid
    rcases lt_or_ge 0 x with hxpos | hxneg
    · refine ⟨1, ?_⟩
      have hxgt : Real.pi / 2 < x := by rwa [abs_of_pos hxpos] at hmid
      have hy0 : 0 ≤ Real.pi - x := by linarith
      have hy1 : Real.pi - x ≤ Real.pi / 2 := by linarith
      have hsin : (2 / Real.pi) * (Real.pi - x) ≤ |Real.sin x| := by
        rw [← Real.sin_pi_sub, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith))]
        exact Real.mul_le_sin hy0 hy1
      rw [hcd]
      have habs : |u + ((1 : ℤ) : ℝ) * (2 * Real.pi) - t| = 2 * (Real.pi - x) := by
        have hval : u + ((1 : ℤ) : ℝ) * (2 * Real.pi) - t = 2 * (Real.pi - x) := by
          simp only [Int.cast_one, one_mul, x]; ring
        rw [hval, abs_of_nonneg (by linarith)]
      rw [habs]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ Real.pi)
      have hsimp : Real.pi * ((2 / Real.pi) * (Real.pi - x)) = 2 * (Real.pi - x) := by field_simp
      linarith
    · refine ⟨-1, ?_⟩
      have hxlt : x < -(Real.pi / 2) := by
        rw [abs_of_nonpos hxneg] at hmid; linarith
      have hy0 : 0 ≤ Real.pi + x := by linarith
      have hy1 : Real.pi + x ≤ Real.pi / 2 := by linarith
      have hsin : (2 / Real.pi) * (Real.pi + x) ≤ |Real.sin x| := by
        have h1 : |Real.sin x| = |Real.sin (Real.pi + x)| := by
          rw [add_comm, Real.sin_add_pi, abs_neg]
        rw [h1, abs_of_nonneg (Real.sin_nonneg_of_nonneg_of_le_pi hy0 (by linarith))]
        exact Real.mul_le_sin hy0 hy1
      rw [hcd]
      have habs : |u + ((-1 : ℤ) : ℝ) * (2 * Real.pi) - t| = 2 * (Real.pi + x) := by
        have hval : u + ((-1 : ℤ) : ℝ) * (2 * Real.pi) - t = -(2 * (Real.pi + x)) := by
          simp only [Int.cast_neg, Int.cast_one, x]; ring
        rw [hval, abs_neg, abs_of_nonneg (by linarith)]
      rw [habs]
      have hpi : 0 < Real.pi := Real.pi_pos
      have hmul := mul_le_mul_of_nonneg_left hsin (by positivity : (0 : ℝ) ≤ Real.pi)
      have hsimp : Real.pi * ((2 / Real.pi) * (Real.pi + x)) = 2 * (Real.pi + x) := by field_simp
      linarith

private lemma poissonK_rieszPer_liminf (s t : ℝ) :
    rieszPerKernel s t ≤
      liminf (fun n => ∫⁻ u in fullCircle,
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) *
          rieszPerKernel s u) atTop := by
  have hmain : ∀ b : ℝ≥0∞, b < rieszPerKernel s t →
      b ≤ liminf (fun n => ∫⁻ u in fullCircle,
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) *
          rieszPerKernel s u) atTop := by
    intro b hb
    by_cases hb0 : b = 0
    · subst hb0; exact zero_le
    have hb_top : b ≠ ⊤ := ne_top_of_lt hb
    set M : ℝ := b.toReal
    have hM_pos : 0 < M := ENNReal.toReal_pos hb0 hb_top
    have hb_eq : ENNReal.ofReal M = b := ENNReal.ofReal_toReal hb_top
    have hdist_lt : circleDist s t < (M ^ 2)⁻¹ := by
      unfold rieszPerKernel at hb
      split_ifs at hb with h0
      · rw [h0]; positivity
      · rw [← hb_eq] at hb
        have hcd_pos : 0 < circleDist s t := lt_of_le_of_ne (circleDist_nonneg s t) (Ne.symm h0)
        have hlt : M < (Real.sqrt (circleDist s t))⁻¹ :=
          (ENNReal.ofReal_lt_ofReal_iff (inv_pos.mpr (Real.sqrt_pos.mpr hcd_pos))).mp hb
        have hsq : Real.sqrt (circleDist s t) < M⁻¹ := by
          rw [lt_inv_comm₀ (Real.sqrt_pos.mpr hcd_pos) hM_pos]; exact hlt
        have hpow : circleDist s t < (M⁻¹) ^ 2 := by
          calc circleDist s t = (Real.sqrt (circleDist s t)) ^ 2 := (Real.sq_sqrt hcd_pos.le).symm
            _ < (M⁻¹) ^ 2 := pow_lt_pow_left₀ hsq (Real.sqrt_nonneg _) two_ne_zero
        simpa [inv_pow] using hpow
    set δ : ℝ := (M ^ 2)⁻¹ - circleDist s t
    have hδ_pos : 0 < δ := by linarith
    have hM_near : ∀ u, circleDist t u < δ → b ≤ rieszPerKernel s u := by
      intro u hu
      have hsu : circleDist s u < (M ^ 2)⁻¹ := by
        have htri := circleDist_triangle s t u
        linarith
      unfold rieszPerKernel
      split_ifs with h0
      · exact le_top
      · rw [← hb_eq]
        refine ENNReal.ofReal_le_ofReal ?_
        have hcd_pos : 0 < circleDist s u := lt_of_le_of_ne (circleDist_nonneg s u) (Ne.symm h0)
        have hsq : Real.sqrt (circleDist s u) ≤ M⁻¹ := by
          have h1 : Real.sqrt (circleDist s u) ≤ Real.sqrt ((M ^ 2)⁻¹) := Real.sqrt_le_sqrt hsu.le
          have h2 : Real.sqrt ((M ^ 2)⁻¹) = M⁻¹ := by
            rw [Real.sqrt_inv, Real.sqrt_sq hM_pos.le]
          linarith
        rw [le_inv_comm₀ hM_pos (Real.sqrt_pos.mpr hcd_pos)]
        exact hsq
    have hbound : ∀ n : ℕ,
        b * ENNReal.ofReal (1 - 4 * (1 - rSeq n) / δ ^ 2) ≤
        ∫⁻ u in fullCircle,
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) * rieszPerKernel s u := by
      intro n
      set A : Set ℝ := {u ∈ fullCircle | circleDist t u < δ}
      set B : Set ℝ := {u ∈ fullCircle | δ ≤ circleDist t u}
      have hA_meas : MeasurableSet A :=
        measurableSet_fullCircle.inter (measurableSet_lt
          (continuous_circleDist.comp (continuous_const.prodMk continuous_id)).measurable
          measurable_const)
      have hB_meas : MeasurableSet B :=
        measurableSet_fullCircle.inter (measurableSet_le measurable_const
          (continuous_circleDist.comp (continuous_const.prodMk continuous_id)).measurable)
      have hsplit : fullCircle = A ∪ B := by
        ext u; simp only [A, B, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · intro hu
          rcases lt_or_ge (circleDist t u) δ with h | h
          · exact Or.inl ⟨hu, h⟩
          · exact Or.inr ⟨hu, h⟩
        · rintro (⟨hu, _⟩ | ⟨hu, _⟩) <;> exact hu
      have hdisj : Disjoint A B := by
        rw [Set.disjoint_left]; intro u huA huB; linarith [huA.2, huB.2]
      let p : ℝ → ℝ≥0∞ := fun u => ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u))
      have hp_meas : Measurable p := by
        refine ENNReal.measurable_ofReal.comp (Continuous.measurable ?_)
        exact continuous_const.mul (continuous_const.div
          ((continuous_const.sub (continuous_const.mul
            (Real.continuous_cos.comp (continuous_const.sub continuous_id)))).add continuous_const)
          (fun u => (poissonDenom_pos (rSeq_nonneg n) (rSeq_lt_one n) (t - u)).ne'))
      have hp_tot : (∫⁻ u in A, p u) + (∫⁻ u in B, p u) = 1 := by
        have h1 := lintegral_poissonK_fullCircle (rSeq_nonneg n) (rSeq_lt_one n) t
        rw [hsplit, Measure.restrict_union hdisj hB_meas, lintegral_add_measure] at h1
        exact h1
      have h1r_nn : 0 ≤ 1 - rSeq n := by linarith [rSeq_lt_one n]
      have htail_nn : 0 ≤ 4 * (1 - rSeq n) / δ ^ 2 := by positivity
      have hpB_le : ∫⁻ u in B, p u ≤ ENNReal.ofReal (4 * (1 - rSeq n) / δ ^ 2) := by
        calc ∫⁻ u in B, p u
            ≤ ∫⁻ _ in B, ENNReal.ofReal ((2 * Real.pi)⁻¹ * (4 * (1 - rSeq n) / δ ^ 2)) := by
              refine setLIntegral_mono' hB_meas fun u hu => ENNReal.ofReal_le_ofReal ?_
              exact mul_le_mul_of_nonneg_left
                (poissonK_tail_le (rSeq_ge_half n) (rSeq_lt_one n) hδ_pos hu.2) (by positivity)
          _ = ENNReal.ofReal ((2 * Real.pi)⁻¹ * (4 * (1 - rSeq n) / δ ^ 2)) * volume B := by
              rw [setLIntegral_const]
          _ ≤ ENNReal.ofReal ((2 * Real.pi)⁻¹ * (4 * (1 - rSeq n) / δ ^ 2)) *
            volume fullCircle := by
              gcongr; exact fun u hu => hu.1
          _ = ENNReal.ofReal (4 * (1 - rSeq n) / δ ^ 2) := by
              rw [volume_fullCircle, ← ENNReal.ofReal_mul (by positivity)]
              congr 1
              have hpi : (2 * Real.pi) ≠ 0 := by positivity
              field_simp
      have hpA_ge : ENNReal.ofReal (1 - 4 * (1 - rSeq n) / δ ^ 2) ≤ ∫⁻ u in A, p u := by
        rw [ENNReal.ofReal_sub _ htail_nn, ENNReal.ofReal_one]
        have h1 : (1 : ℝ≥0∞) - ∫⁻ u in B, p u ≤ ∫⁻ u in A, p u := by
          rw [tsub_le_iff_right, hp_tot]
        exact le_trans (tsub_le_tsub_left hpB_le 1) h1
      calc b * ENNReal.ofReal (1 - 4 * (1 - rSeq n) / δ ^ 2)
          ≤ b * ∫⁻ u in A, p u := by gcongr
        _ = ∫⁻ u in A, p u * b := by
            rw [← lintegral_const_mul b hp_meas]
            exact lintegral_congr fun u => mul_comm b (p u)
        _ ≤ ∫⁻ u in A, p u * rieszPerKernel s u :=
            setLIntegral_mono' hA_meas fun u hu => by gcongr; exact hM_near u hu.2
        _ ≤ ∫⁻ u in fullCircle, p u * rieszPerKernel s u :=
            lintegral_mono_set (fun u hu => hu.1)
    have htend : Tendsto (fun n : ℕ => b * ENNReal.ofReal (1 - 4 * (1 - rSeq n) / δ ^ 2))
        atTop (𝓝 b) := by
      have h1 : Tendsto (fun n : ℕ => 1 - 4 * (1 - rSeq n) / δ ^ 2) atTop (𝓝 (1 : ℝ)) := by
        have hsub : Tendsto (fun n : ℕ => (1 : ℝ) - rSeq n) atTop (𝓝 ((1 : ℝ) - 1)) :=
          tendsto_const_nhds.sub tendsto_rSeq
        rw [sub_self] at hsub
        have hdiv : Tendsto (fun n : ℕ => 4 * (1 - rSeq n) / δ ^ 2) atTop (𝓝 (0 : ℝ)) := by
          simpa using (hsub.const_mul 4).div_const (δ ^ 2)
        have h3 : Tendsto (fun n : ℕ => (1 : ℝ) - 4 * (1 - rSeq n) / δ ^ 2) atTop
            (𝓝 ((1 : ℝ) - 0)) := tendsto_const_nhds.sub hdiv
        simpa using h3
      have h2 : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - 4 * (1 - rSeq n) / δ ^ 2))
          atTop (𝓝 (1 : ℝ≥0∞)) := by
        have hcomp : Tendsto (fun n : ℕ => ENNReal.ofReal (1 - 4 * (1 - rSeq n) / δ ^ 2))
            atTop (𝓝 (ENNReal.ofReal 1)) :=
          (ENNReal.continuous_ofReal.tendsto 1).comp h1
        rwa [ENNReal.ofReal_one] at hcomp
      simpa [mul_one] using ENNReal.Tendsto.const_mul h2 (Or.inr hb_top)
    rw [← htend.liminf_eq]
    exact Filter.liminf_le_liminf (Eventually.of_forall hbound)
      (by isBoundedDefault) (by isBoundedDefault)
  by_contra hlt
  push Not at hlt
  obtain ⟨b, hLb, hb⟩ := exists_between hlt
  exact not_le_of_gt hLb (hmain b hb)

/-! ## Section 2: Exact Fourier series for `energy3 μ` -/

/-- Regularized logarithmic kernel `log 2 - (1/2) log(1 - 2r cos θ + r²)`. -/
private noncomputable def regLogKernel (r θ : ℝ) : ℝ :=
  Real.log 2 - (1 / 2) * Real.log (1 - 2 * r * Real.cos θ + r ^ 2)

private lemma regLogKernel_pos {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    0 < regLogKernel r θ := by
  unfold regLogKernel
  have hden_pos : 0 < 1 - 2 * r * Real.cos θ + r ^ 2 := poissonDenom_pos hr0 hr1 θ
  have hden_lt : 1 - 2 * r * Real.cos θ + r ^ 2 < 4 := by
    have hc : -1 ≤ Real.cos θ := Real.neg_one_le_cos θ
    nlinarith
  have hlog : Real.log (1 - 2 * r * Real.cos θ + r ^ 2) < 2 * Real.log 2 := by
    calc Real.log (1 - 2 * r * Real.cos θ + r ^ 2)
        < Real.log 4 := Real.log_lt_log hden_pos hden_lt
      _ = Real.log (2 ^ 2) := by norm_num
      _ = 2 * Real.log 2 := by rw [Real.log_pow]; norm_num
  linarith

private lemma regLogKernel_eq_tsum {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (θ : ℝ) :
    regLogKernel r θ =
      Real.log 2 + ∑' k : ℕ, r ^ (k + 1) / (k + 1 : ℝ) * Real.cos ((k + 1 : ℝ) * θ) := by
  have hderiv : ∀ ρ ∈ Set.uIcc (0 : ℝ) r,
      HasDerivAt (fun x => -(1 / 2 : ℝ) * Real.log (1 - 2 * x * Real.cos θ + x ^ 2))
        ((Real.cos θ - ρ) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2)) ρ := by
    intro ρ hρ
    rw [Set.uIcc_of_le hr0] at hρ
    have hpos : 0 < 1 - 2 * ρ * Real.cos θ + ρ ^ 2 :=
      poissonDenom_pos hρ.1 (lt_of_le_of_lt hρ.2 hr1) θ
    have hd_inner : HasDerivAt (fun x => 1 - 2 * x * Real.cos θ + x ^ 2)
        (-2 * Real.cos θ + 2 * ρ) ρ := by
      have h1 : HasDerivAt (fun x => 2 * x * Real.cos θ) (2 * Real.cos θ) ρ := by
        have := ((hasDerivAt_id ρ).const_mul (2 : ℝ)).mul_const (Real.cos θ)
        exact this.congr_deriv (by ring)
      have h2 : HasDerivAt (fun x => x ^ 2) (2 * ρ) ρ := by
        simpa using hasDerivAt_pow 2 ρ
      have h3 := ((hasDerivAt_const ρ (1 : ℝ)).sub h1).add h2
      exact h3.congr_deriv (by ring)
    have hd_log := (hd_inner.log hpos.ne').const_mul (-(1 / 2 : ℝ))
    exact hd_log.congr_deriv (by field_simp [hpos.ne']; ring)
  have hcont_g' : ContinuousOn (fun ρ => (Real.cos θ - ρ) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2))
      (Set.uIcc 0 r) := by
    rw [Set.uIcc_of_le hr0]
    refine ContinuousOn.div (continuous_const.sub continuous_id).continuousOn
      ((continuous_const.sub ((continuous_const.mul continuous_id).mul continuous_const)).add
        (continuous_id.pow 2)).continuousOn
      fun ρ hρ => (poissonDenom_pos hρ.1 (lt_of_le_of_lt hρ.2 hr1) θ).ne'
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont_g'.intervalIntegrable)
  have hseries_g' : ∀ ρ ∈ Set.Icc (0 : ℝ) r,
      (Real.cos θ - ρ) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2) =
        ∑' k : ℕ, ρ ^ k * Real.cos ((k + 1 : ℝ) * θ) := by
    intro ρ hρ
    by_cases hρ0 : ρ = 0
    · subst hρ0
      have hsum0 : HasSum (fun k : ℕ => (0 : ℝ) ^ k * Real.cos ((k + 1 : ℝ) * θ)) (Real.cos θ) := by
        have heq : (fun k : ℕ => (0 : ℝ) ^ k * Real.cos ((k + 1 : ℝ) * θ)) =
            fun k => if k = 0 then Real.cos θ else 0 := by
          funext k; cases k <;> simp
        rw [heq]; exact hasSum_ite_eq 0 (Real.cos θ)
      rw [hsum0.tsum_eq]; simp
    · have hρ_lt : ρ < 1 := lt_of_le_of_lt hρ.2 hr1
      have hP := (hasSum_poissonK hρ.1 hρ_lt θ).tsum_eq
      have hmul : ρ * ∑' k : ℕ, ρ ^ k * Real.cos ((k + 1 : ℝ) * θ) =
          (poissonK ρ θ - 1) / 2 := by
        rw [← tsum_mul_left]
        simpa [pow_succ', mul_assoc] using hP
      have hden_ne : 1 - 2 * ρ * Real.cos θ + ρ ^ 2 ≠ 0 :=
        (poissonDenom_pos hρ.1 hρ_lt θ).ne'
      have hident : (poissonK ρ θ - 1) / 2 =
          ρ * ((Real.cos θ - ρ) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2)) := by
        unfold poissonK
        rw [div_sub_one hden_ne, div_div, ← mul_div_assoc,
          div_eq_div_iff (mul_ne_zero hden_ne two_ne_zero) hden_ne]
        ring
      rw [hident] at hmul
      exact (mul_left_cancel₀ hρ0 hmul).symm
  have hint_eq : ∫ ρ in (0 : ℝ)..r, (Real.cos θ - ρ) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2) =
      ∑' k : ℕ, r ^ (k + 1) / (k + 1 : ℝ) * Real.cos ((k + 1 : ℝ) * θ) := by
    rw [intervalIntegral.integral_of_le hr0, ← MeasureTheory.integral_Icc_eq_integral_Ioc]
    have hcongr : ∫ ρ in Set.Icc (0 : ℝ) r,
        (Real.cos θ - ρ) / (1 - 2 * ρ * Real.cos θ + ρ ^ 2) =
        ∫ ρ in Set.Icc (0 : ℝ) r, ∑' k : ℕ, ρ ^ k * Real.cos ((k + 1 : ℝ) * θ) :=
      setIntegral_congr_fun measurableSet_Icc hseries_g'
    rw [hcongr]
    have hvol : volume (Set.Icc (0 : ℝ) r) ≠ ⊤ := by
      rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top
    have hf_int : ∀ k : ℕ, IntegrableOn (fun ρ => ρ ^ k * Real.cos ((k + 1 : ℝ) * θ))
        (Set.Icc (0 : ℝ) r) volume := fun k =>
      ((continuous_id.pow k).mul continuous_const).continuousOn.integrableOn_compact isCompact_Icc
    rw [integral_tsum_of_uniform_bound measurableSet_Icc hvol
      (f := fun k ρ => ρ ^ k * Real.cos ((k + 1 : ℝ) * θ))
      (summable_geometric_of_lt_one hr0 hr1) (fun k => pow_nonneg hr0 k) hf_int
      (fun k ρ hρ => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hρ.1 k)]
        calc ρ ^ k * |Real.cos ((k + 1 : ℝ) * θ)|
            ≤ ρ ^ k * 1 := mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hρ.1 k)
          _ = ρ ^ k := mul_one _
          _ ≤ r ^ k := pow_le_pow_left₀ hρ.1 hρ.2 k)]
    refine tsum_congr fun k => ?_
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr0,
      intervalIntegral.integral_mul_const, integral_pow]
    simp
  rw [hint_eq] at hftc
  unfold regLogKernel
  have hzero : 1 - 2 * (0 : ℝ) * Real.cos θ + (0 : ℝ) ^ 2 = 1 := by ring
  rw [hzero, Real.log_one] at hftc
  linarith

private lemma continuous_regLogKernel_prod {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Continuous (fun p : ℝ × ℝ => regLogKernel r (p.1 - p.2)) := by
  refine continuous_const.sub (continuous_const.mul (Continuous.log ?_
    fun p => (poissonDenom_pos hr0 hr1 (p.1 - p.2)).ne'))
  exact (continuous_const.sub (continuous_const.mul
    (Real.continuous_cos.comp (continuous_fst.sub continuous_snd)))).add continuous_const

private lemma integrableOn_integral_regLogKernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    IntegrableOn (fun t => ∫ s in fullCircle, regLogKernel r (s - t) ∂μ) fullCircle μ := by
  have hreg := continuous_regLogKernel_prod hr0 hr1
  have hmeas : AEStronglyMeasurable (fun t => ∫ s in fullCircle, regLogKernel r (s - t) ∂μ)
      (μ.restrict fullCircle) :=
    hreg.stronglyMeasurable.integral_prod_left.aestronglyMeasurable
  let C : ℝ := Real.log 2 - (1 / 2) * Real.log ((1 - r) ^ 2)
  refine (integrable_const (C * (μ fullCircle).toReal)).mono' hmeas ?_
  refine ae_of_all _ fun t => ?_
  rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun s => (regLogKernel_pos hr0 hr1 _).le)]
  have hbd : ∀ s, regLogKernel r (s - t) ≤ C := by
    intro s
    dsimp only [C]
    unfold regLogKernel
    have h1 : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos (s - t) + r ^ 2 := by
      rw [poissonDenom_eq]; linarith [mul_nonneg hr0 (sq_nonneg (circleDist (s - t) 0))]
    linarith [Real.log_le_log (sq_pos_of_pos (by linarith)) h1]
  have hint_s : IntegrableOn (fun s => regLogKernel r (s - t)) fullCircle μ :=
    (hreg.comp (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
      isCompact_fullCircle
  have hle := integral_mono hint_s (integrable_const C) hbd
  simpa [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ, mul_comm] using hle

private lemma tendsto_ofReal_top_of_tendsto_atTop {g : ℕ → ℝ} (hg : Tendsto g atTop atTop) :
    Tendsto (fun n => ENNReal.ofReal (g n)) atTop (𝓝 ⊤) := by
  rw [tendsto_order]
  refine ⟨fun a ha => ?_, fun a ha => absurd ha not_top_lt⟩
  have ha_ne : a ≠ ⊤ := ne_top_of_lt ha
  filter_upwards [hg.eventually_gt_atTop (max a.toReal 0)] with n hn
  have hpos : 0 < g n := lt_of_le_of_lt (le_max_right _ _) hn
  have ha_lt : a.toReal < g n := lt_of_le_of_lt (le_max_left _ _) hn
  rw [← ENNReal.ofReal_toReal ha_ne]
  exact (ENNReal.ofReal_lt_ofReal_iff hpos).mpr ha_lt

private lemma double_integral_regLogKernel (μ : Measure ℝ) [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in fullCircle, (∫ s in fullCircle, regLogKernel r (s - t) ∂μ) ∂μ =
      Real.log 2 * muModeSq μ 0 +
        ∑' k : ℕ, r ^ (k + 1) / (k + 1 : ℝ) * muModeSq μ (k + 1) := by
  have hμ_fin : μ fullCircle ≠ ⊤ := measure_ne_top μ fullCircle
  have hinner : ∀ t : ℝ, ∫ s in fullCircle, regLogKernel r (s - t) ∂μ =
      Real.log 2 * (μ fullCircle).toReal +
        ∑' k : ℕ, r ^ (k + 1) / (k + 1 : ℝ) *
          (∫ s in fullCircle, Real.cos ((k + 1 : ℝ) * (s - t)) ∂μ) := by
    intro t
    have heq : (fun s => regLogKernel r (s - t)) =
        fun s => Real.log 2 +
          ∑' k : ℕ, r ^ (k + 1) / (k + 1 : ℝ) * Real.cos ((k + 1 : ℝ) * (s - t)) :=
      funext fun s => regLogKernel_eq_tsum hr0 hr1 (s - t)
    have hint_r : IntegrableOn (fun s => regLogKernel r (s - t)) fullCircle μ :=
      ((continuous_regLogKernel_prod hr0 hr1).comp
        (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
        isCompact_fullCircle
    have hint_s : IntegrableOn (fun s => ∑' k : ℕ, r ^ (k + 1) / (k + 1 : ℝ) *
        Real.cos ((k + 1 : ℝ) * (s - t))) fullCircle μ := by
      have hsub : (fun s => ∑' k : ℕ, r ^ (k + 1) / (k + 1 : ℝ) *
          Real.cos ((k + 1 : ℝ) * (s - t))) =
          fun s => regLogKernel r (s - t) - Real.log 2 := by
        funext s; rw [regLogKernel_eq_tsum hr0 hr1]; ring
      rw [hsub]; exact hint_r.sub (integrable_const _)
    rw [heq, integral_add (integrable_const _) hint_s]
    have hconst : ∫ _ in fullCircle, Real.log 2 ∂μ = Real.log 2 * (μ fullCircle).toReal := by
      simp [Measure.real, mul_comm]
    rw [hconst]
    congr 1
    have hf_int : ∀ k : ℕ, IntegrableOn
        (fun s => r ^ (k + 1) / (k + 1 : ℝ) * Real.cos ((k + 1 : ℝ) * (s - t))) fullCircle μ :=
      fun k => (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul
          (continuous_id.sub continuous_const)))).continuousOn.integrableOn_compact
        isCompact_fullCircle
    rw [integral_tsum_of_uniform_bound measurableSet_fullCircle hμ_fin
      (f := fun k s => r ^ (k + 1) / (k + 1 : ℝ) * Real.cos ((k + 1 : ℝ) * (s - t)))
      ((summable_geometric_of_lt_one hr0 hr1).mul_left r) (fun k => by positivity) hf_int
      (fun k s _ => by
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
          abs_of_nonneg (div_nonneg (pow_nonneg hr0 _) (by positivity))]
        have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
        calc r ^ (k + 1) / ((k : ℝ) + 1) * |Real.cos (((k : ℝ) + 1) * (s - t))|
            ≤ r ^ (k + 1) / 1 * 1 := by
              refine mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg hr0 _) zero_lt_one hk1)
                (Real.abs_cos_le_one _) (abs_nonneg _) (by positivity)
          _ = r * r ^ k := by rw [div_one, mul_one, pow_succ'])]
    refine tsum_congr fun k => integral_const_mul _ _
  simp_rw [hinner]
  have hint_t : IntegrableOn (fun t => ∑' k : ℕ, r ^ (k + 1) / (k + 1 : ℝ) *
      (∫ s in fullCircle, Real.cos ((k + 1 : ℝ) * (s - t)) ∂μ)) fullCircle μ := by
    have hsub : (fun t => ∑' k : ℕ, r ^ (k + 1) / (k + 1 : ℝ) *
        (∫ s in fullCircle, Real.cos ((k + 1 : ℝ) * (s - t)) ∂μ)) =
        fun t => (∫ s in fullCircle, regLogKernel r (s - t) ∂μ) -
          Real.log 2 * (μ fullCircle).toReal := by
      funext t; rw [hinner t]; ring
    rw [hsub]
    exact (integrableOn_integral_regLogKernel μ hr0 hr1).sub (integrable_const _)
  rw [integral_add (integrable_const _) hint_t]
  have hconst : ∫ _ in fullCircle, Real.log 2 * (μ fullCircle).toReal ∂μ =
      Real.log 2 * muModeSq μ 0 := by
    rw [muModeSq_zero]; simp [Measure.real]; ring
  rw [hconst]
  congr 1
  have hft_int : ∀ k : ℕ, IntegrableOn (fun t => r ^ (k + 1) / (k + 1 : ℝ) *
      (∫ s in fullCircle, Real.cos ((k + 1 : ℝ) * (s - t)) ∂μ)) fullCircle μ := by
    intro k
    have heq : (fun t => r ^ (k + 1) / (k + 1 : ℝ) *
        (∫ s in fullCircle, Real.cos ((k + 1 : ℝ) * (s - t)) ∂μ)) =
        fun t => r ^ (k + 1) / (k + 1 : ℝ) *
          (muCos μ (k + 1) * Real.cos (((k + 1 : ℕ) : ℝ) * t) +
           muSin μ (k + 1) * Real.sin (((k + 1 : ℕ) : ℝ) * t)) := by
      funext t
      have := integral_cos_sub_eq_linear μ (k + 1) t
      push_cast at this; rw [this]; push_cast; rfl
    rw [heq]
    exact (continuous_const.mul ((continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul continuous_id))).add (continuous_const.mul (Real.continuous_sin.comp
      (continuous_const.mul continuous_id))))).continuousOn.integrableOn_compact
      isCompact_fullCircle
  rw [integral_tsum_of_uniform_bound measurableSet_fullCircle hμ_fin
    (f := fun k t => r ^ (k + 1) / (k + 1 : ℝ) *
      (∫ s in fullCircle, Real.cos ((k + 1 : ℝ) * (s - t)) ∂μ))
    (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_right (μ fullCircle).toReal)
    (fun k => by positivity) hft_int
    (fun k t _ => by
      rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (div_nonneg (pow_nonneg hr0 _) (by positivity))]
      have hbound_int : ‖∫ s in fullCircle, Real.cos ((k + 1 : ℝ) * (s - t)) ∂μ‖ ≤
          (μ fullCircle).toReal := by
        calc ‖∫ s in fullCircle, Real.cos ((k + 1 : ℝ) * (s - t)) ∂μ‖
            ≤ ∫ s in fullCircle, ‖Real.cos ((k + 1 : ℝ) * (s - t))‖ ∂μ :=
              norm_integral_le_integral_norm _
          _ ≤ ∫ _ in fullCircle, (1 : ℝ) ∂μ :=
              integral_mono_of_nonneg (ae_of_all _ fun _ => norm_nonneg _) (integrable_const _)
                (ae_of_all _ fun s =>
                  by dsimp only; rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
          _ = (μ fullCircle).toReal := by simp [Measure.real]
      have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
      calc r ^ (k + 1) / ((k : ℝ) + 1) * ‖∫ s in fullCircle, Real.cos (((k : ℝ) + 1) * (s - t)) ∂μ‖
          ≤ r ^ (k + 1) / 1 * (μ fullCircle).toReal :=
            mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg hr0 _) zero_lt_one hk1)
              hbound_int (norm_nonneg _) (by positivity)
        _ = r * r ^ k * (μ fullCircle).toReal := by rw [div_one, pow_succ'])]
  refine tsum_congr fun k => ?_
  rw [integral_const_mul]
  have := integral_cos_sub_eq_muModeSq μ (k + 1)
  push_cast at this
  rw [this]

private lemma lintegral_regLogKernel_eq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫⁻ t in fullCircle, ∫⁻ s in fullCircle, ENNReal.ofReal (regLogKernel r (s - t)) ∂μ ∂μ =
      ENNReal.ofReal (Real.log 2 * muModeSq μ 0) +
        ∑' k : ℕ, ENNReal.ofReal (r ^ (k + 1) / (k + 1 : ℝ) * muModeSq μ (k + 1)) := by
  have hinner : ∀ t : ℝ,
      ∫⁻ s in fullCircle, ENNReal.ofReal (regLogKernel r (s - t)) ∂μ =
        ENNReal.ofReal (∫ s in fullCircle, regLogKernel r (s - t) ∂μ) := by
    intro t
    have hint : IntegrableOn (fun s => regLogKernel r (s - t)) fullCircle μ :=
      ((continuous_regLogKernel_prod hr0 hr1).comp
        (continuous_id.prodMk continuous_const)).continuousOn.integrableOn_compact
        isCompact_fullCircle
    exact (ofReal_integral_eq_lintegral_ofReal hint
      (ae_of_all _ fun s => (regLogKernel_pos hr0 hr1 _).le)).symm
  simp_rw [hinner]
  rw [← ofReal_integral_eq_lintegral_ofReal (integrableOn_integral_regLogKernel μ hr0 hr1)
    (ae_of_all _ fun t => integral_nonneg fun s => (regLogKernel_pos hr0 hr1 _).le)]
  rw [double_integral_regLogKernel μ hr0 hr1]
  have hterm_nn : ∀ k : ℕ, 0 ≤ r ^ (k + 1) / (k + 1 : ℝ) * muModeSq μ (k + 1) :=
    fun k => mul_nonneg (div_nonneg (pow_nonneg hr0 _) (by positivity)) (muModeSq_nonneg μ _)
  have hsum : Summable (fun k : ℕ => r ^ (k + 1) / (k + 1 : ℝ) * muModeSq μ (k + 1)) := by
    refine Summable.of_nonneg_of_le hterm_nn (fun k => ?_)
      (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_right
        (2 * (μ fullCircle).toReal ^ 2))
    have hk1 : (1 : ℝ) ≤ (k : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) k]
    calc r ^ (k + 1) / ((k : ℝ) + 1) * muModeSq μ (k + 1)
        ≤ r ^ (k + 1) / 1 * (2 * (μ fullCircle).toReal ^ 2) :=
          mul_le_mul (div_le_div_of_nonneg_left (pow_nonneg hr0 _) zero_lt_one hk1)
            (muModeSq_le μ (k + 1)) (muModeSq_nonneg μ _) (by positivity)
      _ = r * r ^ k * (2 * (μ fullCircle).toReal ^ 2) := by rw [div_one, pow_succ']
  rw [ENNReal.ofReal_add (mul_nonneg (Real.log_nonneg (by norm_num)) (muModeSq_nonneg μ 0))
    (tsum_nonneg hterm_nn), ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum]

private lemma energy3_eq_fourier (μ : Measure ℝ) [IsFiniteMeasure μ] :
    energy3 μ = ENNReal.ofReal (Real.log 2 * muModeSq μ 0) +
      ∑' k : ℕ, ENNReal.ofReal (muModeSq μ (k + 1) / (k + 1 : ℝ)) := by
  apply le_antisymm
  · -- Fatou's lemma as rSeq n → 1⁻
    have hpt : ∀ s t : ℝ, logKernel s t =
        liminf (fun n => ENNReal.ofReal (regLogKernel (rSeq n) (s - t))) atTop := by
      intro s t
      symm
      refine Tendsto.liminf_eq ?_
      unfold logKernel
      split_ifs with h0
      · have hcos : Real.cos (s - t) = 1 := by
          have hsq := circleDist_sq s t; rw [h0] at hsq; linarith
        have hreg : ∀ n, regLogKernel (rSeq n) (s - t) = Real.log 2 - Real.log (1 - rSeq n) := by
          intro n
          unfold regLogKernel
          have hden : 1 - 2 * rSeq n * Real.cos (s - t) + rSeq n ^ 2 = (1 - rSeq n) ^ 2 := by
            rw [hcos]; ring
          rw [hden, Real.log_pow]; ring
        simp_rw [hreg]
        refine tendsto_ofReal_top_of_tendsto_atTop ?_
        have hsub : Tendsto (fun n => 1 - rSeq n) atTop (𝓝[>] (0 : ℝ)) := by
          refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_
            (Eventually.of_forall fun n => Set.mem_Ioi.mpr (sub_pos.mpr (rSeq_lt_one n)))
          have h := tendsto_const_nhds (x := (1 : ℝ)).sub tendsto_rSeq
          simpa using h
        have hlog : Tendsto (fun n => Real.log (1 - rSeq n)) atTop atBot :=
          Real.tendsto_log_nhdsGT_zero.comp hsub
        exact Filter.tendsto_atTop.mpr fun B =>
          (Filter.tendsto_atBot.mp hlog (Real.log 2 - B)).mono fun n hn => by linarith
      · have hcd_pos : 0 < circleDist s t := lt_of_le_of_ne (circleDist_nonneg s t) (Ne.symm h0)
        have hden_tend : Tendsto (fun n => 1 - 2 * rSeq n * Real.cos (s - t) + rSeq n ^ 2)
            atTop (𝓝 (circleDist s t ^ 2)) := by
          have h := ((tendsto_const_nhds (x := (1 : ℝ)).sub ((tendsto_rSeq.const_mul 2).mul_const
            (Real.cos (s - t)))).add (tendsto_rSeq.pow 2))
          have hval : 1 - 2 * 1 * Real.cos (s - t) + 1 ^ 2 = circleDist s t ^ 2 := by
            rw [circleDist_sq]; ring
          rwa [hval] at h
        have hlog_tend : Tendsto (fun n => regLogKernel (rSeq n) (s - t)) atTop
            (𝓝 (Real.log (2 / circleDist s t))) := by
          have h1 : Tendsto (fun n => Real.log 2 - (1 / 2 : ℝ) *
              Real.log (1 - 2 * rSeq n * Real.cos (s - t) + rSeq n ^ 2)) atTop
              (𝓝 (Real.log 2 - (1 / 2 : ℝ) * Real.log (circleDist s t ^ 2))) :=
            tendsto_const_nhds.sub
              (((Real.continuousAt_log (sq_pos_of_pos hcd_pos).ne').tendsto.comp
                hden_tend).const_mul (1 / 2 : ℝ))
          have hval : Real.log 2 - (1 / 2 : ℝ) * Real.log (circleDist s t ^ 2) =
              Real.log (2 / circleDist s t) := by
            rw [Real.log_pow, Real.log_div two_ne_zero hcd_pos.ne']; ring
          rw [hval] at h1
          exact h1
        exact (ENNReal.continuous_ofReal.tendsto _).comp hlog_tend
    have hmeas_n : ∀ n : ℕ, Measurable (fun p : ℝ × ℝ =>
        ENNReal.ofReal (regLogKernel (rSeq n) (p.1 - p.2))) := fun n =>
      ENNReal.measurable_ofReal.comp
        (continuous_regLogKernel_prod (rSeq_nonneg n) (rSeq_lt_one n)).measurable
    have hmeas_s : ∀ (n : ℕ) (t : ℝ), Measurable (fun s : ℝ =>
        ENNReal.ofReal (regLogKernel (rSeq n) (s - t))) := fun n t =>
      ENNReal.measurable_ofReal.comp
        ((continuous_regLogKernel_prod (rSeq_nonneg n) (rSeq_lt_one n)).comp
          (continuous_id.prodMk (continuous_const (y := t)))).measurable
    calc energy3 μ
        = ∫⁻ t in fullCircle, ∫⁻ s in fullCircle,
            liminf (fun n => ENNReal.ofReal (regLogKernel (rSeq n) (s - t))) atTop ∂μ ∂μ := by
          unfold energy3; simp_rw [hpt]
      _ ≤ ∫⁻ t in fullCircle,
            liminf (fun n => ∫⁻ s in fullCircle,
              ENNReal.ofReal (regLogKernel (rSeq n) (s - t)) ∂μ) atTop ∂μ :=
          lintegral_mono fun t => lintegral_liminf_le
            (μ := μ.restrict fullCircle) (u := atTop)
            (f := fun n s => ENNReal.ofReal (regLogKernel (rSeq n) (s - t)))
            (fun n => hmeas_s n t)
      _ ≤ liminf (fun n => ∫⁻ t in fullCircle, ∫⁻ s in fullCircle,
            ENNReal.ofReal (regLogKernel (rSeq n) (s - t)) ∂μ ∂μ) atTop :=
          lintegral_liminf_le
            (μ := μ.restrict fullCircle) (u := atTop)
            (f := fun n t => ∫⁻ s in fullCircle,
              ENNReal.ofReal (regLogKernel (rSeq n) (s - t)) ∂μ)
            (fun n => (hmeas_n n).lintegral_prod_left')
      _ ≤ ENNReal.ofReal (Real.log 2 * muModeSq μ 0) +
            ∑' k : ℕ, ENNReal.ofReal (muModeSq μ (k + 1) / (k + 1 : ℝ)) := by
          refine liminf_le_of_frequently_le'
            (Eventually.frequently (Eventually.of_forall fun n => ?_))
          rw [lintegral_regLogKernel_eq μ (rSeq_nonneg n) (rSeq_lt_one n)]
          refine add_le_add_right (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_) _
          have hr_pow : rSeq n ^ (k + 1) ≤ 1 := pow_le_one₀ (rSeq_nonneg n) (rSeq_lt_one n).le
          calc rSeq n ^ (k + 1) / ((k : ℝ) + 1) * muModeSq μ (k + 1)
              ≤ 1 / ((k : ℝ) + 1) * muModeSq μ (k + 1) :=
                mul_le_mul_of_nonneg_right
                  (div_le_div_of_nonneg_right hr_pow (by positivity)) (muModeSq_nonneg μ _)
            _ = muModeSq μ (k + 1) / ((k : ℝ) + 1) := by ring
  · -- Upper bound via regLogKernel r (s - t) ≤ logKernel s t + (1/2) log(1/r)
    have hfinite : ∀ N : ℕ,
        ENNReal.ofReal (Real.log 2 * muModeSq μ 0) +
          ∑ k ∈ Finset.range N, ENNReal.ofReal (muModeSq μ (k + 1) / (k + 1 : ℝ)) ≤
        energy3 μ := by
      intro N
      have hle_n : ∀ n : ℕ,
          ENNReal.ofReal (Real.log 2 * muModeSq μ 0) +
            ∑ k ∈ Finset.range N,
              ENNReal.ofReal (rSeq n ^ (k + 1) / (k + 1 : ℝ) * muModeSq μ (k + 1)) ≤
          energy3 μ +
            ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((rSeq n)⁻¹)) * μ fullCircle * μ fullCircle := by
        intro n
        have hpt_le : ∀ s t : ℝ,
            ENNReal.ofReal (regLogKernel (rSeq n) (s - t)) ≤
              logKernel s t + ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((rSeq n)⁻¹)) := by
          intro s t
          unfold logKernel
          split_ifs with h0
          · simp
          · have hcd_pos : 0 < circleDist s t := lt_of_le_of_ne (circleDist_nonneg s t) (Ne.symm h0)
            have hlog_nn : 0 ≤ Real.log (2 / circleDist s t) := by
              refine Real.log_nonneg ?_
              rw [one_le_div hcd_pos]; exact circleDist_le_two s t
            have hinv_nn : 0 ≤ (1 / 2 : ℝ) * Real.log ((rSeq n)⁻¹) := by
              refine mul_nonneg (by norm_num) (Real.log_nonneg ?_)
              rw [one_le_inv₀ (rSeq_pos n)]; exact (rSeq_lt_one n).le
            rw [← ENNReal.ofReal_add hlog_nn hinv_nn]
            refine ENNReal.ofReal_le_ofReal ?_
            unfold regLogKernel
            have hden_ge : rSeq n * circleDist s t ^ 2 ≤
                1 - 2 * rSeq n * Real.cos (s - t) + rSeq n ^ 2 := by
              rw [poissonDenom_eq, ← circleDist_sub_zero]; linarith [sq_nonneg (1 - rSeq n)]
            have hlog_ge : Real.log (rSeq n * circleDist s t ^ 2) ≤
                Real.log (1 - 2 * rSeq n * Real.cos (s - t) + rSeq n ^ 2) :=
              Real.log_le_log (mul_pos (rSeq_pos n) (sq_pos_of_pos hcd_pos)) hden_ge
            rw [Real.log_mul (rSeq_pos n).ne' (sq_pos_of_pos hcd_pos).ne', Real.log_pow] at hlog_ge
            rw [Real.log_div two_ne_zero hcd_pos.ne', Real.log_inv]
            norm_num at hlog_ge
            linarith
        calc ENNReal.ofReal (Real.log 2 * muModeSq μ 0) +
              ∑ k ∈ Finset.range N,
                ENNReal.ofReal (rSeq n ^ (k + 1) / (k + 1 : ℝ) * muModeSq μ (k + 1))
            ≤ ENNReal.ofReal (Real.log 2 * muModeSq μ 0) +
              ∑' k : ℕ, ENNReal.ofReal (rSeq n ^ (k + 1) / (k + 1 : ℝ) * muModeSq μ (k + 1)) :=
              add_le_add_right (ENNReal.sum_le_tsum _) _
          _ = ∫⁻ t in fullCircle, ∫⁻ s in fullCircle,
                ENNReal.ofReal (regLogKernel (rSeq n) (s - t)) ∂μ ∂μ :=
              (lintegral_regLogKernel_eq μ (rSeq_nonneg n) (rSeq_lt_one n)).symm
          _ ≤ ∫⁻ t in fullCircle, ∫⁻ s in fullCircle,
                (logKernel s t + ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((rSeq n)⁻¹))) ∂μ ∂μ :=
              lintegral_mono fun t => lintegral_mono fun s => hpt_le s t
          _ = energy3 μ +
                ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((rSeq n)⁻¹)) *
                  μ fullCircle * μ fullCircle := by
              have hinner_add : ∀ t, ∫⁻ s in fullCircle,
                  (logKernel s t + ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((rSeq n)⁻¹))) ∂μ =
                  (∫⁻ s in fullCircle, logKernel s t ∂μ) +
                    ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((rSeq n)⁻¹)) * μ fullCircle := by
                intro t
                rw [lintegral_add_right _ measurable_const, setLIntegral_const]
              simp_rw [hinner_add]
              rw [lintegral_add_right _ measurable_const, setLIntegral_const]
              rfl
      have hlhs : Tendsto (fun n => ENNReal.ofReal (Real.log 2 * muModeSq μ 0) +
          ∑ k ∈ Finset.range N,
            ENNReal.ofReal (rSeq n ^ (k + 1) / (k + 1 : ℝ) * muModeSq μ (k + 1))) atTop
          (𝓝 (ENNReal.ofReal (Real.log 2 * muModeSq μ 0) +
            ∑ k ∈ Finset.range N, ENNReal.ofReal (muModeSq μ (k + 1) / (k + 1 : ℝ)))) := by
        refine Tendsto.add tendsto_const_nhds (tendsto_finsetSum _ fun k _ => ?_)
        have h1 : Tendsto (fun n => rSeq n ^ (k + 1) / (k + 1 : ℝ) * muModeSq μ (k + 1)) atTop
            (𝓝 (muModeSq μ (k + 1) / (k + 1 : ℝ))) := by
          have h := ((tendsto_rSeq.pow (k + 1)).div_const ((k : ℝ) + 1)).mul_const
            (muModeSq μ (k + 1))
          simpa [one_div, mul_comm, div_eq_mul_inv] using h
        exact (ENNReal.continuous_ofReal.tendsto _).comp h1
      have hrhs : Tendsto (fun n => energy3 μ +
          ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((rSeq n)⁻¹)) * μ fullCircle * μ fullCircle)
          atTop (𝓝 (energy3 μ)) := by
        have hlog0 : Tendsto (fun n => (1 / 2 : ℝ) * Real.log ((rSeq n)⁻¹)) atTop (𝓝 (0 : ℝ)) := by
          have hinv : Tendsto (fun n => (rSeq n)⁻¹) atTop (𝓝 (1 : ℝ)) := by
            simpa using tendsto_rSeq.inv₀ one_ne_zero
          have h := ((Real.continuousAt_log one_ne_zero).tendsto.comp hinv).const_mul (1 / 2 : ℝ)
          simpa using h
        have hof : Tendsto (fun n => ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((rSeq n)⁻¹)))
            atTop (𝓝 (0 : ℝ≥0∞)) := by
          have h : Tendsto (fun n => ENNReal.ofReal ((1 / 2 : ℝ) * Real.log ((rSeq n)⁻¹)))
              atTop (𝓝 (ENNReal.ofReal 0)) :=
            (ENNReal.continuous_ofReal.tendsto 0).comp hlog0
          rwa [ENNReal.ofReal_zero] at h
        have hmul1 := ENNReal.Tendsto.mul_const hof (Or.inr (measure_ne_top μ fullCircle))
        have hmul2 := ENNReal.Tendsto.mul_const hmul1 (Or.inr (measure_ne_top μ fullCircle))
        simp only [zero_mul] at hmul2
        have hadd := Tendsto.add (tendsto_const_nhds (x := energy3 μ)) hmul2
        simpa using hadd
      exact le_of_tendsto_of_tendsto hlhs hrhs (Eventually.of_forall hle_n)
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
    exact iSup_le hfinite

/-! ## Section 3: Exact Fourier series for `energy2Per μ` and the `J_k` recurrence -/

/-- Real-valued periodic Riesz `1/2`-kernel `|e^{iθ} - 1|^{-1/2}`. -/
private noncomputable def hPerReal (θ : ℝ) : ℝ :=
  (Real.sqrt (circleDist θ 0))⁻¹

private lemma hPerReal_nonneg (θ : ℝ) : 0 ≤ hPerReal θ := by
  unfold hPerReal; positivity

private lemma hPerReal_periodic (θ : ℝ) : hPerReal (θ + 2 * Real.pi) = hPerReal θ := by
  unfold hPerReal; rw [circleDist_periodic_left]

private lemma hPerReal_neg (θ : ℝ) : hPerReal (-θ) = hPerReal θ := by
  unfold hPerReal; rw [circleDist_neg_zero]

private lemma rieszPerKernel_ae_eq_hPerReal (s : ℝ) :
    ∀ᵐ u ∂(volume.restrict fullCircle),
      rieszPerKernel s u = ENNReal.ofReal (hPerReal (u - s)) := by
  have hnull : volume {u : ℝ | circleDist s u = 0} = 0 := by
    have hsub : {u : ℝ | circleDist s u = 0} ⊆
        Set.range (fun k : ℤ => s - (k : ℝ) * (2 * Real.pi)) := by
      intro u h0
      rw [Set.mem_ofPred_eq, circleDist_eq_zero_iff, Real.sin_eq_zero_iff] at h0
      rcases h0 with ⟨k, hk⟩
      exact ⟨k, by linarith⟩
    exact measure_mono_null hsub ((Set.countable_range _).measure_zero volume)
  have hae : ∀ᵐ u ∂volume, circleDist s u ≠ 0 := by
    rw [ae_iff]; simpa using hnull
  filter_upwards [ae_restrict_of_ae hae] with u hu
  unfold rieszPerKernel hPerReal
  rw [if_neg hu, ← circleDist_sub_zero u s, circleDist_comm]

private lemma ae_Ioo_of_Icc {a b : ℝ} :
    ∀ᵐ x ∂(volume.restrict (Set.Icc a b)), x ∈ Set.Ioo a b := by
  rw [ae_restrict_iff' measurableSet_Icc]
  have hsub : {x : ℝ | ¬(x ∈ Set.Icc a b → x ∈ Set.Ioo a b)} ⊆ ({a, b} : Set ℝ) := by
    intro x hx
    rw [Set.mem_ofPred_eq, Classical.not_imp] at hx
    simp only [Set.mem_Icc, Set.mem_Ioo, not_and, not_lt] at hx
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff]
    by_cases ha : x = a
    · exact Or.inl ha
    · exact Or.inr (le_antisymm hx.1.2 (hx.2 (lt_of_le_of_ne hx.1.1 (Ne.symm ha))))
  rw [ae_iff]
  exact measure_mono_null hsub ((Set.toFinite ({a, b} : Set ℝ)).measure_zero volume)

/-- Integrand `(sin φ)^{-1/2} cos(2kφ)` for the `k`-th Fourier integral `J k`. -/
private noncomputable def jIntegrand (k : ℕ) (φ : ℝ) : ℝ :=
  (Real.sqrt (Real.sin φ))⁻¹ * Real.cos (2 * (k : ℝ) * φ)

/-- Exact Fourier integral `J k = ∫₀^π (sin φ)^{-1/2} cos(2kφ) dφ`. -/
private noncomputable def J (k : ℕ) : ℝ :=
  ∫ φ in Set.Icc 0 Real.pi, jIntegrand k φ

/-- Normalized Fourier coefficient `hHat k = (π √2)⁻¹ J k` of `hPerReal`. -/
private noncomputable def hHat (k : ℕ) : ℝ :=
  (Real.pi * Real.sqrt 2)⁻¹ * J k

private lemma integrableOn_Icc_iff_Ioc {f : ℝ → ℝ} {a b : ℝ} :
    IntegrableOn f (Set.Icc a b) volume ↔ IntegrableOn f (Set.Ioc a b) volume :=
  integrableOn_congr_set_ae Ioc_ae_eq_Icc.symm

private lemma integrableOn_inv_sqrt_sin :
    IntegrableOn (fun φ => (Real.sqrt (Real.sin φ))⁻¹) (Set.Icc 0 Real.pi) volume := by
  have h1 : IntegrableOn (fun φ => (Real.sqrt (Real.sin φ))⁻¹)
      (Set.Icc 0 (Real.pi / 2)) volume := by
    have hdom : IntegrableOn (fun φ : ℝ => Real.sqrt (Real.pi / 2) * φ ^ (-(1 / 2 : ℝ)))
        (Set.Icc 0 (Real.pi / 2)) volume := by
      have hi := intervalIntegral.intervalIntegrable_rpow' (a := (0 : ℝ)) (b := Real.pi / 2)
        (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity),
        ← integrableOn_Icc_iff_Ioc] at hi
      exact hi.const_mul _
    refine hdom.mono'
      ((Real.continuous_sqrt.comp Real.continuous_sin).measurable.inv.aestronglyMeasurable) ?_
    filter_upwards [ae_restrict_mem measurableSet_Icc] with φ hφ
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    by_cases hφ0 : φ = 0
    · subst hφ0; simp
    · have hφ_pos : 0 < φ := lt_of_le_of_ne hφ.1 (Ne.symm hφ0)
      have hsin : (2 / Real.pi) * φ ≤ Real.sin φ := Real.mul_le_sin hφ.1 hφ.2
      have hsq : Real.sqrt ((2 / Real.pi) * φ) ≤ Real.sqrt (Real.sin φ) := Real.sqrt_le_sqrt hsin
      have hpos : 0 < Real.sqrt ((2 / Real.pi) * φ) := Real.sqrt_pos.mpr (by positivity)
      calc (Real.sqrt (Real.sin φ))⁻¹
          ≤ (Real.sqrt ((2 / Real.pi) * φ))⁻¹ := inv_anti₀ hpos hsq
        _ = Real.sqrt (Real.pi / 2) * φ ^ (-(1 / 2 : ℝ)) := by
            rw [Real.sqrt_mul (by positivity), mul_inv, ← Real.sqrt_inv, inv_div,
              Real.rpow_neg hφ.1, ← Real.sqrt_eq_rpow]
  have h2 : IntegrableOn (fun φ => (Real.sqrt (Real.sin φ))⁻¹)
      (Set.Icc (Real.pi / 2) Real.pi) volume := by
    have h1_int : IntervalIntegrable (fun φ => (Real.sqrt (Real.sin φ))⁻¹) volume 0
      (Real.pi / 2) := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity),
        ← integrableOn_Icc_iff_Ioc]
      exact h1
    have hcomp := h1_int.comp_sub_left Real.pi
    rw [sub_zero, show Real.pi - Real.pi / 2 = Real.pi / 2 by ring] at hcomp
    have hsym := hcomp.symm
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos]),
      ← integrableOn_Icc_iff_Ioc] at hsym
    simpa [Real.sin_pi_sub] using hsym
  have hunion : Set.Icc 0 Real.pi = Set.Icc 0 (Real.pi / 2) ∪ Set.Icc (Real.pi / 2) Real.pi := by
    ext φ; simp only [Set.mem_Icc, Set.mem_union]
    constructor
    · intro h; rcases le_total φ (Real.pi / 2) with hle | hge
      · exact Or.inl ⟨h.1, hle⟩
      · exact Or.inr ⟨hge, h.2⟩
    · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> constructor <;> linarith
  rw [hunion]
  exact h1.union h2

private lemma integrableOn_jIntegrand (k : ℕ) :
    IntegrableOn (jIntegrand k) (Set.Icc 0 Real.pi) volume := by
  refine integrableOn_inv_sqrt_sin.mono'
    (((Real.continuous_sqrt.comp Real.continuous_sin).measurable.inv.mul
      (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).measurable).aestronglyMeasurable) ?_
  filter_upwards with φ
  unfold jIntegrand
  rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
  exact mul_le_of_le_one_right (by positivity) (Real.abs_cos_le_one _)

private lemma J_zero_ge_pi : Real.pi ≤ J 0 := by
  unfold J
  have hpi : ∫ _ in Set.Icc (0 : ℝ) Real.pi, (1 : ℝ) = Real.pi := by
    simp [Measure.real, Real.pi_pos.le]
  conv_lhs => rw [← hpi]
  refine integral_mono_ae (integrable_const _) (integrableOn_jIntegrand 0) ?_
  filter_upwards [ae_Ioo_of_Icc] with φ hφ
  unfold jIntegrand
  have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
  have hsin_le : Real.sin φ ≤ 1 := Real.sin_le_one φ
  have hsq_pos : 0 < Real.sqrt (Real.sin φ) := Real.sqrt_pos.mpr hsin_pos
  have hsq_le : Real.sqrt (Real.sin φ) ≤ 1 := by
    calc Real.sqrt (Real.sin φ) ≤ Real.sqrt 1 := Real.sqrt_le_sqrt hsin_le
      _ = 1 := Real.sqrt_one
  simp only [Nat.cast_zero, mul_zero, zero_mul, Real.cos_zero, mul_one]
  exact one_le_inv₀ hsq_pos |>.mpr hsq_le

private lemma J_recurrence (k : ℕ) :
    J (k + 1) = ((4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 3)) * J k := by
  let G : ℝ → ℝ := fun φ => Real.sqrt (Real.sin φ) * Real.cos ((2 * (k : ℝ) + 1) * φ)
  let G' : ℝ → ℝ := fun φ =>
    (1 / 4 : ℝ) * ((4 * (k : ℝ) + 3) * jIntegrand (k + 1) φ - (4 * (k : ℝ) + 1) * jIntegrand k φ)
  have hderiv : ∀ φ ∈ Set.Ioo (0 : ℝ) Real.pi, HasDerivAt G (G' φ) φ := by
    intro φ hφ
    have hsin_pos : 0 < Real.sin φ := Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2
    have hsq_pos : 0 < Real.sqrt (Real.sin φ) := Real.sqrt_pos.mpr hsin_pos
    have hd1 : HasDerivAt (fun x => Real.sqrt (Real.sin x))
        (Real.cos φ / (2 * Real.sqrt (Real.sin φ))) φ := by
      have h := (Real.hasDerivAt_sqrt hsin_pos.ne').comp φ (Real.hasDerivAt_sin φ)
      exact h.congr_deriv (by ring)
    have hd2 : HasDerivAt (fun x => Real.cos ((2 * (k : ℝ) + 1) * x))
        (-(Real.sin ((2 * (k : ℝ) + 1) * φ) * (2 * (k : ℝ) + 1))) φ := by
      have h := (Real.hasDerivAt_cos ((2 * (k : ℝ) + 1) * φ)).comp φ
        ((hasDerivAt_id φ).const_mul (2 * (k : ℝ) + 1))
      exact h.congr_deriv (by ring)
    have hd := hd1.mul hd2
    refine hd.congr_deriv ?_
    unfold G' jIntegrand
    have hcos_add := Real.cos_add ((2 * (k : ℝ) + 1) * φ) φ
    have hcos_sub := Real.cos_sub ((2 * (k : ℝ) + 1) * φ) φ
    have ha : (2 * (k : ℝ) + 1) * φ + φ = 2 * ((k + 1 : ℕ) : ℝ) * φ := by push_cast; ring
    have hb : (2 * (k : ℝ) + 1) * φ - φ = 2 * (k : ℝ) * φ := by ring
    rw [ha] at hcos_add; rw [hb] at hcos_sub
    have hsq2 : Real.sqrt (Real.sin φ) ^ 2 = Real.sin φ := Real.sq_sqrt hsin_pos.le
    have hcos_add' : Real.cos (2 * φ * ((k + 1 : ℕ) : ℝ)) =
        Real.cos ((2 * (k : ℝ) + 1) * φ) * Real.cos φ -
          Real.sin ((2 * (k : ℝ) + 1) * φ) * Real.sin φ := by
      have : 2 * φ * ((k + 1 : ℕ) : ℝ) = 2 * ((k + 1 : ℕ) : ℝ) * φ := by ring
      rw [this]; exact hcos_add
    field_simp [hsq_pos.ne']
    rw [hsq2, hcos_add', hcos_sub]; ring
  have hint_G' : IntegrableOn G' (Set.Icc 0 Real.pi) volume :=
    (((integrableOn_jIntegrand (k + 1)).const_mul _).sub
      ((integrableOn_jIntegrand k).const_mul _)).const_mul _
  -- Apply FTC on [ε_n, π - ε_n] and send ε_n → 0⁺
  let eps : ℕ → ℝ := fun n => Real.pi / ((n : ℝ) + 4)
  have heps_pos : ∀ n, 0 < eps n := fun n => by unfold eps; positivity
  have heps_lt : ∀ n, eps n < Real.pi - eps n := by
    intro n; unfold eps
    have h4 : (4 : ℝ) ≤ (n : ℝ) + 4 := by linarith [Nat.cast_nonneg (α := ℝ) n]
    have hdiv : Real.pi / ((n : ℝ) + 4) ≤ Real.pi / 4 :=
      div_le_div_of_nonneg_left Real.pi_pos.le (by norm_num) h4
    linarith [Real.pi_pos]
  have hftc_n : ∀ n, ∫ φ in Set.Icc (eps n) (Real.pi - eps n), G' φ =
      G (Real.pi - eps n) - G (eps n) := by
    intro n
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (heps_lt n).le]
    refine intervalIntegral.integral_eq_sub_of_hasDerivAt (fun φ hφ => ?_) ?_
    · rw [Set.uIcc_of_le (heps_lt n).le] at hφ
      exact hderiv φ ⟨lt_of_lt_of_le (heps_pos n) hφ.1,
        lt_of_le_of_lt hφ.2 (by linarith [heps_pos n])⟩
    · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (heps_lt n).le]
      exact hint_G'.mono_set (fun φ hφ => ⟨le_trans (heps_pos n).le hφ.1.le,
        le_trans hφ.2 (by linarith [heps_pos n])⟩)
  have hG_cont : Continuous G :=
    (Real.continuous_sqrt.comp Real.continuous_sin).mul
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))
  have heps_tend : Tendsto eps atTop (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun n : ℕ => 1 / ((n : ℝ) + 4)) atTop (𝓝 (0 : ℝ)) := by
      refine (tendsto_one_div_add_atTop_nhds_zero_nat.comp
        (tendsto_add_atTop_nat 3)).congr fun n => ?_
      simp only [Function.comp_apply, Nat.cast_add, Nat.cast_ofNat]; ring_nf
    have h2 : Tendsto (fun n : ℕ => Real.pi * (1 / ((n : ℝ) + 4))) atTop (𝓝 (0 : ℝ)) := by
      simpa using h.const_mul Real.pi
    refine h2.congr fun n => ?_
    unfold eps; ring
  have hrhs_tend : Tendsto (fun n => G (Real.pi - eps n) - G (eps n)) atTop (𝓝 (0 : ℝ)) := by
    have h1 : Tendsto (fun n => G (Real.pi - eps n)) atTop (𝓝 (G Real.pi)) :=
      (hG_cont.tendsto Real.pi).comp (by simpa using tendsto_const_nhds.sub heps_tend)
    have h2 : Tendsto (fun n => G (eps n)) atTop (𝓝 (G 0)) :=
      (hG_cont.tendsto 0).comp heps_tend
    have hG0 : G 0 = 0 := by simp [G]
    have hGpi : G Real.pi = 0 := by simp [G]
    simpa [hG0, hGpi] using h1.sub h2
  have hlhs_tend : Tendsto (fun n => ∫ φ in Set.Icc (eps n) (Real.pi - eps n), G' φ) atTop
      (𝓝 (∫ φ in Set.Icc 0 Real.pi, G' φ)) := by
    have heq : ∀ n, ∫ φ in Set.Icc (eps n) (Real.pi - eps n), G' φ =
        ∫ φ in Set.Icc 0 Real.pi, Set.indicator (Set.Icc (eps n) (Real.pi - eps n)) G' φ := by
      intro n
      have hsub : Set.Icc (eps n) (Real.pi - eps n) ⊆ Set.Icc 0 Real.pi :=
        fun φ hφ => ⟨le_trans (heps_pos n).le hφ.1, le_trans hφ.2 (by linarith [heps_pos n])⟩
      rw [setIntegral_indicator measurableSet_Icc, Set.inter_eq_right.mpr hsub]
    simp_rw [heq]
    refine tendsto_integral_of_dominated_convergence (fun φ => ‖G' φ‖)
      (fun n => hint_G'.aestronglyMeasurable.indicator measurableSet_Icc) hint_G'.norm
      (fun n => ae_of_all _ fun φ => norm_indicator_le_norm_self G' φ) ?_
    filter_upwards [ae_Ioo_of_Icc] with φ hφ
    refine tendsto_const_nhds.congr' ?_
    have hev1 : ∀ᶠ n in atTop, eps n < φ :=
      heps_tend.eventually (gt_mem_nhds hφ.1)
    have hev2 : ∀ᶠ n in atTop, eps n < Real.pi - φ :=
      heps_tend.eventually (gt_mem_nhds (by linarith [hφ.2]))
    filter_upwards [hev1, hev2] with n hn1 hn2
    have hmem : φ ∈ Set.Icc (eps n) (Real.pi - eps n) := ⟨hn1.le, by linarith⟩
    exact (Set.indicator_of_mem hmem G').symm
  have hzero : ∫ φ in Set.Icc 0 Real.pi, G' φ = 0 := by
    simp_rw [hftc_n] at hlhs_tend
    exact tendsto_nhds_unique hlhs_tend hrhs_tend
  have hexpand : ∫ φ in Set.Icc 0 Real.pi, G' φ =
      (1 / 4 : ℝ) * ((4 * (k : ℝ) + 3) * J (k + 1) - (4 * (k : ℝ) + 1) * J k) := by
    unfold G' J
    rw [integral_const_mul, integral_sub ((integrableOn_jIntegrand (k + 1)).const_mul _)
      ((integrableOn_jIntegrand k).const_mul _), integral_const_mul, integral_const_mul]
  rw [hexpand] at hzero
  have hden : (4 * (k : ℝ) + 3) ≠ 0 := by positivity
  have hlin : (4 * (k : ℝ) + 3) * J (k + 1) = (4 * (k : ℝ) + 1) * J k := by linarith
  field_simp [hden]; linarith

private lemma J_pos (k : ℕ) : 0 < J k := by
  induction k with
  | zero => exact lt_of_lt_of_le Real.pi_pos J_zero_ge_pi
  | succ k ih =>
    rw [J_recurrence k]
    exact mul_pos (div_pos (by positivity) (by positivity)) ih

private lemma J_sq_bounds (k : ℕ) (hk : 1 ≤ k) :
    J 0 ^ 2 / 9 / (k : ℝ) ≤ J k ^ 2 ∧ J k ^ 2 ≤ J 0 ^ 2 / 4 / (k : ℝ) := by
  have hJ1 : J 1 = (1 / 3 : ℝ) * J 0 := by
    have h := J_recurrence 0; norm_num at h; exact h
  have hlower : ∀ m : ℕ, 1 ≤ m → J 0 ^ 2 / 9 ≤ (m : ℝ) * J m ^ 2 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [hJ1]; ring_nf; linarith [sq_nonneg (J 0)]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hstep : (m : ℝ) * J m ^ 2 ≤ ((m + 1 : ℕ) : ℝ) * J (m + 1) ^ 2 := by
          rw [J_recurrence m, mul_pow, div_pow]
          have hden : (0 : ℝ) < (4 * (m : ℝ) + 3) ^ 2 := by positivity
          have hnum : (m : ℝ) * (4 * (m : ℝ) + 3) ^ 2 ≤
              ((m : ℝ) + 1) * (4 * (m : ℝ) + 1) ^ 2 := by nlinarith
          have hrat : (m : ℝ) ≤
              ((m : ℝ) + 1) * (4 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) + 3) ^ 2 :=
            (le_div_iff₀ hden).mpr hnum
          have hmul := mul_le_mul_of_nonneg_right hrat (sq_nonneg (J m))
          have hrw : ((m + 1 : ℕ) : ℝ) * ((4 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) + 3) ^ 2 * J m ^ 2) =
              (((m : ℝ) + 1) * (4 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) + 3) ^ 2) * J m ^ 2 := by
            push_cast; ring
          rw [hrw]; exact hmul
        exact le_trans (ih hm1) hstep
  have hupper : ∀ m : ℕ, 1 ≤ m → (4 * (m : ℝ) + 1) * J m ^ 2 ≤ J 0 ^ 2 := by
    intro m hm
    induction m with
    | zero => omega
    | succ m ih =>
      by_cases hm0 : m = 0
      · subst hm0; simp [hJ1]; nlinarith [sq_nonneg (J 0)]
      · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm0
        have hstep : (4 * ((m + 1 : ℕ) : ℝ) + 1) * J (m + 1) ^ 2 ≤
            (4 * (m : ℝ) + 1) * J m ^ 2 := by
          rw [J_recurrence m, mul_pow, div_pow]
          have hden : (0 : ℝ) < (4 * (m : ℝ) + 3) ^ 2 := by positivity
          have hnum : (4 * ((m : ℝ) + 1) + 1) * (4 * (m : ℝ) + 1) ^ 2 ≤
              (4 * (m : ℝ) + 1) * (4 * (m : ℝ) + 3) ^ 2 := by nlinarith
          have hrat : (4 * ((m : ℝ) + 1) + 1) * (4 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) + 3) ^ 2 ≤
              4 * (m : ℝ) + 1 :=
            (div_le_iff₀ hden).mpr hnum
          have hmul := mul_le_mul_of_nonneg_right hrat (sq_nonneg (J m))
          have hrw : (4 * ((m + 1 : ℕ) : ℝ) + 1) *
              ((4 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) + 3) ^ 2 * J m ^ 2) =
              ((4 * ((m : ℝ) + 1) + 1) * (4 * (m : ℝ) + 1) ^ 2 / (4 * (m : ℝ) + 3) ^ 2) *
                J m ^ 2 := by push_cast; ring
          rw [hrw]; exact hmul
        exact le_trans hstep (ih hm1)
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
  constructor
  · rw [div_le_iff₀ hk_pos]; linarith [hlower k hk]
  · rw [le_div_iff₀ hk_pos]
    have hu := hupper k hk
    nlinarith [sq_nonneg (J k)]

private lemma hHat_pos (k : ℕ) : 0 < hHat k :=
  mul_pos (inv_pos.mpr (mul_pos Real.pi_pos (Real.sqrt_pos.mpr (by norm_num)))) (J_pos k)

private lemma hHat_le_zero (k : ℕ) : hHat k ≤ hHat 0 := by
  unfold hHat
  have hJ : J k ≤ J 0 := by
    induction k with
    | zero => exact le_rfl
    | succ k ih =>
      rw [J_recurrence k]
      have hrat : (4 * (k : ℝ) + 1) / (4 * (k : ℝ) + 3) ≤ 1 := by
        rw [div_le_one (by positivity)]; linarith
      exact le_trans (mul_le_of_le_one_left (J_pos k).le hrat) ih
  exact mul_le_mul_of_nonneg_left hJ (by positivity)

private lemma four_pi_hHat_sq_bounds (k : ℕ) (hk : 1 ≤ k) :
    2 * J 0 ^ 2 / (9 * Real.pi) / (k : ℝ) ≤ 4 * Real.pi * hHat k ^ 2 ∧
    4 * Real.pi * hHat k ^ 2 ≤ J 0 ^ 2 / (2 * Real.pi) / (k : ℝ) := by
  have heq : 4 * Real.pi * hHat k ^ 2 = (2 / Real.pi) * J k ^ 2 := by
    unfold hHat
    rw [mul_pow, inv_pow, mul_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    field_simp; ring
  rw [heq]
  rcases J_sq_bounds k hk with ⟨hl, hu⟩
  have hpi : 0 < Real.pi := Real.pi_pos
  constructor
  · calc 2 * J 0 ^ 2 / (9 * Real.pi) / (k : ℝ)
        = (2 / Real.pi) * (J 0 ^ 2 / 9 / (k : ℝ)) := by ring
      _ ≤ (2 / Real.pi) * J k ^ 2 := mul_le_mul_of_nonneg_left hl (by positivity)
  · calc (2 / Real.pi) * J k ^ 2
        ≤ (2 / Real.pi) * (J 0 ^ 2 / 4 / (k : ℝ)) := mul_le_mul_of_nonneg_left hu (by positivity)
      _ = J 0 ^ 2 / (2 * Real.pi) / (k : ℝ) := by ring

private lemma integrableOn_hPerReal : IntegrableOn hPerReal fullCircle volume := by
  have hhalf : IntegrableOn
      (fun θ => (Real.sqrt 2)⁻¹ * (Real.sqrt (Real.sin ((1 / 2 : ℝ) * θ)))⁻¹)
      fullCircle volume := by
    have hi : IntervalIntegrable (fun φ => (Real.sqrt (Real.sin φ))⁻¹) volume 0 Real.pi := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le Real.pi_pos.le,
        ← integrableOn_Icc_iff_Ioc]
      exact integrableOn_inv_sqrt_sin
    have hcomp := hi.comp_mul_left (c := (1 / 2 : ℝ))
    have ha : (0 : ℝ) / (1 / 2 : ℝ) = 0 := by ring
    have hb : Real.pi / (1 / 2 : ℝ) = 2 * Real.pi := by ring
    rw [ha, hb, intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity),
      ← integrableOn_Icc_iff_Ioc] at hcomp
    exact hcomp.const_mul _
  refine hhalf.congr_fun_ae ?_
  filter_upwards [ae_Ioo_of_Icc] with θ hθ
  unfold hPerReal
  rw [circleDist_eq_two_abs_sin, sub_zero]
  have hsin_pos : 0 < Real.sin (θ / 2) :=
    Real.sin_pos_of_pos_of_lt_pi (by linarith [hθ.1]) (by linarith [hθ.2])
  rw [abs_of_pos hsin_pos, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
  have hdiv : (1 / 2 : ℝ) * θ = θ / 2 := by ring
  rw [hdiv]

private lemma integrableOn_hPerReal_sub (s : ℝ) :
    IntegrableOn (fun u => hPerReal (u - s)) fullCircle volume := by
  have h0_int : IntervalIntegrable hPerReal volume 0 (2 * Real.pi) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity),
      ← integrableOn_Icc_iff_Ioc]
    exact integrableOn_hPerReal
  have hshift : ∀ k : ℤ, IntegrableOn hPerReal
      (Set.Icc ((k : ℝ) * (2 * Real.pi)) (((k : ℝ) + 1) * (2 * Real.pi))) volume := by
    intro k
    have hcomp := h0_int.comp_sub_right ((k : ℝ) * (2 * Real.pi))
    have ha : (0 : ℝ) + (k : ℝ) * (2 * Real.pi) = (k : ℝ) * (2 * Real.pi) := zero_add _
    have hb : 2 * Real.pi + (k : ℝ) * (2 * Real.pi) = ((k : ℝ) + 1) * (2 * Real.pi) := by ring
    rw [ha, hb, intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos]),
      ← integrableOn_Icc_iff_Ioc] at hcomp
    have hper : ∀ x, hPerReal (x - (k : ℝ) * (2 * Real.pi)) = hPerReal x := by
      intro x
      have hp : Function.Periodic hPerReal (2 * Real.pi) := hPerReal_periodic
      simpa [sub_eq_add_neg, neg_mul] using hp.int_mul (-k) x
    simpa [hper] using hcomp
  let m : ℤ := ⌊(-s) / (2 * Real.pi)⌋
  have hm1 : (m : ℝ) * (2 * Real.pi) ≤ -s := by
    have := Int.floor_le ((-s) / (2 * Real.pi))
    have h := mul_le_mul_of_nonneg_right this (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rwa [div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)] at h
  have hm2 : 2 * Real.pi - s ≤ ((m : ℝ) + 2) * (2 * Real.pi) := by
    have := Int.lt_floor_add_one ((-s) / (2 * Real.pi))
    have h := mul_le_mul_of_nonneg_right this.le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)
    rw [div_mul_cancel₀ _ (by positivity : (2 * Real.pi) ≠ 0)] at h
    linarith
  have hcov : Set.Icc (-s) (2 * Real.pi - s) ⊆
      Set.Icc ((m : ℝ) * (2 * Real.pi)) (((m : ℝ) + 1) * (2 * Real.pi)) ∪
      Set.Icc (((m + 1 : ℤ) : ℝ) * (2 * Real.pi)) ((((m + 1 : ℤ) : ℝ) + 1) * (2 * Real.pi)) := by
    intro x hx
    simp only [Set.mem_Icc, Set.mem_union, Int.cast_add, Int.cast_one] at hx ⊢
    rcases le_total x (((m : ℝ) + 1) * (2 * Real.pi)) with hle | hge
    · exact Or.inl ⟨by linarith, hle⟩
    · exact Or.inr ⟨hge, by linarith⟩
  have hint_shift : IntervalIntegrable hPerReal volume (-s) (2 * Real.pi - s) := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le (by linarith [Real.pi_pos]),
      ← integrableOn_Icc_iff_Ioc]
    exact ((hshift m).union (hshift (m + 1))).mono_set hcov
  have hcomp := hint_shift.comp_sub_right s
  rw [show -s + s = (0 : ℝ) by ring, show 2 * Real.pi - s + s = 2 * Real.pi by ring,
    intervalIntegrable_iff_integrableOn_Ioc_of_le (by positivity),
    ← integrableOn_Icc_iff_Ioc] at hcomp
  exact hcomp

private lemma integral_hPerReal_mul_cos (k : ℕ) :
    (2 * Real.pi)⁻¹ * ∫ θ in fullCircle, hPerReal θ * Real.cos ((k : ℝ) * θ) = hHat k := by
  rw [fullCircle, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hcomp := intervalIntegral.integral_comp_mul_left
    (f := fun θ => hPerReal θ * Real.cos ((k : ℝ) * θ)) (a := (0 : ℝ)) (b := Real.pi)
    (by norm_num : (2 : ℝ) ≠ 0)
  simp only [mul_zero, smul_eq_mul] at hcomp
  have hJ : ∫ φ in (0 : ℝ)..Real.pi, hPerReal (2 * φ) * Real.cos ((k : ℝ) * (2 * φ)) =
      (Real.sqrt 2)⁻¹ * J k := by
    rw [intervalIntegral.integral_of_le Real.pi_pos.le,
      ← MeasureTheory.integral_Icc_eq_integral_Ioc, J, ← integral_const_mul]
    refine setIntegral_congr_ae measurableSet_Icc ?_
    rw [← ae_restrict_iff' measurableSet_Icc]
    filter_upwards [ae_Ioo_of_Icc] with φ hφ
    unfold hPerReal jIntegrand
    rw [circleDist_eq_two_abs_sin, sub_zero,
      show (2 * φ) / 2 = φ by ring,
      abs_of_pos (Real.sin_pos_of_pos_of_lt_pi hφ.1 hφ.2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2), mul_inv]
    have hmul : (k : ℝ) * (2 * φ) = 2 * (k : ℝ) * φ := by ring
    rw [hmul]; ring
  rw [hJ] at hcomp
  have htot : ∫ θ in (0 : ℝ)..(2 * Real.pi), hPerReal θ * Real.cos ((k : ℝ) * θ) =
      2 * ((Real.sqrt 2)⁻¹ * J k) := by linarith
  rw [htot]
  unfold hHat
  have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
  have hsq : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  field_simp

private lemma integral_hPerReal_mul_sin (k : ℕ) :
    ∫ θ in fullCircle, hPerReal θ * Real.sin ((k : ℝ) * θ) = 0 := by
  rw [fullCircle, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hsub := intervalIntegral.integral_comp_sub_left
    (fun θ => hPerReal θ * Real.sin ((k : ℝ) * θ)) (2 * Real.pi) (a := (0 : ℝ)) (b := 2 * Real.pi)
  simp only [sub_self, sub_zero] at hsub
  have hneg : ∀ θ, hPerReal (2 * Real.pi - θ) * Real.sin ((k : ℝ) * (2 * Real.pi - θ)) =
      -(hPerReal θ * Real.sin ((k : ℝ) * θ)) := by
    intro θ
    have hh : hPerReal (2 * Real.pi - θ) = hPerReal θ := by
      rw [show 2 * Real.pi - θ = -θ + 2 * Real.pi by ring, hPerReal_periodic, hPerReal_neg]
    have hs : Real.sin ((k : ℝ) * (2 * Real.pi - θ)) = -Real.sin ((k : ℝ) * θ) := by
      have h1 : (k : ℝ) * (2 * Real.pi - θ) = ((2 * k : ℕ) : ℝ) * Real.pi - (k : ℝ) * θ := by
        push_cast; ring
      rw [h1, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
      simp
    rw [hh, hs]; ring
  simp_rw [hneg, intervalIntegral.integral_neg] at hsub
  linarith

private lemma integral_hPerReal_sub_cos_sub (k : ℕ) (t s : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ u in fullCircle,
        Real.cos ((k : ℝ) * (t - u)) * hPerReal (u - s) =
      hHat k * Real.cos ((k : ℝ) * (t - s)) := by
  rw [fullCircle, MeasureTheory.integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hrewrite : (fun u => Real.cos ((k : ℝ) * (t - u)) * hPerReal (u - s)) =
      fun u => (fun x => Real.cos ((k : ℝ) * ((t - s) - x)) * hPerReal x) (u - s) := by
    funext u; congr 2; ring
  rw [hrewrite, intervalIntegral.integral_comp_sub_right
    (fun x => Real.cos ((k : ℝ) * ((t - s) - x)) * hPerReal x) s]
  have hper : Function.Periodic (fun x => Real.cos ((k : ℝ) * ((t - s) - x)) * hPerReal x)
      (2 * Real.pi) := by
    intro x
    dsimp only
    rw [hPerReal_periodic]
    congr 1
    have h1 : (k : ℝ) * ((t - s) - (x + 2 * Real.pi)) =
        (k : ℝ) * ((t - s) - x) - ((2 * k : ℕ) : ℝ) * Real.pi := by push_cast; ring
    rw [h1, Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]
    simp
  have hshift := hper.intervalIntegral_add_eq (-s) 0
  rw [zero_add, show -s + 2 * Real.pi = 2 * Real.pi - s by ring] at hshift
  rw [zero_sub, hshift, intervalIntegral.integral_of_le (by positivity),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  have hexpand : (fun x => Real.cos ((k : ℝ) * ((t - s) - x)) * hPerReal x) =
      fun x => Real.cos ((k : ℝ) * (t - s)) * (hPerReal x * Real.cos ((k : ℝ) * x)) +
        Real.sin ((k : ℝ) * (t - s)) * (hPerReal x * Real.sin ((k : ℝ) * x)) := by
    funext x; rw [mul_sub, Real.cos_sub]; ring
  rw [hexpand]
  have hmeas_h : Measurable hPerReal :=
    (Real.continuous_sqrt.comp (continuous_circleDist.comp
      (continuous_id.prodMk (continuous_const (y := (0 : ℝ)))))).measurable.inv
  have hi1 : IntegrableOn (fun x => Real.cos ((k : ℝ) * (t - s)) *
      (hPerReal x * Real.cos ((k : ℝ) * x))) fullCircle volume := by
    have hm1 : Measurable (fun x => hPerReal x * Real.cos ((k : ℝ) * x)) :=
      hmeas_h.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id)).measurable
    refine (integrableOn_hPerReal.mono' hm1.aestronglyMeasurable (ae_of_all _
      fun x => ?_)).const_mul _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hPerReal_nonneg x)]
    exact mul_le_of_le_one_right (hPerReal_nonneg x) (Real.abs_cos_le_one _)
  have hi2 : IntegrableOn (fun x => Real.sin ((k : ℝ) * (t - s)) *
      (hPerReal x * Real.sin ((k : ℝ) * x))) fullCircle volume := by
    have hm2 : Measurable (fun x => hPerReal x * Real.sin ((k : ℝ) * x)) :=
      hmeas_h.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)).measurable
    refine (integrableOn_hPerReal.mono' hm2.aestronglyMeasurable (ae_of_all _
      fun x => ?_)).const_mul _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (hPerReal_nonneg x)]
    exact mul_le_of_le_one_right (hPerReal_nonneg x) (Real.abs_sin_le_one _)
  change (2 * Real.pi)⁻¹ * ∫ x in fullCircle,
      (Real.cos ((k : ℝ) * (t - s)) * (hPerReal x * Real.cos ((k : ℝ) * x)) +
       Real.sin ((k : ℝ) * (t - s)) * (hPerReal x * Real.sin ((k : ℝ) * x))) = _
  rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul,
    integral_hPerReal_mul_sin k, mul_zero, add_zero]
  have hc := integral_hPerReal_mul_cos k
  calc (2 * Real.pi)⁻¹ * (Real.cos ((k : ℝ) * (t - s)) *
          ∫ x in fullCircle, hPerReal x * Real.cos ((k : ℝ) * x))
      = ((2 * Real.pi)⁻¹ * ∫ x in fullCircle, hPerReal x * Real.cos ((k : ℝ) * x)) *
          Real.cos ((k : ℝ) * (t - s)) := by ring
    _ = hHat k * Real.cos ((k : ℝ) * (t - s)) := by rw [hc]

private lemma poisson_conv_hPerReal {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t s : ℝ) :
    (2 * Real.pi)⁻¹ * ∫ u in fullCircle, poissonK r (t - u) * hPerReal (u - s) =
      hHat 0 + 2 * ∑' k : ℕ, r ^ (k + 1) * hHat (k + 1) * Real.cos ((k + 1 : ℝ) * (t - s)) := by
  have heq : (fun u => poissonK r (t - u) * hPerReal (u - s)) =
      fun u => hPerReal (u - s) + 2 * ∑' k : ℕ,
        r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u)) * hPerReal (u - s) := by
    funext u
    rw [poissonK_eq_tsum hr0 hr1 (t - u), add_mul, one_mul, mul_assoc, ← tsum_mul_right]
  have hp_bd : ∀ u, ‖poissonK r (t - u) * hPerReal (u - s)‖ ≤
      ((1 + r) / (1 - r)) * hPerReal (u - s) := by
    intro u
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (poissonK_pos hr0 hr1 _), abs_of_nonneg (hPerReal_nonneg _)]
    refine mul_le_mul_of_nonneg_right ?_ (hPerReal_nonneg _)
    unfold poissonK
    have hden : (1 - r) ^ 2 ≤ 1 - 2 * r * Real.cos (t - u) + r ^ 2 := by
      rw [poissonDenom_eq]; linarith [mul_nonneg hr0 (sq_nonneg (circleDist (t - u) 0))]
    have hpos : 0 < (1 - r) ^ 2 := sq_pos_of_pos (by linarith)
    calc (1 - r ^ 2) / (1 - 2 * r * Real.cos (t - u) + r ^ 2)
        ≤ (1 - r ^ 2) / (1 - r) ^ 2 := div_le_div_of_nonneg_left (by nlinarith) hpos hden
      _ = (1 + r) / (1 - r) := by
          have hne : 1 - r ≠ 0 := by linarith
          field_simp; ring
  have hint_p :
      IntegrableOn (fun u => poissonK r (t - u) * hPerReal (u - s)) fullCircle volume := by
    refine ((integrableOn_hPerReal_sub s).const_mul ((1 + r) / (1 - r))).mono' ?_
      (ae_of_all _ hp_bd)
    have hm1 : Measurable (fun u => poissonK r (t - u)) :=
      (continuous_poissonK_sub hr0 hr1 t).measurable
    have hm2 : Measurable (fun u => hPerReal (u - s)) :=
      (Real.continuous_sqrt.comp (continuous_circleDist.comp
        ((continuous_id.sub continuous_const).prodMk continuous_const))).measurable.inv
    exact (hm1.mul hm2).aestronglyMeasurable
  have hint_s : IntegrableOn (fun u => 2 * ∑' k : ℕ,
      r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u)) * hPerReal (u - s)) fullCircle volume := by
    have hsub : (fun u => 2 * ∑' k : ℕ,
        r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u)) * hPerReal (u - s)) =
        fun u => poissonK r (t - u) * hPerReal (u - s) - hPerReal (u - s) := by
      funext u; linarith [congrFun heq u]
    rw [hsub]; exact hint_p.sub (integrableOn_hPerReal_sub s)
  rw [heq, integral_add (integrableOn_hPerReal_sub s) hint_s, integral_const_mul, mul_add]
  have h0 : (2 * Real.pi)⁻¹ * ∫ u in fullCircle, hPerReal (u - s) = hHat 0 := by
    have := integral_hPerReal_sub_cos_sub 0 t s
    simpa using this
  rw [h0]
  congr 1
  have hfk_int : ∀ k : ℕ, IntegrableOn
      (fun u => r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u)) * hPerReal (u - s))
      fullCircle volume := by
    intro k
    refine ((integrableOn_hPerReal_sub s).const_mul (r ^ (k + 1))).mono' ?_ (ae_of_all _
      fun u => ?_)
    · have hm1 : Measurable (fun u => r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u))) :=
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul (continuous_const.sub continuous_id)))).measurable
      have hm2 : Measurable (fun u => hPerReal (u - s)) :=
        (Real.continuous_sqrt.comp (continuous_circleDist.comp
          ((continuous_id.sub continuous_const).prodMk continuous_const))).measurable.inv
      exact (hm1.mul hm2).aestronglyMeasurable
    · rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hr0 _), abs_of_nonneg (hPerReal_nonneg _)]
      calc r ^ (k + 1) * |Real.cos ((k + 1 : ℝ) * (t - u))| * hPerReal (u - s)
          ≤ r ^ (k + 1) * 1 * hPerReal (u - s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (pow_nonneg hr0 _))
              (hPerReal_nonneg _)
        _ = r ^ (k + 1) * hPerReal (u - s) := by ring
  rw [integral_tsum_of_dom_mul measurableSet_fullCircle
    (f := fun k u => r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u)) * hPerReal (u - s))
    ((summable_geometric_of_lt_one hr0 hr1).mul_left r) (fun k => by positivity)
    (integrableOn_hPerReal_sub s) (fun u _ => hPerReal_nonneg _) hfk_int
    (fun k u _ => by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hr0 _), abs_of_nonneg (hPerReal_nonneg _), pow_succ']
      calc r * r ^ k * |Real.cos ((k + 1 : ℝ) * (t - u))| * hPerReal (u - s)
          ≤ r * r ^ k * 1 * hPerReal (u - s) :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
              (hPerReal_nonneg _)
        _ = r * r ^ k * hPerReal (u - s) := by ring)]
  rw [show (2 * Real.pi)⁻¹ * (2 * ∑' k : ℕ, ∫ u in fullCircle,
      r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u)) * hPerReal (u - s)) =
      2 * ((2 * Real.pi)⁻¹ * ∑' k : ℕ, ∫ u in fullCircle,
      r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u)) * hPerReal (u - s)) by ring]
  congr 1
  rw [← tsum_mul_left]
  refine tsum_congr fun k => ?_
  have hmul : (fun u => r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (t - u)) * hPerReal (u - s)) =
      fun u => r ^ (k + 1) * (Real.cos (((k + 1 : ℕ) : ℝ) * (t - u)) * hPerReal (u - s)) := by
    funext u; push_cast; ring
  rw [hmul, integral_const_mul]
  have hk := integral_hPerReal_sub_cos_sub (k + 1) t s
  push_cast at hk ⊢
  calc (2 * Real.pi)⁻¹ * (r ^ (k + 1) * ∫ u in fullCircle,
          Real.cos (((k : ℝ) + 1) * (t - u)) * hPerReal (u - s))
      = r ^ (k + 1) * ((2 * Real.pi)⁻¹ * ∫ u in fullCircle,
          Real.cos (((k : ℝ) + 1) * (t - u)) * hPerReal (u - s)) := by ring
    _ = r ^ (k + 1) * (hHat (k + 1) * Real.cos (((k : ℝ) + 1) * (t - s))) := by rw [hk]
    _ = r ^ (k + 1) * hHat (k + 1) * Real.cos (((k : ℝ) + 1) * (t - s)) := by ring

/-- Parseval identity for a finite trigonometric polynomial on `[0, 2π]`. -/
private lemma integral_trigPoly_sq (N : ℕ) (a0 : ℝ) (a b : ℕ → ℝ) :
    ∫ t in fullCircle,
        (a0 + ∑ k ∈ Finset.range N,
          (a (k + 1) * Real.cos ((k + 1 : ℝ) * t) + b (k + 1) * Real.sin ((k + 1 : ℝ) * t))) ^ 2 =
      2 * Real.pi * a0 ^ 2 +
        Real.pi * ∑ k ∈ Finset.range N, (a (k + 1) ^ 2 + b (k + 1) ^ 2) := by
  have := isFiniteMeasure_volume_fullCircle
  let fk : ℕ → ℝ → ℝ := fun k t =>
    a (k + 1) * Real.cos ((k + 1 : ℝ) * t) + b (k + 1) * Real.sin ((k + 1 : ℝ) * t)
  have hfk_cont : ∀ k, Continuous (fk k) := fun k =>
    (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
      (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))
  let S : ℝ → ℝ := fun t => ∑ k ∈ Finset.range N, fk k t
  have hS_cont : Continuous S := continuous_finsetSum _ fun k _ => hfk_cont k
  have hS_int0 : ∫ t in fullCircle, S t = 0 := by
    dsimp only [S]
    rw [integral_finsetSum _ fun k _ =>
      (hfk_cont k).continuousOn.integrableOn_compact isCompact_fullCircle]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hi1 : IntegrableOn (fun t => a (k + 1) * Real.cos ((k + 1 : ℝ) * t)) fullCircle volume :=
      (continuous_const.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
        isCompact_fullCircle
    have hi2 : IntegrableOn (fun t => b (k + 1) * Real.sin ((k + 1 : ℝ) * t)) fullCircle volume :=
      (continuous_const.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
        isCompact_fullCircle
    dsimp only [fk]
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hc := integral_cos_nat_mul_fullCircle (k + 1) (Nat.succ_pos k)
    have hs := integral_sin_nat_mul_fullCircle (k + 1) (Nat.succ_pos k)
    push_cast at hc hs
    rw [hc, hs]; ring
  have hS_sq : ∫ t in fullCircle, S t ^ 2 =
      Real.pi * ∑ k ∈ Finset.range N, (a (k + 1) ^ 2 + b (k + 1) ^ 2) := by
    have hexp : ∀ t, S t ^ 2 =
        ∑ k ∈ Finset.range N, ∑ j ∈ Finset.range N, fk k t * fk j t := by
      intro t
      dsimp only [S]
      rw [sq, Finset.sum_mul]
      refine Finset.sum_congr rfl fun k _ => Finset.mul_sum _ _ _
    simp_rw [hexp]
    have hi_outer : ∀ k ∈ Finset.range N,
        IntegrableOn (fun t => ∑ j ∈ Finset.range N, fk k t * fk j t) fullCircle volume :=
      fun k _ => (continuous_finsetSum _ fun j _ =>
        (hfk_cont k).mul (hfk_cont j)).continuousOn.integrableOn_compact isCompact_fullCircle
    rw [integral_finsetSum (f := fun k t => ∑ j ∈ Finset.range N, fk k t * fk j t) _ hi_outer]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hi_inner : ∀ j ∈ Finset.range N,
        IntegrableOn (fun t => fk k t * fk j t) fullCircle volume :=
      fun j _ => ((hfk_cont k).mul (hfk_cont j)).continuousOn.integrableOn_compact
        isCompact_fullCircle
    rw [integral_finsetSum (f := fun j t => fk k t * fk j t) _ hi_inner]
    have hinner : ∀ j ∈ Finset.range N,
        ∫ t in fullCircle, fk k t * fk j t =
        if j = k then Real.pi * (a (k + 1) ^ 2 + b (k + 1) ^ 2) else 0 := by
      intro j _
      have hterm : (fun t => fk k t * fk j t) =
          fun t =>
            (a (k + 1) * a (j + 1)) *
              (Real.cos (((k + 1 : ℕ) : ℝ) * t) * Real.cos (((j + 1 : ℕ) : ℝ) * t)) +
            (a (k + 1) * b (j + 1)) *
              (Real.cos (((k + 1 : ℕ) : ℝ) * t) * Real.sin (((j + 1 : ℕ) : ℝ) * t)) +
            (b (k + 1) * a (j + 1)) *
              (Real.cos (((j + 1 : ℕ) : ℝ) * t) * Real.sin (((k + 1 : ℕ) : ℝ) * t)) +
            (b (k + 1) * b (j + 1)) *
              (Real.sin (((k + 1 : ℕ) : ℝ) * t) * Real.sin (((j + 1 : ℕ) : ℝ) * t)) := by
        funext t; dsimp only [fk]; push_cast; ring
      rw [hterm]
      have hi : ∀ f : ℝ → ℝ, Continuous f → IntegrableOn f fullCircle volume :=
        fun f hf => hf.continuousOn.integrableOn_compact isCompact_fullCircle
      rw [integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
        integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
        integral_add (hi _ (by fun_prop)) (hi _ (by fun_prop)),
        integral_const_mul, integral_const_mul, integral_const_mul, integral_const_mul,
        integral_cos_mul_cos_fullCircle, integral_cos_mul_sin_fullCircle,
        integral_cos_mul_sin_fullCircle, integral_sin_mul_sin_fullCircle]
      by_cases hjk : j = k
      · subst hjk; simp; ring
      · simp [hjk, Ne.symm hjk]
    rw [Finset.sum_congr rfl hinner, Finset.sum_ite_eq' (Finset.range N) k, if_pos hk]
  have hsq_eq : (fun t => (a0 + S t) ^ 2) = fun t => a0 ^ 2 + 2 * a0 * S t + S t ^ 2 := by
    funext t; ring
  change ∫ t in fullCircle, (a0 + S t) ^ 2 = _
  rw [hsq_eq]
  have hi_c : IntegrableOn (fun _ : ℝ => a0 ^ 2) fullCircle volume := integrable_const _
  have hi_m : IntegrableOn (fun t => 2 * a0 * S t) fullCircle volume :=
    (continuous_const.mul hS_cont).continuousOn.integrableOn_compact isCompact_fullCircle
  have hi_cm : IntegrableOn (fun t => a0 ^ 2 + 2 * a0 * S t) fullCircle volume := hi_c.add hi_m
  have hi_s : IntegrableOn (fun t => S t ^ 2) fullCircle volume :=
    (hS_cont.pow 2).continuousOn.integrableOn_compact isCompact_fullCircle
  rw [integral_add hi_cm hi_s, integral_add hi_c hi_m, integral_const_mul, hS_int0,
    mul_zero, add_zero, hS_sq]
  rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
    volume_fullCircle, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]

/-- Poisson-regularized periodic Riesz `1/2`-potential of `μ`. -/
private noncomputable def Vr (μ : Measure ℝ) (r t : ℝ) : ℝ :=
  hHat 0 * (μ fullCircle).toReal +
    2 * ∑' k : ℕ, r ^ (k + 1) * hHat (k + 1) *
      (muCos μ (k + 1) * Real.cos ((k + 1 : ℝ) * t) +
       muSin μ (k + 1) * Real.sin ((k + 1 : ℝ) * t))

private lemma lintegral_poissonK_mul_rieszPer {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t s : ℝ) :
    ∫⁻ u in fullCircle,
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK r (t - u)) * rieszPerKernel s u =
      ENNReal.ofReal (hHat 0 + 2 * ∑' k : ℕ,
        r ^ (k + 1) * hHat (k + 1) * Real.cos ((k + 1 : ℝ) * (t - s))) := by
  have hae : ∀ᵐ u ∂(volume.restrict fullCircle),
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK r (t - u)) * rieszPerKernel s u =
      ENNReal.ofReal ((2 * Real.pi)⁻¹ * (poissonK r (t - u) * hPerReal (u - s))) := by
    filter_upwards [rieszPerKernel_ae_eq_hPerReal s] with u hu
    rw [hu, ← ENNReal.ofReal_mul (mul_nonneg (by positivity) (poissonK_pos hr0 hr1 _).le),
      mul_assoc]
  rw [lintegral_congr_ae hae]
  have hm_h : Measurable (fun u => hPerReal (u - s)) :=
    (Real.continuous_sqrt.comp (continuous_circleDist.comp
      ((continuous_id.sub (continuous_const (y := s))).prodMk
        (continuous_const (y := (0 : ℝ)))))).measurable.inv
  have hm_p : Measurable (fun u => poissonK r (t - u) * hPerReal (u - s)) :=
    (continuous_poissonK_sub hr0 hr1 t).measurable.mul hm_h
  have hint_p : IntegrableOn (fun u => (2 * Real.pi)⁻¹ * (poissonK r (t - u) * hPerReal (u - s)))
      fullCircle volume := by
    refine (((integrableOn_hPerReal_sub s).const_mul ((1 + r) / (1 - r))).mono'
      hm_p.aestronglyMeasurable (ae_of_all _ fun u => ?_)).const_mul _
    rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
      abs_of_pos (poissonK_pos hr0 hr1 _), abs_of_nonneg (hPerReal_nonneg _)]
    exact mul_le_mul_of_nonneg_right (poissonK_le_bound hr0 hr1 (t - u)) (hPerReal_nonneg _)
  rw [← ofReal_integral_eq_lintegral_ofReal hint_p
    (ae_of_all _ fun u => mul_nonneg (by positivity)
      (mul_nonneg (poissonK_pos hr0 hr1 _).le (hPerReal_nonneg _))),
    integral_const_mul, poisson_conv_hPerReal hr0 hr1 t s]

private lemma continuous_poisson_riesz_series {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    Continuous (fun s => ∑' k : ℕ,
      r ^ (k + 1) * hHat (k + 1) * Real.cos ((k + 1 : ℝ) * (t - s))) := by
  refine continuous_tsum (f := fun k s =>
      r ^ (k + 1) * hHat (k + 1) * Real.cos ((k + 1 : ℝ) * (t - s)))
    (fun k => continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul (continuous_const.sub continuous_id))))
    (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_right (hHat 0))
    (fun k s => ?_)
  rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (pow_nonneg hr0 _), abs_of_pos (hHat_pos _), pow_succ']
  calc r * r ^ k * hHat (k + 1) * |Real.cos ((k + 1 : ℝ) * (t - s))|
      ≤ r * r ^ k * hHat 0 * 1 :=
        mul_le_mul (mul_le_mul_of_nonneg_left (hHat_le_zero _) (by positivity))
          (Real.abs_cos_le_one _) (abs_nonneg _) (mul_nonneg (by positivity) (hHat_pos 0).le)
    _ = r * r ^ k * hHat 0 := mul_one _

private lemma Vr_eq_integral (μ : Measure ℝ) [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    Vr μ r t = ∫ s in fullCircle, (hHat 0 + 2 * ∑' k : ℕ,
      r ^ (k + 1) * hHat (k + 1) * Real.cos ((k + 1 : ℝ) * (t - s))) ∂μ := by
  have hi_sum : IntegrableOn (fun s => 2 * ∑' k : ℕ,
      r ^ (k + 1) * hHat (k + 1) * Real.cos ((k + 1 : ℝ) * (t - s))) fullCircle μ :=
    (continuous_const.mul
      (continuous_poisson_riesz_series hr0 hr1 t)).continuousOn.integrableOn_compact
      isCompact_fullCircle
  rw [integral_add (integrable_const _) hi_sum, integral_const_mul]
  have hconst : ∫ _ in fullCircle, hHat 0 ∂μ = hHat 0 * (μ fullCircle).toReal := by
    simp [Measure.real, mul_comm]
  rw [hconst, Vr]
  congr 2
  have hfk_int : ∀ k : ℕ, IntegrableOn
      (fun s => r ^ (k + 1) * hHat (k + 1) * Real.cos ((k + 1 : ℝ) * (t - s)))
      fullCircle μ := fun k =>
    (continuous_const.mul (Real.continuous_cos.comp
      (continuous_const.mul
        (continuous_const.sub continuous_id)))).continuousOn.integrableOn_compact
      isCompact_fullCircle
  rw [integral_tsum_of_uniform_bound measurableSet_fullCircle (measure_ne_top μ fullCircle)
    (f := fun k s => r ^ (k + 1) * hHat (k + 1) * Real.cos ((k + 1 : ℝ) * (t - s)))
    (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_right (hHat 0))
    (fun k => mul_nonneg (by positivity) (hHat_pos 0).le) hfk_int
    (fun k s _ => by
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hr0 _), abs_of_pos (hHat_pos _), pow_succ']
      calc r * r ^ k * hHat (k + 1) * |Real.cos ((k + 1 : ℝ) * (t - s))|
          ≤ r * r ^ k * hHat 0 * 1 :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hHat_le_zero _) (by positivity))
              (Real.abs_cos_le_one _) (abs_nonneg _)
              (mul_nonneg (by positivity) (hHat_pos 0).le)
        _ = r * r ^ k * hHat 0 := mul_one _)]
  symm
  refine tsum_congr fun k => ?_
  rw [integral_const_mul]
  have hcos_comm : (fun s => Real.cos ((k + 1 : ℝ) * (t - s))) =
      fun s => Real.cos (((k + 1 : ℕ) : ℝ) * (s - t)) := by
    funext s; rw [← Real.cos_neg]; congr 1; push_cast; ring
  rw [hcos_comm, integral_cos_sub_eq_linear μ (k + 1) t]; push_cast; rfl

private lemma Vr_nonneg (μ : Measure ℝ) [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) : 0 ≤ Vr μ r t := by
  rw [Vr_eq_integral μ hr0 hr1 t]
  refine integral_nonneg fun s => ?_
  rw [← poisson_conv_hPerReal hr0 hr1 t s]
  exact mul_nonneg (by positivity) (integral_nonneg fun u =>
    mul_nonneg (poissonK_pos hr0 hr1 _).le (hPerReal_nonneg _))

private lemma Vr_eq_lintegral (μ : Measure ℝ) [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) (t : ℝ) :
    ENNReal.ofReal (Vr μ r t) =
      ∫⁻ u in fullCircle,
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK r (t - u)) *
          (∫⁻ s in fullCircle, rieszPerKernel s u ∂μ) := by
  have hswap : ∫⁻ u in fullCircle,
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK r (t - u)) *
          (∫⁻ s in fullCircle, rieszPerKernel s u ∂μ) =
      ∫⁻ s in fullCircle,
        (∫⁻ u in fullCircle,
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK r (t - u)) * rieszPerKernel s u) ∂μ := by
    have hmul : ∀ u, ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK r (t - u)) *
          (∫⁻ s in fullCircle, rieszPerKernel s u ∂μ) =
        ∫⁻ s in fullCircle,
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK r (t - u)) * rieszPerKernel s u ∂μ := by
      intro u
      have hm : Measurable (fun s => rieszPerKernel s u) :=
        measurable_rieszPerKernel.comp (measurable_id.prodMk (measurable_const (a := u)))
      exact (lintegral_const_mul (ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK r (t - u))) hm).symm
    simp_rw [hmul]
    have hmeas_prod : Measurable (Function.uncurry fun u s : ℝ =>
        ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK r (t - u)) * rieszPerKernel s u) :=
      (ENNReal.measurable_ofReal.comp
        (continuous_const.mul ((continuous_poissonK_sub hr0 hr1 t).comp
          continuous_fst)).measurable).mul
        (measurable_rieszPerKernel.comp (measurable_snd.prodMk measurable_fst))
    exact lintegral_lintegral_swap hmeas_prod.aemeasurable
  rw [hswap]
  simp_rw [lintegral_poissonK_mul_rieszPer hr0 hr1 t]
  let g : ℝ → ℝ := fun s => hHat 0 + 2 * ∑' k : ℕ,
    r ^ (k + 1) * hHat (k + 1) * Real.cos ((k + 1 : ℝ) * (t - s))
  have hg_nn : ∀ s, 0 ≤ g s := by
    intro s
    rw [show g s = (2 * Real.pi)⁻¹ * ∫ u in fullCircle, poissonK r (t - u) * hPerReal (u - s) from
      (poisson_conv_hPerReal hr0 hr1 t s).symm]
    exact mul_nonneg (by positivity) (integral_nonneg fun u =>
      mul_nonneg (poissonK_pos hr0 hr1 _).le (hPerReal_nonneg _))
  have hg_int : IntegrableOn g fullCircle μ :=
    (continuous_const.add (continuous_const.mul
      (continuous_poisson_riesz_series hr0 hr1 t))).continuousOn.integrableOn_compact
      isCompact_fullCircle
  change ENNReal.ofReal (Vr μ r t) = ∫⁻ s in fullCircle, ENNReal.ofReal (g s) ∂μ
  rw [← ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn), Vr_eq_integral μ hr0 hr1 t]

private lemma integral_Vr_sq (μ : Measure ℝ) [IsFiniteMeasure μ]
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    ∫ t in fullCircle, Vr μ r t ^ 2 =
      2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0 +
        ∑' k : ℕ, 4 * Real.pi * r ^ (2 * (k + 1)) * hHat (k + 1) ^ 2 * muModeSq μ (k + 1) := by
  let a : ℕ → ℝ := fun k => 2 * r ^ k * hHat k * muCos μ k
  let b : ℕ → ℝ := fun k => 2 * r ^ k * hHat k * muSin μ k
  let a0 : ℝ := hHat 0 * (μ fullCircle).toReal
  let VN : ℕ → ℝ → ℝ := fun N t =>
    a0 + ∑ k ∈ Finset.range N,
      (a (k + 1) * Real.cos ((k + 1 : ℝ) * t) + b (k + 1) * Real.sin ((k + 1 : ℝ) * t))
  have hterm_bd : ∀ k t,
      ‖a (k + 1) * Real.cos ((k + 1 : ℝ) * t) + b (k + 1) * Real.sin ((k + 1 : ℝ) * t)‖ ≤
        4 * hHat 0 * (μ fullCircle).toReal * (r * r ^ k) := by
    intro k t
    have hc : |muCos μ (k + 1)| ≤ (μ fullCircle).toReal := abs_muCos_le μ (k + 1)
    have hs : |muSin μ (k + 1)| ≤ (μ fullCircle).toReal := abs_muSin_le μ (k + 1)
    rw [Real.norm_eq_abs]
    calc |a (k + 1) * Real.cos ((k + 1 : ℝ) * t) + b (k + 1) * Real.sin ((k + 1 : ℝ) * t)|
        ≤ |a (k + 1) * Real.cos ((k + 1 : ℝ) * t)| + |b (k + 1) * Real.sin ((k + 1 : ℝ) * t)| :=
          abs_add_le _ _
      _ = |a (k + 1)| * |Real.cos ((k + 1 : ℝ) * t)| +
          |b (k + 1)| * |Real.sin ((k + 1 : ℝ) * t)| := by
          rw [abs_mul (a (k + 1)), abs_mul (b (k + 1))]
      _ ≤ |a (k + 1)| + |b (k + 1)| :=
          add_le_add
            (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
            (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
      _ ≤ 2 * r ^ (k + 1) * hHat 0 * (μ fullCircle).toReal +
          2 * r ^ (k + 1) * hHat 0 * (μ fullCircle).toReal := by
          simp only [a, b, abs_mul, abs_of_nonneg (by positivity : (0 : ℝ) ≤ 2 * r ^ (k + 1)),
            abs_of_pos (hHat_pos _)]
          have hnn0 : 0 ≤ 2 * r ^ (k + 1) * hHat 0 := mul_nonneg (by positivity) (hHat_pos 0).le
          refine add_le_add
            (mul_le_mul (mul_le_mul_of_nonneg_left (hHat_le_zero _) (by positivity))
              hc (abs_nonneg _) hnn0)
            (mul_le_mul (mul_le_mul_of_nonneg_left (hHat_le_zero _) (by positivity))
              hs (abs_nonneg _) hnn0)
      _ = 4 * hHat 0 * (μ fullCircle).toReal * (r * r ^ k) := by rw [pow_succ']; ring
  let Csum : ℝ := ∑' k : ℕ, 4 * hHat 0 * (μ fullCircle).toReal * (r * r ^ k)
  have hCsum_summable : Summable (fun k : ℕ => 4 * hHat 0 * (μ fullCircle).toReal * (r * r ^ k)) :=
    ((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left _
  have hVN_tendsto : ∀ t, Tendsto (fun N => VN N t) atTop (𝓝 (Vr μ r t)) := by
    intro t
    have hsum : Summable (fun k : ℕ =>
        a (k + 1) * Real.cos ((k + 1 : ℝ) * t) + b (k + 1) * Real.sin ((k + 1 : ℝ) * t)) :=
      Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun k => hterm_bd k t) hCsum_summable)
    have hVr_eq : Vr μ r t = a0 + ∑' k : ℕ,
        (a (k + 1) * Real.cos ((k + 1 : ℝ) * t) + b (k + 1) * Real.sin ((k + 1 : ℝ) * t)) := by
      unfold Vr; simp only [a0, a, b, ← tsum_mul_left]
      congr 1; refine tsum_congr fun k => by ring
    rw [hVr_eq]
    exact tendsto_const_nhds.add hsum.hasSum.tendsto_sum_nat
  have hVN_sq_tendsto : Tendsto (fun N => ∫ t in fullCircle, VN N t ^ 2) atTop
      (𝓝 (∫ t in fullCircle, Vr μ r t ^ 2)) := by
    have := isFiniteMeasure_volume_fullCircle
    refine tendsto_integral_of_dominated_convergence (fun _ => (|a0| + Csum) ^ 2)
      (fun N => ((continuous_const.add (continuous_finsetSum _ fun k _ =>
        by fun_prop)).pow 2).aestronglyMeasurable)
      (integrable_const _) (fun N => ae_of_all _ fun t => ?_)
      (ae_of_all _ fun t => (hVN_tendsto t).pow 2)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hbd : |VN N t| ≤ |a0| + Csum := by
      calc |VN N t|
          ≤ |a0| + ‖∑ k ∈ Finset.range N,
              (a (k + 1) * Real.cos ((k + 1 : ℝ) * t) +
               b (k + 1) * Real.sin ((k + 1 : ℝ) * t))‖ := by
            simpa [VN, Real.norm_eq_abs] using norm_add_le a0 _
        _ ≤ |a0| + ∑ k ∈ Finset.range N, 4 * hHat 0 * (μ fullCircle).toReal * (r * r ^ k) := by
            gcongr
            exact le_trans (norm_sum_le _ _) (Finset.sum_le_sum fun k _ => hterm_bd k t)
        _ ≤ |a0| + Csum := by
            gcongr
            exact hCsum_summable.sum_le_tsum (Finset.range N)
              (fun k _ => mul_nonneg (mul_nonneg (mul_nonneg (by norm_num) (hHat_pos 0).le)
                ENNReal.toReal_nonneg) (by positivity))
    rw [← sq_abs (VN N t)]
    exact pow_le_pow_left₀ (abs_nonneg _) hbd 2
  have hVN_eq : ∀ N, ∫ t in fullCircle, VN N t ^ 2 =
      2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0 +
        ∑ k ∈ Finset.range N,
          4 * Real.pi * r ^ (2 * (k + 1)) * hHat (k + 1) ^ 2 * muModeSq μ (k + 1) := by
    intro N
    rw [integral_trigPoly_sq N a0 a b]
    have h0 : 2 * Real.pi * a0 ^ 2 = 2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0 := by
      simp only [a0, muModeSq_zero]; ring
    rw [h0, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    simp only [a, b, muModeSq]
    rw [show 2 * (k + 1) = (k + 1) + (k + 1) by ring, pow_add]; ring
  have hsum_rhs : Summable (fun k : ℕ =>
      4 * Real.pi * r ^ (2 * (k + 1)) * hHat (k + 1) ^ 2 * muModeSq μ (k + 1)) := by
    refine Summable.of_nonneg_of_le (fun _ => mul_nonneg (by positivity) (muModeSq_nonneg μ _))
      (fun k => ?_)
      (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left
        (4 * Real.pi * hHat 0 ^ 2 * (2 * (μ fullCircle).toReal ^ 2)))
    have hr2 : r ^ (2 * (k + 1)) ≤ r * r ^ k := by
      rw [show 2 * (k + 1) = (k + 1) + (k + 1) by ring, pow_add]
      have hle : r ^ (k + 1) ≤ 1 := pow_le_one₀ hr0 hr1.le
      rw [← pow_succ']
      nlinarith [pow_nonneg hr0 (k + 1)]
    have hh2 : hHat (k + 1) ^ 2 ≤ hHat 0 ^ 2 :=
      pow_le_pow_left₀ (hHat_pos _).le (hHat_le_zero _) 2
    have h1 : 4 * Real.pi * r ^ (2 * (k + 1)) * hHat (k + 1) ^ 2 ≤
        4 * Real.pi * (r * r ^ k) * hHat 0 ^ 2 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hr2 (by positivity)) hh2
        (sq_nonneg _) (by positivity)
    calc 4 * Real.pi * r ^ (2 * (k + 1)) * hHat (k + 1) ^ 2 * muModeSq μ (k + 1)
        ≤ 4 * Real.pi * (r * r ^ k) * hHat 0 ^ 2 * (2 * (μ fullCircle).toReal ^ 2) :=
          mul_le_mul h1 (muModeSq_le μ (k + 1)) (muModeSq_nonneg μ _) (by positivity)
      _ = 4 * Real.pi * hHat 0 ^ 2 * (2 * (μ fullCircle).toReal ^ 2) * (r * r ^ k) := by ring
  have hVN_tendsto2 : Tendsto (fun N => ∫ t in fullCircle, VN N t ^ 2) atTop
      (𝓝 (2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0 +
        ∑' k : ℕ, 4 * Real.pi * r ^ (2 * (k + 1)) * hHat (k + 1) ^ 2 * muModeSq μ (k + 1))) := by
    simp_rw [hVN_eq]
    exact tendsto_const_nhds.add hsum_rhs.hasSum.tendsto_sum_nat
  exact tendsto_nhds_unique hVN_sq_tendsto hVN_tendsto2

/-- Elementary Jensen/Cauchy-Schwarz inequality in `ℝ≥0∞` for a probability density. -/
private lemma sq_lintegral_mul_le_lintegral_mul_sq {p f : ℝ → ℝ≥0∞}
    (hp_meas : Measurable p) (hf_meas : Measurable f)
    (hp_one : ∫⁻ u in fullCircle, p u = 1) :
    (∫⁻ u in fullCircle, p u * f u) ^ 2 ≤ ∫⁻ u in fullCircle, p u * f u ^ 2 := by
  by_cases htop : ∫⁻ u in fullCircle, p u * f u ^ 2 = ⊤
  · rw [htop]; exact le_top
  have h2cx : ∀ c x : ℝ≥0∞, 2 * c * x ≤ c ^ 2 + x ^ 2 := by
    intro c x
    by_cases hc : c = ⊤
    · subst hc; simp
    by_cases hx : x = ⊤
    · subst hx; simp
    lift c to NNReal using hc
    lift x to NNReal using hx
    norm_cast
    rw [← NNReal.coe_le_coe]
    push_cast
    nlinarith [sq_nonneg ((c : ℝ) - (x : ℝ))]
  have hc_lt_top : ∫⁻ u in fullCircle, p u * f u < ⊤ := by
    have h1 : ∀ u, p u * f u ≤ p u * 1 + p u * f u ^ 2 := by
      intro u
      rw [← mul_add]
      gcongr
      have h2 := h2cx 1 (f u)
      simp only [mul_one, one_pow] at h2
      have hle : f u ≤ 2 * f u := by rw [two_mul]; exact le_self_add
      exact le_trans hle h2
    calc ∫⁻ u in fullCircle, p u * f u
        ≤ ∫⁻ u in fullCircle, (p u * 1 + p u * f u ^ 2) := lintegral_mono h1
      _ = (∫⁻ u in fullCircle, p u) + (∫⁻ u in fullCircle, p u * f u ^ 2) := by
          simp_rw [mul_one]
          exact lintegral_add_left hp_meas _
      _ = 1 + ∫⁻ u in fullCircle, p u * f u ^ 2 := by rw [hp_one]
      _ < ⊤ := ENNReal.add_lt_top.mpr ⟨ENNReal.one_lt_top, Ne.lt_top htop⟩
  set c := ∫⁻ u in fullCircle, p u * f u
  have hstep : 2 * c ^ 2 ≤ c ^ 2 + ∫⁻ u in fullCircle, p u * f u ^ 2 := by
    calc 2 * c ^ 2 = (2 * c) * ∫⁻ u in fullCircle, p u * f u := by rw [sq, mul_assoc]
      _ = ∫⁻ u in fullCircle, (2 * c) * (p u * f u) :=
          (lintegral_const_mul (2 * c) (hp_meas.mul hf_meas)).symm
      _ = ∫⁻ u in fullCircle, p u * (2 * c * f u) := by
          refine lintegral_congr fun u => by ring
      _ ≤ ∫⁻ u in fullCircle, p u * (c ^ 2 + f u ^ 2) :=
          lintegral_mono fun u => by gcongr; exact h2cx c (f u)
      _ = (∫⁻ u in fullCircle, p u * c ^ 2) + (∫⁻ u in fullCircle, p u * f u ^ 2) := by
          simp_rw [mul_add]
          exact lintegral_add_left (hp_meas.mul measurable_const) _
      _ = c ^ 2 + ∫⁻ u in fullCircle, p u * f u ^ 2 := by
          rw [lintegral_mul_const _ hp_meas, hp_one, one_mul]
  have hc2_ne_top : c ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hc_lt_top.ne
  rw [two_mul] at hstep
  exact (ENNReal.add_le_add_iff_left hc2_ne_top).mp hstep

private lemma sq_liminf_le_liminf_sq (f : ℕ → ℝ≥0∞) :
    (liminf f atTop) ^ 2 ≤ liminf (fun n => f n ^ 2) atTop := by
  by_cases h0 : liminf f atTop = 0
  · rw [h0]; simp
  refine le_of_forall_lt fun b hb => ?_
  -- Find a < liminf f with b < a ^ 2
  have ha_ex : ∃ a : ℝ≥0∞, a < liminf f atTop ∧ b < a ^ 2 := by
    by_cases htop : liminf f atTop = ⊤
    · refine ⟨ENNReal.ofReal (Real.sqrt b.toReal + 1), ?_, ?_⟩
      · rw [htop]; exact ENNReal.ofReal_lt_top
      · have hb_ne : b ≠ ⊤ := ne_top_of_lt hb
        have hb_eq : b = ENNReal.ofReal b.toReal := (ENNReal.ofReal_toReal hb_ne).symm
        conv_lhs => rw [hb_eq]
        rw [← ENNReal.ofReal_pow (by positivity)]
        refine ENNReal.ofReal_lt_ofReal_iff (by positivity) |>.mpr ?_
        have hsq : Real.sqrt b.toReal ^ 2 = b.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
        nlinarith [Real.sqrt_nonneg b.toReal]
    · have hb_ne : b ≠ ⊤ := ne_top_of_lt hb
      set L := (liminf f atTop).toReal
      have hL_pos : 0 < L := ENNReal.toReal_pos h0 htop
      have hLt : ENNReal.ofReal L = liminf f atTop := ENNReal.ofReal_toReal htop
      have hb_lt_L2 : b.toReal < L ^ 2 := by
        rw [← hLt, ← ENNReal.ofReal_pow hL_pos.le, ← ENNReal.ofReal_toReal hb_ne] at hb
        exact (ENNReal.ofReal_lt_ofReal_iff (by positivity)).mp hb
      set aR := (Real.sqrt b.toReal + L) / 2
      have hsb_lt : Real.sqrt b.toReal < L := by
        calc Real.sqrt b.toReal < Real.sqrt (L ^ 2) :=
          Real.sqrt_lt_sqrt ENNReal.toReal_nonneg hb_lt_L2
          _ = L := Real.sqrt_sq hL_pos.le
      refine ⟨ENNReal.ofReal aR, ?_, ?_⟩
      · rw [← hLt]
        exact (ENNReal.ofReal_lt_ofReal_iff hL_pos).mpr (by simp only [aR]; linarith)
      · rw [← ENNReal.ofReal_toReal hb_ne, ← ENNReal.ofReal_pow (by simp only [aR]; positivity)]
        refine (ENNReal.ofReal_lt_ofReal_iff (by simp only [aR]; positivity)).mpr ?_
        have hsq : Real.sqrt b.toReal ^ 2 = b.toReal := Real.sq_sqrt ENNReal.toReal_nonneg
        have hgt : Real.sqrt b.toReal < aR := by simp only [aR]; linarith
        nlinarith [Real.sqrt_nonneg b.toReal]
  rcases ha_ex with ⟨a, ha_lt, hb_lt⟩
  have hev : ∀ᶠ n in atTop, a ≤ f n := Eventually.mono (eventually_lt_of_lt_liminf ha_lt)
    fun n h => h.le
  have hev2 : ∀ᶠ n in atTop, a ^ 2 ≤ f n ^ 2 := hev.mono fun n hn => pow_le_pow_left' hn 2
  exact lt_of_lt_of_le hb_lt (le_liminf_of_le (by isBoundedDefault) hev2)

private lemma energy2Per_eq_fourier (μ : Measure ℝ) [IsFiniteMeasure μ] :
    energy2Per μ =
      ENNReal.ofReal (2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0) +
        ∑' k : ℕ, ENNReal.ofReal (4 * Real.pi * hHat (k + 1) ^ 2 * muModeSq μ (k + 1)) := by
  let W : ℝ → ℝ≥0∞ := fun u => ∫⁻ s in fullCircle, rieszPerKernel s u ∂μ
  have hW_meas : Measurable W := measurable_rieszPerKernel.lintegral_prod_left'
  have hVr_sq_lint : ∀ {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1),
      ∫⁻ t in fullCircle, (ENNReal.ofReal (Vr μ r t)) ^ 2 =
        ENNReal.ofReal (2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0) +
          ∑' k : ℕ, ENNReal.ofReal (4 * Real.pi * r ^ (2 * (k + 1)) *
            hHat (k + 1) ^ 2 * muModeSq μ (k + 1)) := by
    intro r hr0 hr1
    have hVr_nn : ∀ t, 0 ≤ Vr μ r t := Vr_nonneg μ hr0 hr1
    have hVr_cont : Continuous (Vr μ r) := by
      refine continuous_const.add (continuous_const.mul ?_)
      refine continuous_tsum (fun k => continuous_const.mul ((continuous_const.mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))
        (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left
          (2 * hHat 0 * (μ fullCircle).toReal)) (fun k t => ?_)
      have hmc : |muCos μ (k + 1)| ≤ (μ fullCircle).toReal := abs_muCos_le μ (k + 1)
      have hms : |muSin μ (k + 1)| ≤ (μ fullCircle).toReal := abs_muSin_le μ (k + 1)
      rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (pow_nonneg hr0 _), abs_of_pos (hHat_pos _), pow_succ']
      have hsum_le : ‖muCos μ (k + 1) * Real.cos ((k + 1 : ℝ) * t) +
          muSin μ (k + 1) * Real.sin ((k + 1 : ℝ) * t)‖ ≤ 2 * (μ fullCircle).toReal := by
        rw [Real.norm_eq_abs]
        calc |muCos μ (k + 1) * Real.cos ((k + 1 : ℝ) * t) +
              muSin μ (k + 1) * Real.sin ((k + 1 : ℝ) * t)|
            ≤ |muCos μ (k + 1) * Real.cos ((k + 1 : ℝ) * t)| +
              |muSin μ (k + 1) * Real.sin ((k + 1 : ℝ) * t)| := abs_add_le _ _
          _ = |muCos μ (k + 1)| * |Real.cos ((k + 1 : ℝ) * t)| +
              |muSin μ (k + 1)| * |Real.sin ((k + 1 : ℝ) * t)| := by rw [abs_mul, abs_mul]
          _ ≤ |muCos μ (k + 1)| + |muSin μ (k + 1)| :=
              add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
                (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
          _ ≤ 2 * (μ fullCircle).toReal := by linarith
      calc r * r ^ k * hHat (k + 1) *
            ‖muCos μ (k + 1) * Real.cos ((k + 1 : ℝ) * t) +
             muSin μ (k + 1) * Real.sin ((k + 1 : ℝ) * t)‖
          ≤ r * r ^ k * hHat 0 * (2 * (μ fullCircle).toReal) :=
            mul_le_mul (mul_le_mul_of_nonneg_left (hHat_le_zero _) (by positivity))
              hsum_le (norm_nonneg _) (mul_nonneg (by positivity) (hHat_pos 0).le)
        _ = 2 * hHat 0 * (μ fullCircle).toReal * (r * r ^ k) := by ring
    have hpow_eq : (fun t => (ENNReal.ofReal (Vr μ r t)) ^ 2) =
        fun t => ENNReal.ofReal (Vr μ r t ^ 2) :=
      funext fun t => (ENNReal.ofReal_pow (hVr_nn t) 2).symm
    have hVr2_int : IntegrableOn (fun t => Vr μ r t ^ 2) fullCircle volume :=
      (hVr_cont.pow 2).continuousOn.integrableOn_compact isCompact_fullCircle
    rw [hpow_eq, ← ofReal_integral_eq_lintegral_ofReal hVr2_int
      (ae_of_all _ fun _ => sq_nonneg _), integral_Vr_sq μ hr0 hr1]
    have hterm_nn : ∀ k : ℕ, 0 ≤ 4 * Real.pi * r ^ (2 * (k + 1)) *
        hHat (k + 1) ^ 2 * muModeSq μ (k + 1) :=
      fun k => mul_nonneg (by positivity) (muModeSq_nonneg μ _)
    have hsum_rhs : Summable (fun k : ℕ =>
        4 * Real.pi * r ^ (2 * (k + 1)) * hHat (k + 1) ^ 2 * muModeSq μ (k + 1)) := by
      refine Summable.of_nonneg_of_le hterm_nn (fun k => ?_)
        (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left
          (4 * Real.pi * hHat 0 ^ 2 * (2 * (μ fullCircle).toReal ^ 2)))
      have hr2 : r ^ (2 * (k + 1)) ≤ r * r ^ k := by
        rw [show 2 * (k + 1) = (k + 1) + (k + 1) by ring, pow_add, ← pow_succ']
        nlinarith [pow_le_one₀ hr0 hr1.le (n := k + 1), pow_nonneg hr0 (k + 1)]
      have hh2 : hHat (k + 1) ^ 2 ≤ hHat 0 ^ 2 :=
        pow_le_pow_left₀ (hHat_pos _).le (hHat_le_zero _) 2
      calc 4 * Real.pi * r ^ (2 * (k + 1)) * hHat (k + 1) ^ 2 * muModeSq μ (k + 1)
          ≤ 4 * Real.pi * (r * r ^ k) * hHat 0 ^ 2 * (2 * (μ fullCircle).toReal ^ 2) :=
            mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hr2 (by positivity)) hh2
              (sq_nonneg _) (by positivity)) (muModeSq_le μ (k + 1)) (muModeSq_nonneg μ _)
              (by positivity)
        _ = 4 * Real.pi * hHat 0 ^ 2 * (2 * (μ fullCircle).toReal ^ 2) * (r * r ^ k) := by ring
    rw [ENNReal.ofReal_add (mul_nonneg (by positivity) (muModeSq_nonneg μ 0))
      (tsum_nonneg hterm_nn), ENNReal.ofReal_tsum_of_nonneg hterm_nn hsum_rhs]
  apply le_antisymm
  · -- Fatou direction: energy2Per μ ≤ RHS
    have hpt_W : ∀ t, W t ≤ liminf (fun n => ENNReal.ofReal (Vr μ (rSeq n) t)) atTop := by
      intro t
      calc W t = ∫⁻ s in fullCircle, rieszPerKernel s t ∂μ := rfl
        _ ≤ ∫⁻ s in fullCircle,
              liminf (fun n => ∫⁻ u in fullCircle,
                ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) *
                  rieszPerKernel s u) atTop ∂μ :=
            lintegral_mono fun s => poissonK_rieszPer_liminf s t
        _ ≤ liminf (fun n => ∫⁻ s in fullCircle, (∫⁻ u in fullCircle,
              ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) *
                rieszPerKernel s u) ∂μ) atTop := by
            refine lintegral_liminf_le (μ := μ.restrict fullCircle) (u := atTop)
              (f := fun n s => ∫⁻ u in fullCircle,
                ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) *
                  rieszPerKernel s u) fun n => ?_
            have hmeas_p : Measurable (fun p : ℝ × ℝ =>
                ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - p.2)) *
                  rieszPerKernel p.1 p.2) :=
              (ENNReal.measurable_ofReal.comp
                (continuous_const.mul ((continuous_poissonK_sub (rSeq_nonneg n)
                  (rSeq_lt_one n) t).comp
                  continuous_snd)).measurable).mul measurable_rieszPerKernel
            exact hmeas_p.lintegral_prod_right'
        _ = liminf (fun n => ENNReal.ofReal (Vr μ (rSeq n) t)) atTop := by
            congr 1; funext n
            rw [Vr_eq_lintegral μ (rSeq_nonneg n) (rSeq_lt_one n) t]
            have hmul : ∀ u, ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) *
                  (∫⁻ s in fullCircle, rieszPerKernel s u ∂μ) =
                ∫⁻ s in fullCircle,
                  ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) *
                    rieszPerKernel s u ∂μ := fun u =>
              (lintegral_const_mul _ (measurable_rieszPerKernel.comp
                (measurable_id.prodMk (measurable_const (a := u))))).symm
            simp_rw [hmul]
            have hmeas_prod : Measurable (Function.uncurry fun s u : ℝ =>
                ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) *
                  rieszPerKernel s u) :=
              (ENNReal.measurable_ofReal.comp
                (continuous_const.mul ((continuous_poissonK_sub (rSeq_nonneg n)
                  (rSeq_lt_one n) t).comp
                  continuous_snd)).measurable).mul measurable_rieszPerKernel
            exact lintegral_lintegral_swap hmeas_prod.aemeasurable
    calc energy2Per μ = ∫⁻ t in fullCircle, W t ^ 2 := rfl
      _ ≤ ∫⁻ t in fullCircle, liminf (fun n => (ENNReal.ofReal (Vr μ (rSeq n) t)) ^ 2) atTop :=
          lintegral_mono fun t => le_trans (pow_le_pow_left' (hpt_W t) 2) (sq_liminf_le_liminf_sq _)
      _ ≤ liminf (fun n => ∫⁻ t in fullCircle, (ENNReal.ofReal (Vr μ (rSeq n) t)) ^ 2) atTop := by
          refine lintegral_liminf_le (μ := volume.restrict fullCircle) (u := atTop)
            (f := fun n t => (ENNReal.ofReal (Vr μ (rSeq n) t)) ^ 2) fun n => ?_
          refine Measurable.pow_const ?_ 2
          have hVr_eq : (fun t => ENNReal.ofReal (Vr μ (rSeq n) t)) =
              fun t => ∫⁻ u in fullCircle,
                ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) * W u :=
            funext fun t => Vr_eq_lintegral μ (rSeq_nonneg n) (rSeq_lt_one n) t
          rw [hVr_eq]
          have hmeas : Measurable (fun p : ℝ × ℝ =>
              ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (p.1 - p.2)) * W p.2) :=
            (ENNReal.measurable_ofReal.comp
              (continuous_const.mul
                (continuous_poissonK_prod (rSeq_nonneg n) (rSeq_lt_one n))).measurable).mul
              (hW_meas.comp measurable_snd)
          exact hmeas.lintegral_prod_right'
      _ ≤ ENNReal.ofReal (2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0) +
            ∑' k : ℕ, ENNReal.ofReal (4 * Real.pi * hHat (k + 1) ^ 2 * muModeSq μ (k + 1)) := by
          refine liminf_le_of_frequently_le' (Eventually.frequently (Eventually.of_forall
            fun n => ?_))
          rw [hVr_sq_lint (rSeq_nonneg n) (rSeq_lt_one n)]
          refine add_le_add_right (ENNReal.tsum_le_tsum fun k => ENNReal.ofReal_le_ofReal ?_) _
          have hr_pow : rSeq n ^ (2 * (k + 1)) ≤ 1 :=
            pow_le_one₀ (rSeq_nonneg n) (rSeq_lt_one n).le
          have h1 : 4 * Real.pi * rSeq n ^ (2 * (k + 1)) ≤ 4 * Real.pi := by
            nlinarith [Real.pi_pos]
          exact mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h1 (sq_nonneg _)) (muModeSq_nonneg μ _)
  · -- Jensen + Tonelli direction: RHS ≤ energy2Per μ
    have hle_r : ∀ n : ℕ,
        ∫⁻ t in fullCircle, (ENNReal.ofReal (Vr μ (rSeq n) t)) ^ 2 ≤ energy2Per μ := by
      intro n
      have hmeas_p : Measurable (fun p : ℝ × ℝ =>
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (p.1 - p.2))) :=
        ENNReal.measurable_ofReal.comp
          (continuous_const.mul
            (continuous_poissonK_prod (rSeq_nonneg n) (rSeq_lt_one n))).measurable
      have hmeas_pt : ∀ t : ℝ, Measurable (fun u : ℝ =>
          ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u))) := fun t =>
        ENNReal.measurable_ofReal.comp
          (continuous_const.mul
            (continuous_poissonK_sub (rSeq_nonneg n) (rSeq_lt_one n) t)).measurable
      have hswap2 : ∫⁻ t in fullCircle, ∫⁻ u in fullCircle,
            ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) * W u ^ 2 =
          ∫⁻ u in fullCircle, ∫⁻ t in fullCircle,
            ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) * W u ^ 2 := by
        have hm : Measurable (Function.uncurry fun t u : ℝ =>
            ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) * W u ^ 2) :=
          hmeas_p.mul ((hW_meas.pow_const 2).comp measurable_snd)
        exact lintegral_lintegral_swap hm.aemeasurable
      calc ∫⁻ t in fullCircle, (ENNReal.ofReal (Vr μ (rSeq n) t)) ^ 2
          = ∫⁻ t in fullCircle, (∫⁻ u in fullCircle,
              ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) * W u) ^ 2 := by
            refine lintegral_congr fun t => ?_
            rw [Vr_eq_lintegral μ (rSeq_nonneg n) (rSeq_lt_one n) t]
        _ ≤ ∫⁻ t in fullCircle, ∫⁻ u in fullCircle,
              ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) * W u ^ 2 :=
            lintegral_mono fun t => sq_lintegral_mul_le_lintegral_mul_sq
              (hmeas_pt t) hW_meas
              (lintegral_poissonK_fullCircle (rSeq_nonneg n) (rSeq_lt_one n) t)
        _ = ∫⁻ u in fullCircle, ∫⁻ t in fullCircle,
              ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (t - u)) * W u ^ 2 := hswap2
        _ = ∫⁻ u in fullCircle, (∫⁻ t in fullCircle,
              ENNReal.ofReal ((2 * Real.pi)⁻¹ * poissonK (rSeq n) (u - t))) * W u ^ 2 := by
            refine lintegral_congr fun u => ?_
            have hsym : ∀ t, poissonK (rSeq n) (t - u) = poissonK (rSeq n) (u - t) := by
              intro t; unfold poissonK; rw [← Real.cos_neg]; congr 4; ring
            simp_rw [hsym]
            exact lintegral_mul_const (W u ^ 2) (hmeas_pt u)
        _ = energy2Per μ := by
            simp_rw [lintegral_poissonK_fullCircle (rSeq_nonneg n) (rSeq_lt_one n), one_mul]
            rfl
    have hfinite : ∀ N : ℕ,
        ENNReal.ofReal (2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0) +
          ∑ k ∈ Finset.range N,
            ENNReal.ofReal (4 * Real.pi * hHat (k + 1) ^ 2 * muModeSq μ (k + 1)) ≤
        energy2Per μ := by
      intro N
      have hlhs : Tendsto (fun n =>
          ENNReal.ofReal (2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0) +
            ∑ k ∈ Finset.range N,
              ENNReal.ofReal (4 * Real.pi * rSeq n ^ (2 * (k + 1)) *
                hHat (k + 1) ^ 2 * muModeSq μ (k + 1))) atTop
          (𝓝 (ENNReal.ofReal (2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0) +
            ∑ k ∈ Finset.range N,
              ENNReal.ofReal (4 * Real.pi * hHat (k + 1) ^ 2 * muModeSq μ (k + 1)))) := by
        refine Tendsto.add tendsto_const_nhds (tendsto_finsetSum _ fun k _ => ?_)
        have h1 : Tendsto (fun n => 4 * Real.pi * rSeq n ^ (2 * (k + 1)) *
            hHat (k + 1) ^ 2 * muModeSq μ (k + 1)) atTop
            (𝓝 (4 * Real.pi * hHat (k + 1) ^ 2 * muModeSq μ (k + 1))) := by
          have h := (((tendsto_rSeq.pow (2 * (k + 1))).const_mul (4 * Real.pi)).mul_const
            (hHat (k + 1) ^ 2)).mul_const (muModeSq μ (k + 1))
          simpa using h
        exact (ENNReal.continuous_ofReal.tendsto _).comp h1
      refine le_of_tendsto hlhs (Eventually.of_forall fun n => ?_)
      calc ENNReal.ofReal (2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0) +
            ∑ k ∈ Finset.range N,
              ENNReal.ofReal (4 * Real.pi * rSeq n ^ (2 * (k + 1)) *
                hHat (k + 1) ^ 2 * muModeSq μ (k + 1))
          ≤ ENNReal.ofReal (2 * Real.pi * hHat 0 ^ 2 * muModeSq μ 0) +
            ∑' k : ℕ, ENNReal.ofReal (4 * Real.pi * rSeq n ^ (2 * (k + 1)) *
              hHat (k + 1) ^ 2 * muModeSq μ (k + 1)) :=
            add_le_add_right (ENNReal.sum_le_tsum _) _
        _ = ∫⁻ t in fullCircle, (ENNReal.ofReal (Vr μ (rSeq n) t)) ^ 2 :=
            (hVr_sq_lint (rSeq_nonneg n) (rSeq_lt_one n)).symm
        _ ≤ energy2Per μ := hle_r n
    rw [ENNReal.tsum_eq_iSup_nat, ENNReal.add_iSup]
    exact iSup_le hfinite

/-! ## Section 5: Universal capacity and capacity-deficit equivalence -/

private lemma muCos_volume_fullCircle (k : ℕ) (hk : 1 ≤ k) :
    muCos (volume.restrict fullCircle) k = 0 := by
  unfold muCos
  rw [Measure.restrict_restrict measurableSet_fullCircle, Set.inter_self]
  exact integral_cos_nat_mul_fullCircle k (by omega)

private lemma muSin_volume_fullCircle (k : ℕ) (hk : 1 ≤ k) :
    muSin (volume.restrict fullCircle) k = 0 := by
  unfold muSin
  rw [Measure.restrict_restrict measurableSet_fullCircle, Set.inter_self]
  exact integral_sin_nat_mul_fullCircle k (by omega)

private lemma muModeSq_volume_fullCircle (k : ℕ) (hk : 1 ≤ k) :
    muModeSq (volume.restrict fullCircle) k = 0 := by
  unfold muModeSq
  rw [muCos_volume_fullCircle k hk, muSin_volume_fullCircle k hk]
  ring

/-- Universal capacity evaluation on `fullCircle` for a decomposed quadratic energy
`E(μ) = a₀ (μ fullCircle)² + R(μ)` with `R(volume|_{fullCircle}) = 0`. -/
private lemma capFromEnergy_fullCircle_eq {energy R : Measure ℝ → ℝ≥0∞} {a0 : ℝ}
    (ha0 : 0 < a0)
    (hdecomp : ∀ (μ : Measure ℝ), IsFiniteMeasure μ →
      energy μ = ENNReal.ofReal (a0 * (μ fullCircle).toReal ^ 2) + R μ)
    (hR0 : R (volume.restrict fullCircle) = 0) :
    capFromEnergy energy fullCircle = a0⁻¹ := by
  unfold capFromEnergy
  have hle : sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ fullCircleᶜ = 0 ∧
      0 < μ fullCircle ∧ v = (μ fullCircle) ^ 2 / energy μ} ≤ ENNReal.ofReal a0⁻¹ := by
    refine sSup_le ?_
    rintro v ⟨μ, hfin, _, hpos, rfl⟩
    rw [hdecomp μ hfin]
    have hfin_m : μ fullCircle ≠ ⊤ := measure_ne_top μ fullCircle
    have hm_pos : 0 < (μ fullCircle).toReal := ENNReal.toReal_pos hpos.ne' hfin_m
    have hsq_eq : (μ fullCircle) ^ 2 = ENNReal.ofReal ((μ fullCircle).toReal ^ 2) := by
      rw [ENNReal.ofReal_pow hm_pos.le, ENNReal.ofReal_toReal hfin_m]
    have hge : ENNReal.ofReal (a0 * (μ fullCircle).toReal ^ 2) ≤
        ENNReal.ofReal (a0 * (μ fullCircle).toReal ^ 2) + R μ := le_self_add
    calc (μ fullCircle) ^ 2 / (ENNReal.ofReal (a0 * (μ fullCircle).toReal ^ 2) + R μ)
        ≤ (μ fullCircle) ^ 2 / ENNReal.ofReal (a0 * (μ fullCircle).toReal ^ 2) :=
          ENNReal.div_le_div_left hge _
      _ = ENNReal.ofReal ((μ fullCircle).toReal ^ 2) /
          ENNReal.ofReal (a0 * (μ fullCircle).toReal ^ 2) := by rw [hsq_eq]
      _ = ENNReal.ofReal (((μ fullCircle).toReal ^ 2) / (a0 * (μ fullCircle).toReal ^ 2)) := by
          rw [ENNReal.ofReal_div_of_pos (mul_pos ha0 (sq_pos_of_pos hm_pos))]
      _ = ENNReal.ofReal a0⁻¹ := by
          congr 1
          have hne : (μ fullCircle).toReal ^ 2 ≠ 0 := (sq_pos_of_pos hm_pos).ne'
          field_simp
  have hge : ENNReal.ofReal a0⁻¹ ≤ sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧
      μ fullCircleᶜ = 0 ∧ 0 < μ fullCircle ∧ v = (μ fullCircle) ^ 2 / energy μ} := by
    refine le_sSup ?_
    let σ : Measure ℝ := volume.restrict fullCircle
    have hfin_σ : IsFiniteMeasure σ := isFiniteMeasure_volume_fullCircle
    have hσ_compl : σ fullCircleᶜ = 0 := by
      simp [σ, Measure.restrict_apply measurableSet_fullCircle.compl]
    have hσ_val : σ fullCircle = ENNReal.ofReal (2 * Real.pi) := by
      rw [Measure.restrict_apply measurableSet_fullCircle, Set.inter_self, volume_fullCircle]
    have hσ_pos : 0 < σ fullCircle := by
      rw [hσ_val]; exact ENNReal.ofReal_pos.mpr (by positivity)
    refine ⟨σ, hfin_σ, hσ_compl, hσ_pos, ?_⟩
    rw [hdecomp σ hfin_σ, hR0, add_zero, hσ_val,
      ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← ENNReal.ofReal_pow (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
      ← ENNReal.ofReal_div_of_pos (by positivity)]
    congr 1
    have hpi : (2 * Real.pi) ^ 2 ≠ 0 := by positivity
    field_simp
  rw [le_antisymm hle hge, ENNReal.toReal_ofReal (inv_nonneg.mpr ha0.le)]

/-- Key real/ENNReal algebraic inequality for universal capacity-deficit equivalence. -/
private lemma deficit_pointwise_le {a0 b0 β : ℝ} (ha0 : 0 < a0) (hb0 : 0 < b0) (hβ : 0 < β)
    {x y : ℝ≥0∞} (hxy : x ≤ ENNReal.ofReal β * y) :
    a0⁻¹ - ((ENNReal.ofReal a0 + x)⁻¹).toReal ≤
      max (β * b0 ^ 2 / a0 ^ 2) (b0 / a0) * (b0⁻¹ - ((ENNReal.ofReal b0 + y)⁻¹).toReal) := by
  set K : ℝ := max (β * b0 ^ 2 / a0 ^ 2) (b0 / a0)
  have hK1 : β * b0 ^ 2 / a0 ^ 2 ≤ K := le_max_left _ _
  have hK2 : b0 / a0 ≤ K := le_max_right _ _
  by_cases hy : y = ⊤
  · subst hy
    simp only [add_top, ENNReal.inv_top, ENNReal.toReal_zero, sub_zero]
    have h1 : a0⁻¹ ≤ K * b0⁻¹ := by
      have := mul_le_mul_of_nonneg_right hK2 (inv_nonneg.mpr hb0.le)
      have hrw : b0 / a0 * b0⁻¹ = a0⁻¹ := by field_simp [ha0.ne', hb0.ne']
      linarith
    linarith [ENNReal.toReal_nonneg (a := (ENNReal.ofReal a0 + x)⁻¹)]
  · have hx_ne : x ≠ ⊤ := ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hy) hxy
    set yR : ℝ := y.toReal
    set xR : ℝ := x.toReal
    have hyR_nn : 0 ≤ yR := ENNReal.toReal_nonneg
    have hxR_nn : 0 ≤ xR := ENNReal.toReal_nonneg
    have hxyR : xR ≤ β * yR := by
      have h1 : ENNReal.ofReal xR ≤ ENNReal.ofReal (β * yR) := by
        rw [ENNReal.ofReal_toReal hx_ne, ENNReal.ofReal_mul hβ.le, ENNReal.ofReal_toReal hy]
        exact hxy
      exact (ENNReal.ofReal_le_ofReal_iff (mul_nonneg hβ.le hyR_nn)).mp h1
    have hAx : ((ENNReal.ofReal a0 + x)⁻¹).toReal = (a0 + xR)⁻¹ := by
      rw [← ENNReal.ofReal_toReal hx_ne, ← ENNReal.ofReal_add ha0.le hxR_nn,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
    have hBy : ((ENNReal.ofReal b0 + y)⁻¹).toReal = (b0 + yR)⁻¹ := by
      rw [← ENNReal.ofReal_toReal hy, ← ENNReal.ofReal_add hb0.le hyR_nn,
        ENNReal.toReal_inv, ENNReal.toReal_ofReal (by linarith)]
    rw [hAx, hBy]
    have hstep1 : a0⁻¹ - (a0 + xR)⁻¹ ≤ a0⁻¹ - (a0 + β * yR)⁻¹ := by
      have : (a0 + β * yR)⁻¹ ≤ (a0 + xR)⁻¹ :=
        inv_anti₀ (by linarith) (by linarith)
      linarith
    refine le_trans hstep1 ?_
    have hdenA : 0 < a0 * (a0 + β * yR) := by positivity
    have hdenB : 0 < b0 * (b0 + yR) := by positivity
    have hL : a0⁻¹ - (a0 + β * yR)⁻¹ = β * yR / (a0 * (a0 + β * yR)) := by
      field_simp [ha0.ne', (by linarith : a0 + β * yR ≠ 0)]; ring
    have hR : b0⁻¹ - (b0 + yR)⁻¹ = yR / (b0 * (b0 + yR)) := by
      field_simp [hb0.ne', (by linarith : b0 + yR ≠ 0)]; ring
    rw [hL, hR, mul_div_assoc', div_le_div_iff₀ hdenA hdenB]
    have h1 : β * b0 ^ 2 ≤ K * a0 ^ 2 := by
      have := (div_le_iff₀ (sq_pos_of_pos ha0)).mp hK1
      linarith
    have h2 : b0 ≤ K * a0 := by
      have := (div_le_iff₀ ha0).mp hK2
      linarith
    have hlin1 : β * b0 ^ 2 * yR ≤ K * a0 ^ 2 * yR :=
      mul_le_mul_of_nonneg_right h1 hyR_nn
    have hlin2 : β * b0 * yR ^ 2 ≤ K * a0 * β * yR ^ 2 := by
      have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h2 hβ.le) (sq_nonneg yR)
      linarith
    nlinarith

private lemma measure_eq_fullCircle_of_subset {μ : Measure ℝ} {E : Set ℝ}
    (hEsub : E ⊆ fullCircle) (hsupp : μ Eᶜ = 0) : μ E = μ fullCircle := by
  apply le_antisymm (measure_mono hEsub)
  have h1 : μ fullCircle ≤ μ E + μ (fullCircle \ E) := by
    calc μ fullCircle ≤ μ (E ∪ (fullCircle \ E)) :=
          measure_mono fun x hx => by
            by_cases hxE : x ∈ E
            · exact Or.inl hxE
            · exact Or.inr ⟨hx, hxE⟩
      _ ≤ μ E + μ (fullCircle \ E) := measure_union_le E (fullCircle \ E)
  rw [show μ (fullCircle \ E) = 0 from measure_mono_null (fun x hx => hx.2) hsupp, add_zero] at h1
  exact h1

/-- Universal capacity equivalence AND capacity-deficit equivalence for two Fourier energies. -/
private lemma universal_capacity_and_deficit_equiv
    {energyA energyB RA RB : Measure ℝ → ℝ≥0∞} {a0 b0 α β : ℝ}
    (ha0 : 0 < a0) (hb0 : 0 < b0) (hα : 0 < α) (hβ : 0 < β)
    (hA : ∀ (μ : Measure ℝ), IsFiniteMeasure μ →
      energyA μ = ENNReal.ofReal (a0 * (μ fullCircle).toReal ^ 2) + RA μ)
    (hB : ∀ (μ : Measure ℝ), IsFiniteMeasure μ →
      energyB μ = ENNReal.ofReal (b0 * (μ fullCircle).toReal ^ 2) + RB μ)
    (hRA0 : RA (volume.restrict fullCircle) = 0)
    (hRB0 : RB (volume.restrict fullCircle) = 0)
    (hlow : ∀ (μ : Measure ℝ), IsFiniteMeasure μ → ENNReal.ofReal α * RB μ ≤ RA μ)
    (hhigh : ∀ (μ : Measure ℝ), IsFiniteMeasure μ → RA μ ≤ ENNReal.ofReal β * RB μ) :
    (∀ E ⊆ fullCircle,
      (max (a0 / b0) β)⁻¹ * capFromEnergy energyB E ≤ capFromEnergy energyA E ∧
      capFromEnergy energyA E ≤ max (b0 / a0) α⁻¹ * capFromEnergy energyB E) ∧
    (∀ E ⊆ fullCircle,
      (max (α⁻¹ * a0 ^ 2 / b0 ^ 2) (a0 / b0))⁻¹ *
          (capFromEnergy energyB fullCircle - capFromEnergy energyB E) ≤
        capFromEnergy energyA fullCircle - capFromEnergy energyA E ∧
      capFromEnergy energyA fullCircle - capFromEnergy energyA E ≤
        max (β * b0 ^ 2 / a0 ^ 2) (b0 / a0) *
          (capFromEnergy energyB fullCircle - capFromEnergy energyB E)) := by
  -- Helper for one-sided capacity & deficit inequalities:
  have hone : ∀ {e1 e2 R1 R2 : Measure ℝ → ℝ≥0∞} {c1 c2 γ : ℝ},
      0 < c1 → 0 < c2 → 0 < γ →
      (∀ μ, IsFiniteMeasure μ → e1 μ = ENNReal.ofReal (c1 * (μ fullCircle).toReal ^ 2) + R1 μ) →
      (∀ μ, IsFiniteMeasure μ → e2 μ = ENNReal.ofReal (c2 * (μ fullCircle).toReal ^ 2) + R2 μ) →
      R1 (volume.restrict fullCircle) = 0 → R2 (volume.restrict fullCircle) = 0 →
      (∀ μ, IsFiniteMeasure μ → R1 μ ≤ ENNReal.ofReal γ * R2 μ) →
      ∀ E ⊆ fullCircle,
        capFromEnergy e2 E ≤ max (c1 / c2) γ * capFromEnergy e1 E ∧
        capFromEnergy e1 fullCircle - capFromEnergy e1 E ≤
          max (γ * c2 ^ 2 / c1 ^ 2) (c2 / c1) *
            (capFromEnergy e2 fullCircle - capFromEnergy e2 E) := by
    intro e1 e2 R1 R2 c1 c2 γ hc1 hc2 hγ he1 he2 hR10 hR20 hRle E hEsub
    have hfull1 := capFromEnergy_fullCircle_eq hc1 he1 hR10
    have hfull2 := capFromEnergy_fullCircle_eq hc2 he2 hR20
    set M : ℝ := max (c1 / c2) γ
    have hM_pos : 0 < M := lt_of_lt_of_le hγ (le_max_right _ _)
    set S1 : Set ℝ≥0∞ := {v | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
      v = (μ E) ^ 2 / e1 μ}
    set S2 : Set ℝ≥0∞ := {v | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
      v = (μ E) ^ 2 / e2 μ}
    have hfin1 : sSup S1 ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal c1⁻¹) ENNReal.ofReal_ne_top (sSup_le ?_)
      rintro v ⟨μ, hfin, hsupp, hpos, rfl⟩
      have hE_eq : μ E = μ fullCircle := measure_eq_fullCircle_of_subset hEsub hsupp
      rw [hE_eq, he1 μ hfin]
      have hfin_m : μ fullCircle ≠ ⊤ := measure_ne_top μ fullCircle
      have hm_pos : 0 < (μ fullCircle).toReal :=
        ENNReal.toReal_pos (hE_eq ▸ hpos).ne' hfin_m
      have hsq_eq : (μ fullCircle) ^ 2 = ENNReal.ofReal ((μ fullCircle).toReal ^ 2) := by
        rw [ENNReal.ofReal_pow hm_pos.le, ENNReal.ofReal_toReal hfin_m]
      calc (μ fullCircle) ^ 2 / (ENNReal.ofReal (c1 * (μ fullCircle).toReal ^ 2) + R1 μ)
          ≤ (μ fullCircle) ^ 2 / ENNReal.ofReal (c1 * (μ fullCircle).toReal ^ 2) :=
            ENNReal.div_le_div_left le_self_add _
        _ = ENNReal.ofReal c1⁻¹ := by
            rw [hsq_eq, ← ENNReal.ofReal_div_of_pos (mul_pos hc1 (sq_pos_of_pos hm_pos))]
            congr 1; have hne : (μ fullCircle).toReal ^ 2 ≠ 0 := (sq_pos_of_pos hm_pos).ne'
            field_simp
    -- First: capFromEnergy e2 E ≤ M * capFromEnergy e1 E
    have hcap : capFromEnergy e2 E ≤ M * capFromEnergy e1 E := by
      have hS_le : sSup S2 ≤ ENNReal.ofReal M * sSup S1 := by
        refine sSup_le ?_
        rintro v ⟨μ, hfin, hsupp, hpos, rfl⟩
        have he_le : e1 μ ≤ ENNReal.ofReal M * e2 μ := by
          rw [he1 μ hfin, he2 μ hfin, mul_add]
          refine add_le_add ?_ ?_
          · rw [← ENNReal.ofReal_mul hM_pos.le]
            refine ENNReal.ofReal_le_ofReal ?_
            have h2 : c1 ≤ M * c2 := (div_le_iff₀ hc2).mp (le_max_left _ _)
            nlinarith [sq_nonneg (μ fullCircle).toReal]
          · exact le_trans (hRle μ hfin) (by gcongr; exact le_max_right _ _)
        have hdiv : (μ E) ^ 2 / e2 μ ≤ ENNReal.ofReal M * ((μ E) ^ 2 / e1 μ) := by
          have hmul_div : ENNReal.ofReal M * ((μ E) ^ 2 / e1 μ) =
              (ENNReal.ofReal M * (μ E) ^ 2) / e1 μ := by
            rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
          rw [hmul_div]
          calc (μ E) ^ 2 / e2 μ
              = (ENNReal.ofReal M * (μ E) ^ 2) / (ENNReal.ofReal M * e2 μ) := by
                rw [ENNReal.mul_div_mul_left _ _ (ENNReal.ofReal_pos.mpr hM_pos).ne'
                  ENNReal.ofReal_ne_top]
            _ ≤ (ENNReal.ofReal M * (μ E) ^ 2) / e1 μ := ENNReal.div_le_div_left he_le _
        exact le_trans hdiv (by gcongr; exact le_sSup (⟨μ, hfin, hsupp, hpos, rfl⟩ : _ ∈ S1))
      change (sSup S2).toReal ≤ M * (sSup S1).toReal
      calc (sSup S2).toReal
          ≤ (ENNReal.ofReal M * sSup S1).toReal :=
            ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hfin1) hS_le
        _ = M * (sSup S1).toReal := by
            rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM_pos.le]
    -- Second: deficit inequality
    have hdef : capFromEnergy e1 fullCircle - capFromEnergy e1 E ≤
        max (γ * c2 ^ 2 / c1 ^ 2) (c2 / c1) *
          (capFromEnergy e2 fullCircle - capFromEnergy e2 E) := by
      rw [hfull1, hfull2]
      set K : ℝ := max (γ * c2 ^ 2 / c1 ^ 2) (c2 / c1)
      have hK_pos : 0 < K := lt_of_lt_of_le (div_pos hc2 hc1) (le_max_right _ _)
      have hK2 : c2 / c1 ≤ K := le_max_right _ _
      by_cases hex : ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E
      · have hupper : ∀ v ∈ S2,
            v ≤ ENNReal.ofReal (c2⁻¹ - K⁻¹ * (c1⁻¹ - capFromEnergy e1 E)) := by
          rintro v ⟨μ, hfin, hsupp, hpos, rfl⟩
          have hE_eq : μ E = μ fullCircle := measure_eq_fullCircle_of_subset hEsub hsupp
          have hfin_m : μ fullCircle ≠ ⊤ := measure_ne_top μ fullCircle
          have hm_pos : 0 < (μ fullCircle).toReal :=
            ENNReal.toReal_pos (hE_eq ▸ hpos).ne' hfin_m
          have hm2_ne : (μ fullCircle) ^ 2 ≠ 0 := by
            rw [ne_eq, sq_eq_zero_iff]; exact (hE_eq ▸ hpos).ne'
          have hm2_top : (μ fullCircle) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top hfin_m
          set x : ℝ≥0∞ := R1 μ / (μ fullCircle) ^ 2
          set y : ℝ≥0∞ := R2 μ / (μ fullCircle) ^ 2
          have hxy : x ≤ ENNReal.ofReal γ * y := by
            simp only [x, y]
            have hrw : ENNReal.ofReal γ * (R2 μ / (μ fullCircle) ^ 2) =
                (ENNReal.ofReal γ * R2 μ) / (μ fullCircle) ^ 2 := by
              rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
            rw [hrw]
            exact ENNReal.div_le_div_right (hRle μ hfin) _
          have hval1 : (μ E) ^ 2 / e1 μ = (ENNReal.ofReal c1 + x)⁻¹ := by
            rw [hE_eq, he1 μ hfin]
            have hm2_eq : (μ fullCircle) ^ 2 = ENNReal.ofReal ((μ fullCircle).toReal ^ 2) := by
              rw [ENNReal.ofReal_pow hm_pos.le, ENNReal.ofReal_toReal hfin_m]
            have hadd : ENNReal.ofReal (c1 * (μ fullCircle).toReal ^ 2) + R1 μ =
                (μ fullCircle) ^ 2 * (ENNReal.ofReal c1 + x) := by
              rw [mul_add, hm2_eq, ENNReal.ofReal_mul hc1.le, mul_comm (ENNReal.ofReal c1),
                ← hm2_eq, ENNReal.mul_div_cancel hm2_ne hm2_top]
            rw [hadd, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hm2_ne) (Or.inl hm2_top),
              mul_right_comm, ENNReal.inv_mul_cancel hm2_ne hm2_top, one_mul]
          have hval2 : (μ E) ^ 2 / e2 μ = (ENNReal.ofReal c2 + y)⁻¹ := by
            rw [hE_eq, he2 μ hfin]
            have hm2_eq : (μ fullCircle) ^ 2 = ENNReal.ofReal ((μ fullCircle).toReal ^ 2) := by
              rw [ENNReal.ofReal_pow hm_pos.le, ENNReal.ofReal_toReal hfin_m]
            have hadd : ENNReal.ofReal (c2 * (μ fullCircle).toReal ^ 2) + R2 μ =
                (μ fullCircle) ^ 2 * (ENNReal.ofReal c2 + y) := by
              rw [mul_add, hm2_eq, ENNReal.ofReal_mul hc2.le, mul_comm (ENNReal.ofReal c2),
                ← hm2_eq, ENNReal.mul_div_cancel hm2_ne hm2_top]
            rw [hadd, ENNReal.div_eq_inv_mul, ENNReal.mul_inv (Or.inl hm2_ne) (Or.inl hm2_top),
              mul_right_comm, ENNReal.inv_mul_cancel hm2_ne hm2_top, one_mul]
          have hcap1_ge : ((ENNReal.ofReal c1 + x)⁻¹).toReal ≤ capFromEnergy e1 E := by
            change _ ≤ (sSup S1).toReal
            rw [← hval1]
            exact ENNReal.toReal_mono hfin1 (le_sSup (⟨μ, hfin, hsupp, hpos, rfl⟩ : _ ∈ S1))
          have hpt := deficit_pointwise_le hc1 hc2 hγ hxy
          have hreal : ((ENNReal.ofReal c2 + y)⁻¹).toReal ≤
              c2⁻¹ - K⁻¹ * (c1⁻¹ - capFromEnergy e1 E) := by
            have h1 : c1⁻¹ - capFromEnergy e1 E ≤ K * (c2⁻¹ - ((ENNReal.ofReal c2 + y)⁻¹).toReal) :=
              le_trans (by linarith) hpt
            have h2 := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hK_pos.le)
            rw [inv_mul_cancel_left₀ hK_pos.ne'] at h2
            linarith
          have hne_top2 : (ENNReal.ofReal c2 + y)⁻¹ ≠ ⊤ := by
            rw [ne_eq, ENNReal.inv_eq_top]
            exact (lt_of_lt_of_le (ENNReal.ofReal_pos.mpr hc2) le_self_add).ne'
          rw [hval2, ← ENNReal.ofReal_toReal hne_top2]
          exact ENNReal.ofReal_le_ofReal hreal
        have hS2_le : sSup S2 ≤ ENNReal.ofReal (c2⁻¹ - K⁻¹ * (c1⁻¹ - capFromEnergy e1 E)) :=
          sSup_le hupper
        have hnn_rhs : 0 ≤ c2⁻¹ - K⁻¹ * (c1⁻¹ - capFromEnergy e1 E) := by
          have h1 : c1⁻¹ - capFromEnergy e1 E ≤ c1⁻¹ := by
            change c1⁻¹ - (sSup S1).toReal ≤ c1⁻¹
            linarith [ENNReal.toReal_nonneg (a := sSup S1)]
          have h2 : K⁻¹ * (c1⁻¹ - capFromEnergy e1 E) ≤ K⁻¹ * c1⁻¹ :=
            mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hK_pos.le)
          have h3 : K⁻¹ * c1⁻¹ ≤ c2⁻¹ := by
            have := mul_le_mul_of_nonneg_right hK2 (inv_nonneg.mpr hc2.le)
            have hrw : c2 / c1 * c2⁻¹ = c1⁻¹ := by field_simp [hc1.ne', hc2.ne']
            rw [hrw] at this
            have h4 := mul_le_mul_of_nonneg_left this (inv_nonneg.mpr hK_pos.le)
            rw [inv_mul_cancel_left₀ hK_pos.ne'] at h4
            exact h4
          linarith
        have hcap2_le : capFromEnergy e2 E ≤ c2⁻¹ - K⁻¹ * (c1⁻¹ - capFromEnergy e1 E) := by
          change (sSup S2).toReal ≤ _
          calc (sSup S2).toReal
              ≤ (ENNReal.ofReal (c2⁻¹ - K⁻¹ * (c1⁻¹ - capFromEnergy e1 E))).toReal :=
                ENNReal.toReal_mono ENNReal.ofReal_ne_top hS2_le
            _ = c2⁻¹ - K⁻¹ * (c1⁻¹ - capFromEnergy e1 E) := ENNReal.toReal_ofReal hnn_rhs
        have hmul := mul_le_mul_of_nonneg_left (show K⁻¹ * (c1⁻¹ - capFromEnergy e1 E) ≤
            c2⁻¹ - capFromEnergy e2 E by linarith) hK_pos.le
        rwa [mul_inv_cancel_left₀ hK_pos.ne'] at hmul
      · have hempty1 : S1 = ∅ := by
          ext v; simp only [S1, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨μ, hfin, hsupp, hpos, _⟩; exact hex ⟨μ, hfin, hsupp, hpos⟩
        have hempty2 : S2 = ∅ := by
          ext v; simp only [S2, Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false]
          rintro ⟨μ, hfin, hsupp, hpos, _⟩; exact hex ⟨μ, hfin, hsupp, hpos⟩
        change c1⁻¹ - (sSup S1).toReal ≤ K * (c2⁻¹ - (sSup S2).toReal)
        rw [hempty1, hempty2, sSup_empty, bot_eq_zero, ENNReal.toReal_zero, sub_zero, sub_zero]
        have := mul_le_mul_of_nonneg_right hK2 (inv_nonneg.mpr hc2.le)
        have hrw : c2 / c1 * c2⁻¹ = c1⁻¹ := by field_simp [hc1.ne', hc2.ne']
        linarith
    exact ⟨hcap, hdef⟩
  have hRB_le_RA : ∀ (μ : Measure ℝ), IsFiniteMeasure μ → RB μ ≤ ENNReal.ofReal α⁻¹ * RA μ := by
    intro μ hfin
    have h1 := hlow μ hfin
    calc RB μ = ENNReal.ofReal α⁻¹ * (ENNReal.ofReal α * RB μ) := by
          rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hα.le),
            inv_mul_cancel₀ hα.ne', ENNReal.ofReal_one, one_mul]
      _ ≤ ENNReal.ofReal α⁻¹ * RA μ := by gcongr
  constructor
  · intro E hE
    have h1 := (hone ha0 hb0 hβ hA hB hRA0 hRB0 hhigh E hE).1
    have h2 := (hone hb0 ha0 (inv_pos.mpr hα) hB hA hRB0 hRA0 hRB_le_RA E hE).1
    have hMpos : 0 < max (a0 / b0) β := lt_of_lt_of_le hβ (le_max_right _ _)
    refine ⟨?_, h2⟩
    have := mul_le_mul_of_nonneg_left h1 (inv_nonneg.mpr hMpos.le)
    rwa [inv_mul_cancel_left₀ hMpos.ne'] at this
  · intro E hE
    have h1 := (hone ha0 hb0 hβ hA hB hRA0 hRB0 hhigh E hE).2
    have h2 := (hone hb0 ha0 (inv_pos.mpr hα) hB hA hRB0 hRA0 hRB_le_RA E hE).2
    have hKpos : 0 < max (α⁻¹ * a0 ^ 2 / b0 ^ 2) (a0 / b0) :=
      lt_of_lt_of_le (div_pos ha0 hb0) (le_max_right _ _)
    refine ⟨?_, h1⟩
    have := mul_le_mul_of_nonneg_left h2 (inv_nonneg.mpr hKpos.le)
    rwa [inv_mul_cancel_left₀ hKpos.ne'] at this

/-! ## Section 6: Non-periodic `Cap2Int` avatar equivalence and single-arc deficit blow-up -/

private lemma integral_inv_sub_eq_log {a b s : ℝ} (hs : s < a) (hab : a ≤ b) :
    ∫⁻ t in Set.Icc a b, ENNReal.ofReal ((t - s)⁻¹) = ENNReal.ofReal (Real.log ((b - s) /
      (a - s))) := by
  have hpos : ∀ t ∈ Set.Icc a b, 0 < t - s := fun t ht => by linarith [ht.1]
  have hcont : ContinuousOn (fun t => (t - s)⁻¹) (Set.Icc a b) :=
    ContinuousOn.inv₀ (continuous_id.sub continuous_const).continuousOn fun t ht => (hpos t ht).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_compact isCompact_Icc)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact inv_nonneg.mpr (hpos t ht).le)]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => Real.log (x - s)) ((t - s)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have h := ((hasDerivAt_id t).sub_const s).log (hpos t ht).ne'
    exact h.congr_deriv (by simp)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by rw [Set.uIcc_of_le hab] at *; exact hcont.intervalIntegrable_of_Icc hab),
    ← Real.log_div (by linarith) (by linarith)]

private lemma integral_inv_sub_rev_eq_log {a b s : ℝ} (hab : a ≤ b) (hs : b < s) :
    ∫⁻ t in Set.Icc a b, ENNReal.ofReal ((s - t)⁻¹) = ENNReal.ofReal (Real.log ((s - a) /
      (s - b))) := by
  have hpos : ∀ t ∈ Set.Icc a b, 0 < s - t := fun t ht => by linarith [ht.2]
  have hcont : ContinuousOn (fun t => (s - t)⁻¹) (Set.Icc a b) :=
    ContinuousOn.inv₀ (continuous_const.sub continuous_id).continuousOn fun t ht => (hpos t ht).ne'
  rw [← ofReal_integral_eq_lintegral_ofReal (hcont.integrableOn_compact isCompact_Icc)
    (by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact inv_nonneg.mpr (hpos t ht).le)]
  congr 1
  rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hab]
  have hderiv : ∀ t ∈ Set.uIcc a b, HasDerivAt (fun x => -Real.log (s - x)) ((s - t)⁻¹) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have h := (((hasDerivAt_const t s).sub (hasDerivAt_id t)).log (hpos t ht).ne').neg
    have hne : s - t ≠ 0 := (hpos t ht).ne'
    exact h.congr_deriv (by dsimp; field_simp [hne]; ring)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (by rw [Set.uIcc_of_le hab] at *; exact hcont.intervalIntegrable_of_Icc hab)]
  rw [show -Real.log (s - b) - -Real.log (s - a) = Real.log (s - a) - Real.log (s - b) by ring,
    ← Real.log_div (by linarith) (by linarith)]

private lemma logKernel_le_rieszInt_inner_left {s1 s2 : ℝ}
    (hs1 : s1 ∈ Set.Icc 0 Real.pi) (hs2 : s2 ∈ Set.Icc 0 Real.pi) :
    logKernel s1 s2 ≤ ∫⁻ t in fullCircle, rieszIntKernel s1 t * rieszIntKernel s2 t := by
  -- Symmetric in s1, s2; reduce to s1 ≤ s2
  have hsym : ∀ a b : ℝ, a ∈ Set.Icc 0 Real.pi → b ∈ Set.Icc 0 Real.pi → a ≤ b →
      logKernel a b ≤ ∫⁻ t in fullCircle, rieszIntKernel a t * rieszIntKernel b t := by
    intro a b ha hb hab
    by_cases heq : a = b
    · subst heq
      have htop : ∫⁻ t in fullCircle, rieszIntKernel a t * rieszIntKernel a t = ⊤ := by
        rw [eq_top_iff]
        refine le_of_forall_lt fun B hB => ?_
        have hB_ne : B ≠ ⊤ := ne_top_of_lt hB
        set M : ℝ := max B.toReal 1
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        set δ : ℝ := Real.pi * Real.exp (-(M + 1))
        have hδ_pos : 0 < δ := by positivity
        have hδ_lt_pi : δ < Real.pi := by
          have hexp : Real.exp (-(M + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          nlinarith [Real.pi_pos]
        have hsub : Set.Icc (a + δ) (2 * Real.pi) ⊆ fullCircle := fun t ht =>
          ⟨by linarith [ha.1, ht.1], ht.2⟩
        have hle_b : a + δ ≤ 2 * Real.pi := by linarith [ha.2]
        have hpt : ∀ t ∈ Set.Icc (a + δ) (2 * Real.pi),
            ENNReal.ofReal ((t - a)⁻¹) ≤ rieszIntKernel a t * rieszIntKernel a t := by
          intro t ht
          have hta : 0 < t - a := by linarith [ht.1]
          unfold rieszIntKernel
          rw [abs_of_pos hta, if_neg hta.ne', ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_inv, Real.mul_self_sqrt hta.le]
        have hcalc : ENNReal.ofReal (M + 1) ≤
            ∫⁻ t in fullCircle, rieszIntKernel a t * rieszIntKernel a t := by
          calc ENNReal.ofReal (M + 1)
              ≤ ENNReal.ofReal (Real.log ((2 * Real.pi - a) / ((a + δ) - a))) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hge : Real.exp (M + 1) ≤ (2 * Real.pi - a) / ((a + δ) - a) := by
                  rw [add_sub_cancel_left, le_div_iff₀ hδ_pos]
                  have he : Real.exp (M + 1) * δ = Real.pi := by
                    simp only [δ]
                    rw [show Real.exp (M + 1) * (Real.pi * Real.exp (-(M + 1))) =
                        Real.pi * (Real.exp (M + 1) * Real.exp (-(M + 1))) by ring,
                      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
                  linarith [ha.2]
                calc M + 1 = Real.log (Real.exp (M + 1)) := (Real.log_exp _).symm
                  _ ≤ Real.log ((2 * Real.pi - a) / ((a + δ) - a)) :=
                      Real.log_le_log (Real.exp_pos _) hge
            _ = ∫⁻ t in Set.Icc (a + δ) (2 * Real.pi), ENNReal.ofReal ((t - a)⁻¹) :=
                (integral_inv_sub_eq_log (by linarith) hle_b).symm
            _ ≤ ∫⁻ t in Set.Icc (a + δ) (2 * Real.pi),
                  rieszIntKernel a t * rieszIntKernel a t :=
                setLIntegral_mono' measurableSet_Icc hpt
            _ ≤ ∫⁻ t in fullCircle, rieszIntKernel a t * rieszIntKernel a t :=
                lintegral_mono_set hsub
        have hBlt : B < ENNReal.ofReal (M + 1) := by
          rw [← ENNReal.ofReal_toReal hB_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
            (by linarith [le_max_left B.toReal 1])
        exact lt_of_lt_of_le hBlt hcalc
      rw [htop]; exact le_top
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hcd_pos : 0 < circleDist a b := by
        rw [circleDist_eq_two_abs_sin]
        have hsin : 0 < Real.sin ((b - a) / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.1, hb.2])
        rw [show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg, abs_neg, abs_of_pos hsin]
        positivity
      unfold logKernel
      rw [if_neg hcd_pos.ne']
      have hsub : Set.Icc b (2 * Real.pi) ⊆ fullCircle := fun t ht =>
        ⟨by linarith [hb.1, ht.1], ht.2⟩
      have hpt : ∀ t ∈ Set.Icc b (2 * Real.pi),
          ENNReal.ofReal ((t - a)⁻¹) ≤ rieszIntKernel a t * rieszIntKernel b t := by
        intro t ht
        have hta : 0 < t - a := by linarith [ht.1]
        by_cases htb : t = b
        · subst htb; unfold rieszIntKernel
          rw [sub_self, abs_zero, if_pos rfl, abs_of_pos hta, if_neg hta.ne',
            ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
          exact le_top
        · have htb_pos : 0 < t - b := lt_of_le_of_ne (by linarith [ht.1]) (Ne.symm
          (sub_ne_zero.mpr htb))
          unfold rieszIntKernel
          rw [abs_of_pos hta, abs_of_pos htb_pos, if_neg hta.ne', if_neg htb_pos.ne',
            ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq_le : Real.sqrt (t - b) ≤ Real.sqrt (t - a) := Real.sqrt_le_sqrt (by linarith)
          have hinv : (Real.sqrt (t - a))⁻¹ ≤ (Real.sqrt (t - b))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr htb_pos) hsq_le
          calc (t - a)⁻¹ = (Real.sqrt (t - a))⁻¹ * (Real.sqrt (t - a))⁻¹ := by
                rw [← mul_inv, Real.mul_self_sqrt hta.le]
            _ ≤ (Real.sqrt (t - a))⁻¹ * (Real.sqrt (t - b))⁻¹ :=
                mul_le_mul_of_nonneg_left hinv (by positivity)
      calc ENNReal.ofReal (Real.log (2 / circleDist a b))
          ≤ ENNReal.ofReal (Real.log ((2 * Real.pi - a) / (b - a))) := by
            refine ENNReal.ofReal_le_ofReal (Real.log_le_log (div_pos two_pos hcd_pos) ?_)
            have hcd_ge : (2 / Real.pi) * (b - a) ≤ circleDist a b := by
              rw [circleDist_eq_two_abs_sin, show (a - b) / 2 = -((b - a) / 2) by ring,
                Real.sin_neg, abs_neg,
                abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.1, hb.2]))]
              have hsin := Real.mul_le_sin (x := (b - a) / 2) (by linarith) (by linarith [ha.1,
                hb.2])
              linarith
            calc 2 / circleDist a b
                ≤ 2 / ((2 / Real.pi) * (b - a)) :=
                  div_le_div_of_nonneg_left (by norm_num) (by positivity) hcd_ge
              _ = Real.pi / (b - a) := by
                  have hne : b - a ≠ 0 := by linarith
                  field_simp [Real.pi_pos.ne', hne]
              _ ≤ (2 * Real.pi - a) / (b - a) :=
                  div_le_div_of_nonneg_right (by linarith [ha.2]) (by linarith)
        _ = ∫⁻ t in Set.Icc b (2 * Real.pi), ENNReal.ofReal ((t - a)⁻¹) :=
            (integral_inv_sub_eq_log hlt (by linarith [hb.2, Real.pi_pos])).symm
        _ ≤ ∫⁻ t in Set.Icc b (2 * Real.pi), rieszIntKernel a t * rieszIntKernel b t :=
            setLIntegral_mono' measurableSet_Icc hpt
        _ ≤ ∫⁻ t in fullCircle, rieszIntKernel a t * rieszIntKernel b t :=
            lintegral_mono_set hsub
  rcases le_total s1 s2 with hle | hge
  · exact hsym s1 s2 hs1 hs2 hle
  · have hcomm_log : logKernel s1 s2 = logKernel s2 s1 := by
      unfold logKernel; rw [circleDist_comm]
    rw [hcomm_log]
    simpa [mul_comm] using hsym s2 s1 hs2 hs1 hge

private lemma logKernel_le_rieszInt_inner_right {s1 s2 : ℝ}
    (hs1 : s1 ∈ Set.Icc Real.pi (2 * Real.pi)) (hs2 : s2 ∈ Set.Icc Real.pi (2 * Real.pi)) :
    logKernel s1 s2 ≤ ∫⁻ t in fullCircle, rieszIntKernel s1 t * rieszIntKernel s2 t := by
  have hsym : ∀ a b : ℝ, a ∈ Set.Icc Real.pi (2 * Real.pi) → b ∈ Set.Icc Real.pi (2 * Real.pi) →
      a ≤ b → logKernel a b ≤ ∫⁻ t in fullCircle, rieszIntKernel a t * rieszIntKernel b t := by
    intro a b ha hb hab
    by_cases heq : a = b
    · subst heq
      have htop : ∫⁻ t in fullCircle, rieszIntKernel a t * rieszIntKernel a t = ⊤ := by
        rw [eq_top_iff]
        refine le_of_forall_lt fun B hB => ?_
        have hB_ne : B ≠ ⊤ := ne_top_of_lt hB
        set M : ℝ := max B.toReal 1
        have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
        set δ : ℝ := Real.pi * Real.exp (-(M + 1))
        have hδ_pos : 0 < δ := by positivity
        have hδ_lt_pi : δ < Real.pi := by
          have hexp : Real.exp (-(M + 1)) < 1 := Real.exp_lt_one_iff.mpr (by linarith)
          nlinarith [Real.pi_pos]
        have hsub : Set.Icc 0 (a - δ) ⊆ fullCircle := fun t ht =>
          ⟨ht.1, by linarith [ha.2, ht.2]⟩
        have hle_a : 0 ≤ a - δ := by linarith [ha.1]
        have hpt : ∀ t ∈ Set.Icc 0 (a - δ),
            ENNReal.ofReal ((a - t)⁻¹) ≤ rieszIntKernel a t * rieszIntKernel a t := by
          intro t ht
          have hat : 0 < a - t := by linarith [ht.2]
          unfold rieszIntKernel
          rw [abs_sub_comm, abs_of_pos hat, if_neg hat.ne', ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          rw [← mul_inv, Real.mul_self_sqrt hat.le]
        have hcalc : ENNReal.ofReal (M + 1) ≤
            ∫⁻ t in fullCircle, rieszIntKernel a t * rieszIntKernel a t := by
          calc ENNReal.ofReal (M + 1)
              ≤ ENNReal.ofReal (Real.log ((a - 0) / (a - (a - δ)))) := by
                refine ENNReal.ofReal_le_ofReal ?_
                have hge : Real.exp (M + 1) ≤ (a - 0) / (a - (a - δ)) := by
                  rw [sub_zero, sub_sub_cancel a δ, le_div_iff₀ hδ_pos]
                  have he : Real.exp (M + 1) * δ = Real.pi := by
                    simp only [δ]
                    rw [show Real.exp (M + 1) * (Real.pi * Real.exp (-(M + 1))) =
                        Real.pi * (Real.exp (M + 1) * Real.exp (-(M + 1))) by ring,
                      ← Real.exp_add, add_neg_cancel, Real.exp_zero, mul_one]
                  linarith [ha.1]
                calc M + 1 = Real.log (Real.exp (M + 1)) := (Real.log_exp _).symm
                  _ ≤ Real.log ((a - 0) / (a - (a - δ))) := Real.log_le_log (Real.exp_pos _) hge
            _ = ∫⁻ t in Set.Icc 0 (a - δ), ENNReal.ofReal ((a - t)⁻¹) :=
                (integral_inv_sub_rev_eq_log hle_a (by linarith)).symm
            _ ≤ ∫⁻ t in Set.Icc 0 (a - δ), rieszIntKernel a t * rieszIntKernel a t :=
                setLIntegral_mono' measurableSet_Icc hpt
            _ ≤ ∫⁻ t in fullCircle, rieszIntKernel a t * rieszIntKernel a t :=
                lintegral_mono_set hsub
        have hBlt : B < ENNReal.ofReal (M + 1) := by
          rw [← ENNReal.ofReal_toReal hB_ne]
          exact (ENNReal.ofReal_lt_ofReal_iff (by linarith)).mpr
            (by linarith [le_max_left B.toReal 1])
        exact lt_of_lt_of_le hBlt hcalc
      rw [htop]; exact le_top
    · have hlt : a < b := lt_of_le_of_ne hab heq
      have hcd_pos : 0 < circleDist a b := by
        rw [circleDist_eq_two_abs_sin]
        have hsin : 0 < Real.sin ((b - a) / 2) :=
          Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.1, hb.2])
        rw [show (a - b) / 2 = -((b - a) / 2) by ring, Real.sin_neg, abs_neg, abs_of_pos hsin]
        positivity
      unfold logKernel
      rw [if_neg hcd_pos.ne']
      have hsub : Set.Icc 0 a ⊆ fullCircle := fun t ht => ⟨ht.1, by linarith [ha.2, ht.2]⟩
      have hpt : ∀ t ∈ Set.Icc 0 a,
          ENNReal.ofReal ((b - t)⁻¹) ≤ rieszIntKernel a t * rieszIntKernel b t := by
        intro t ht
        have hbt : 0 < b - t := by linarith [ht.2]
        by_cases hta : t = a
        · subst hta; unfold rieszIntKernel
          rw [sub_self, abs_zero, if_pos rfl, abs_sub_comm, abs_of_pos hbt, if_neg hbt.ne',
            ENNReal.top_mul (ENNReal.ofReal_pos.mpr (by positivity)).ne']
          exact le_top
        · have hat : 0 < a - t := lt_of_le_of_ne (by linarith [ht.2]) (Ne.symm
          (sub_ne_zero.mpr (Ne.symm hta)))
          unfold rieszIntKernel
          rw [abs_sub_comm t a, abs_sub_comm t b, abs_of_pos hat, abs_of_pos hbt,
            if_neg hat.ne', if_neg hbt.ne', ← ENNReal.ofReal_mul (by positivity)]
          refine ENNReal.ofReal_le_ofReal ?_
          have hsq_le : Real.sqrt (a - t) ≤ Real.sqrt (b - t) := Real.sqrt_le_sqrt (by linarith)
          have hinv : (Real.sqrt (b - t))⁻¹ ≤ (Real.sqrt (a - t))⁻¹ :=
            inv_anti₀ (Real.sqrt_pos.mpr hat) hsq_le
          calc (b - t)⁻¹ = (Real.sqrt (b - t))⁻¹ * (Real.sqrt (b - t))⁻¹ := by
                rw [← mul_inv, Real.mul_self_sqrt hbt.le]
            _ ≤ (Real.sqrt (a - t))⁻¹ * (Real.sqrt (b - t))⁻¹ :=
                mul_le_mul_of_nonneg_right hinv (by positivity)
      calc ENNReal.ofReal (Real.log (2 / circleDist a b))
          ≤ ENNReal.ofReal (Real.log ((b - 0) / (b - a))) := by
            refine ENNReal.ofReal_le_ofReal (Real.log_le_log (div_pos two_pos hcd_pos) ?_)
            have hcd_ge : (2 / Real.pi) * (b - a) ≤ circleDist a b := by
              rw [circleDist_eq_two_abs_sin, show (a - b) / 2 = -((b - a) / 2) by ring,
                Real.sin_neg, abs_neg,
                abs_of_pos (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith [ha.1, hb.2]))]
              have hsin := Real.mul_le_sin (x := (b - a) / 2) (by linarith) (by linarith [ha.1,
                hb.2])
              linarith
            calc 2 / circleDist a b
                ≤ 2 / ((2 / Real.pi) * (b - a)) :=
                  div_le_div_of_nonneg_left (by norm_num) (by positivity) hcd_ge
              _ = Real.pi / (b - a) := by
                  have hne : b - a ≠ 0 := by linarith
                  field_simp [Real.pi_pos.ne', hne]
              _ ≤ (b - 0) / (b - a) :=
                  div_le_div_of_nonneg_right (by linarith [hb.1]) (by linarith)
        _ = ∫⁻ t in Set.Icc 0 a, ENNReal.ofReal ((b - t)⁻¹) :=
            (integral_inv_sub_rev_eq_log (by linarith [ha.1, Real.pi_pos]) hlt).symm
        _ ≤ ∫⁻ t in Set.Icc 0 a, rieszIntKernel a t * rieszIntKernel b t :=
            setLIntegral_mono' measurableSet_Icc hpt
        _ ≤ ∫⁻ t in fullCircle, rieszIntKernel a t * rieszIntKernel b t :=
            lintegral_mono_set hsub
  rcases le_total s1 s2 with hle | hge
  · exact hsym s1 s2 hs1 hs2 hle
  · have hcomm_log : logKernel s1 s2 = logKernel s2 s1 := by
      unfold logKernel; rw [circleDist_comm]
    rw [hcomm_log]
    simpa [mul_comm] using hsym s2 s1 hs2 hs1 hge

private lemma energy2Int_eq_double_lintegral (μ : Measure ℝ) [IsFiniteMeasure μ] :
    energy2Int μ =
      ∫⁻ s2 in fullCircle, ∫⁻ s1 in fullCircle,
        (∫⁻ t in fullCircle, rieszIntKernel s1 t * rieszIntKernel s2 t) ∂μ ∂μ := by
  unfold energy2Int
  have hsq : ∀ t : ℝ, (∫⁻ s in fullCircle, rieszIntKernel s t ∂μ) ^ 2 =
      ∫⁻ s2 in fullCircle,
        ∫⁻ s1 in fullCircle, rieszIntKernel s1 t * rieszIntKernel s2 t ∂μ ∂μ := by
    intro t
    have hm1 : Measurable (fun s => rieszIntKernel s t) :=
      measurable_rieszIntKernel.comp (measurable_id.prodMk (measurable_const (a := t)))
    rw [sq]
    have h1 : (∫⁻ s in fullCircle, rieszIntKernel s t ∂μ) *
        (∫⁻ s2 in fullCircle, rieszIntKernel s2 t ∂μ) =
        ∫⁻ s2 in fullCircle, (∫⁻ s1 in fullCircle, rieszIntKernel s1 t ∂μ) *
          rieszIntKernel s2 t ∂μ :=
      (lintegral_const_mul _ hm1).symm
    rw [h1]
    refine lintegral_congr fun s2 => (lintegral_mul_const _ hm1).symm
  simp_rw [hsq]
  -- Swap t with s2, then t with s1
  have hm_prod1 : Measurable (Function.uncurry fun t s2 : ℝ =>
      ∫⁻ s1 in fullCircle, rieszIntKernel s1 t * rieszIntKernel s2 t ∂μ) := by
    have h3 : Measurable (fun p : (ℝ × ℝ) × ℝ =>
        rieszIntKernel p.2 p.1.1 * rieszIntKernel p.1.2 p.1.1) :=
      (measurable_rieszIntKernel.comp (measurable_snd.prodMk
        (measurable_fst.comp measurable_fst))).mul
        (measurable_rieszIntKernel.comp ((measurable_snd.comp measurable_fst).prodMk
          (measurable_fst.comp measurable_fst)))
    exact h3.lintegral_prod_right'
  rw [lintegral_lintegral_swap hm_prod1.aemeasurable]
  refine lintegral_congr fun s2 => ?_
  have hm_prod2 : Measurable (Function.uncurry fun t s1 : ℝ =>
      rieszIntKernel s1 t * rieszIntKernel s2 t) :=
    (measurable_rieszIntKernel.comp (measurable_snd.prodMk measurable_fst)).mul
      (measurable_rieszIntKernel.comp ((measurable_const (a := s2)).prodMk measurable_fst))
  exact lintegral_lintegral_swap hm_prod2.aemeasurable

private lemma energy3_le_energy2Int_of_subset {μ : Measure ℝ} [IsFiniteMeasure μ]
    {S : Set ℝ} (hsupp : μ Sᶜ = 0)
    (hker : ∀ s1 ∈ S, ∀ s2 ∈ S,
      logKernel s1 s2 ≤ ∫⁻ t in fullCircle, rieszIntKernel s1 t * rieszIntKernel s2 t) :
    energy3 μ ≤ energy2Int μ := by
  rw [energy2Int_eq_double_lintegral μ]
  unfold energy3
  have hae : ∀ᵐ s ∂(μ.restrict fullCircle), s ∈ S := by
    rw [ae_restrict_iff' measurableSet_fullCircle, ae_iff]
    refine measure_mono_null ?_ hsupp
    intro x hx
    simp only [Set.mem_ofPred_eq, Classical.not_imp] at hx
    exact hx.2
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with s2 hs2
  refine lintegral_mono_ae ?_
  filter_upwards [hae] with s1 hs1
  exact hker s1 hs1 s2 hs2

private lemma Cap2Int_sSup_le_four_Cap3 (E : Set ℝ) (hE_meas : MeasurableSet E)
    (hE_sub : E ⊆ fullCircle) :
    sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
      v = (μ E) ^ 2 / energy2Int μ} ≤
    4 * sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
      v = (μ E) ^ 2 / energy3 μ} := by
  refine sSup_le ?_
  rintro v ⟨μ, hfin, hsupp, hpos, rfl⟩
  let S1 : Set ℝ := Set.Icc 0 Real.pi
  let S2 : Set ℝ := Set.Ioc Real.pi (2 * Real.pi)
  let μ1 : Measure ℝ := μ.restrict S1
  let μ2 : Measure ℝ := μ.restrict S2
  have hS1_meas : MeasurableSet S1 := measurableSet_Icc
  have hcov : E ⊆ S1 ∪ S2 := by
    intro x hx
    have hfc := hE_sub hx
    simp only [S1, S2, Set.mem_union, Set.mem_Icc, Set.mem_Ioc]
    rcases le_or_gt x Real.pi with hle | hgt
    · exact Or.inl ⟨hfc.1, hle⟩
    · exact Or.inr ⟨hgt, hfc.2⟩
  have hsum_ge : μ E ≤ μ1 E + μ2 E := by
    have hE1 : E ⊆ (E ∩ S1) ∪ (E ∩ S2) := fun x hx => by
      rcases hcov hx with h1 | h2
      · exact Or.inl ⟨hx, h1⟩
      · exact Or.inr ⟨hx, h2⟩
    have h1 : μ (E ∩ S1) = μ1 E := (Measure.restrict_apply hE_meas).symm
    have h2 : μ (E ∩ S2) = μ2 E := (Measure.restrict_apply hE_meas).symm
    calc μ E ≤ μ ((E ∩ S1) ∪ (E ∩ S2)) := measure_mono hE1
      _ ≤ μ (E ∩ S1) + μ (E ∩ S2) := measure_union_le _ _
      _ = μ1 E + μ2 E := by rw [h1, h2]
  have hmono_e : ∀ (S : Set ℝ), energy2Int (μ.restrict S) ≤ energy2Int μ := fun S => by
    unfold energy2Int
    refine lintegral_mono fun t => pow_le_pow_left' ?_ 2
    exact lintegral_mono' (Measure.restrict_mono Set.Subset.rfl Measure.restrict_le_self) le_rfl
  have hcase : ∀ (S : Set ℝ) (hS_meas : MeasurableSet S)
      (hker : ∀ s1 ∈ S, ∀ s2 ∈ S,
        logKernel s1 s2 ≤ ∫⁻ t in fullCircle, rieszIntKernel s1 t * rieszIntKernel s2 t)
      (hdom : μ E ≤ 2 * (μ.restrict S) E),
      (μ E) ^ 2 / energy2Int μ ≤
        4 * sSup {v : ℝ≥0∞ | ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν Eᶜ = 0 ∧ 0 < ν E ∧
          v = (ν E) ^ 2 / energy3 ν} := by
    intro S hS_meas hker hdom
    let ν := μ.restrict S
    have hfinν : IsFiniteMeasure ν := inferInstance
    have hsuppν : ν Eᶜ = 0 :=
      measure_mono_null le_rfl (le_antisymm (le_trans
        (Measure.restrict_le_self Eᶜ) hsupp.le) zero_le)
    have hposν : 0 < ν E := by
      by_contra h0
      have hν0 : ν E = 0 := le_antisymm (not_lt.mp h0) zero_le
      rw [hν0, mul_zero] at hdom
      exact (lt_of_lt_of_le hpos hdom).false
    have hsuppS : ν Sᶜ = 0 := by
      rw [Measure.restrict_apply hS_meas.compl, Set.compl_inter_self, measure_empty]
    have he3 : energy3 ν ≤ energy2Int μ :=
      le_trans (energy3_le_energy2Int_of_subset hsuppS hker) (hmono_e S)
    have hsq_dom : (μ E) ^ 2 ≤ 4 * (ν E) ^ 2 := by
      calc (μ E) ^ 2 ≤ (2 * ν E) ^ 2 := pow_le_pow_left' hdom 2
        _ = 4 * (ν E) ^ 2 := by rw [mul_pow]; norm_num
    have h4mul : (4 * (ν E) ^ 2) / energy3 ν = 4 * ((ν E) ^ 2 / energy3 ν) := by
      rw [ENNReal.div_eq_inv_mul, ENNReal.div_eq_inv_mul]; ring
    calc (μ E) ^ 2 / energy2Int μ
        ≤ (4 * (ν E) ^ 2) / energy3 ν :=
          le_trans (ENNReal.div_le_div_right hsq_dom _) (ENNReal.div_le_div_left he3 _)
      _ = 4 * ((ν E) ^ 2 / energy3 ν) := h4mul
      _ ≤ 4 * sSup _ := by gcongr; exact le_sSup ⟨ν, hfinν, hsuppν, hposν, rfl⟩
  rcases le_total (μ1 E) (μ2 E) with hle | hge
  · have hdom : μ E ≤ 2 * (μ.restrict (Set.Icc Real.pi (2 * Real.pi))) E := by
      have hsub : S2 ⊆ Set.Icc Real.pi (2 * Real.pi) := Set.Ioc_subset_Icc_self
      calc μ E ≤ μ1 E + μ2 E := hsum_ge
        _ ≤ μ2 E + μ2 E := add_le_add hle le_rfl
        _ = 2 * μ2 E := (two_mul _).symm
        _ ≤ 2 * (μ.restrict (Set.Icc Real.pi (2 * Real.pi))) E := by
            gcongr; exact Measure.restrict_mono hsub le_rfl
    exact hcase (Set.Icc Real.pi (2 * Real.pi)) measurableSet_Icc
      (fun s1 hs1 s2 hs2 => logKernel_le_rieszInt_inner_right hs1 hs2) hdom
  · have hdom : μ E ≤ 2 * μ1 E := by
      calc μ E ≤ μ1 E + μ2 E := hsum_ge
        _ ≤ μ1 E + μ1 E := add_le_add le_rfl hge
        _ = 2 * μ1 E := (two_mul _).symm
    exact hcase S1 hS1_meas
      (fun s1 hs1 s2 hs2 => logKernel_le_rieszInt_inner_left hs1 hs2) hdom

private lemma Cap2Int_bounds (E : Set ℝ) (hE_meas : MeasurableSet E) (hE_sub : E ⊆ fullCircle) :
    Cap2Per E ≤ Cap2Int E ∧ Cap2Int E ≤ 4 * Cap3 E := by
  set S2int : Set ℝ≥0∞ := {v | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
    v = (μ E) ^ 2 / energy2Int μ}
  set S3 : Set ℝ≥0∞ := {v | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
    v = (μ E) ^ 2 / energy3 μ}
  have hS3_ne_top : sSup S3 ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.log 2)⁻¹) ENNReal.ofReal_ne_top
      (sSup_le ?_)
    rintro v ⟨μ, hfin, hsupp, hpos, rfl⟩
    have hE_eq : μ E = μ fullCircle := measure_eq_fullCircle_of_subset hE_sub hsupp
    rw [hE_eq, energy3_eq_fourier μ, muModeSq_zero]
    have hfin_m : μ fullCircle ≠ ⊤ := measure_ne_top μ fullCircle
    have hm_pos : 0 < (μ fullCircle).toReal := ENNReal.toReal_pos (hE_eq ▸ hpos).ne' hfin_m
    have hsq_eq : (μ fullCircle) ^ 2 = ENNReal.ofReal ((μ fullCircle).toReal ^ 2) := by
      rw [ENNReal.ofReal_pow hm_pos.le, ENNReal.ofReal_toReal hfin_m]
    calc (μ fullCircle) ^ 2 /
          (ENNReal.ofReal (Real.log 2 * (μ fullCircle).toReal ^ 2) +
            ∑' k : ℕ, ENNReal.ofReal (muModeSq μ (k + 1) / (k + 1 : ℝ)))
        ≤ (μ fullCircle) ^ 2 / ENNReal.ofReal (Real.log 2 * (μ fullCircle).toReal ^ 2) :=
          ENNReal.div_le_div_left le_self_add _
      _ = ENNReal.ofReal (Real.log 2)⁻¹ := by
          rw [hsq_eq, ← ENNReal.ofReal_div_of_pos
            (mul_pos (Real.log_pos (by norm_num)) (sq_pos_of_pos hm_pos))]
          congr 1; have hne : (μ fullCircle).toReal ^ 2 ≠ 0 := (sq_pos_of_pos hm_pos).ne'
          field_simp
  have hS2_le : sSup S2int ≤ 4 * sSup S3 := Cap2Int_sSup_le_four_Cap3 E hE_meas hE_sub
  have hS2_ne_top : sSup S2int ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top (by simp) hS3_ne_top) hS2_le
  constructor
  · have hle_k : ∀ s t : ℝ, rieszIntKernel s t ≤ rieszPerKernel s t := by
      intro s t
      unfold rieszIntKernel rieszPerKernel
      have hcd : circleDist s t ≤ |t - s| := by
        rw [abs_sub_comm]; exact circleDist_le_abs_sub s t
      split_ifs with h1 h2 h3
      · exact le_rfl
      · exact absurd (le_antisymm (h1 ▸ hcd) (circleDist_nonneg s t)) h2
      · exact le_top
      · refine ENNReal.ofReal_le_ofReal ?_
        have hcd_pos : 0 < circleDist s t := lt_of_le_of_ne (circleDist_nonneg s t) (Ne.symm h3)
        exact inv_anti₀ (Real.sqrt_pos.mpr hcd_pos) (Real.sqrt_le_sqrt hcd)
    have hS_le : sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
        v = (μ E) ^ 2 / energy2Per μ} ≤ sSup S2int := by
      refine sSup_le ?_
      rintro v ⟨μ, hfin, hsupp, hpos, rfl⟩
      have he : energy2Int μ ≤ energy2Per μ :=
        lintegral_mono fun t => pow_le_pow_left' (lintegral_mono fun s => hle_k s t) 2
      exact le_trans (ENNReal.div_le_div_left he _) (le_sSup (⟨μ, hfin, hsupp, hpos,
        rfl⟩ : _ ∈ S2int))
    exact ENNReal.toReal_mono hS2_ne_top hS_le
  · change (sSup S2int).toReal ≤ 4 * (sSup S3).toReal
    calc (sSup S2int).toReal
        ≤ (4 * sSup S3).toReal := ENNReal.toReal_mono (ENNReal.mul_ne_top
          (by simp) hS3_ne_top) hS2_le
      _ = 4 * (sSup S3).toReal := by rw [ENNReal.toReal_mul]; norm_num

/-- Affine rescaling of Lebesgue `lintegral` on `[ε, 2π - ε]`. -/
private lemma lintegral_affine_arc {ε : ℝ} (_hε0 : 0 < ε) (hε1 : ε < Real.pi)
    {F : ℝ → ℝ≥0∞} (hF : Measurable F) :
    ∫⁻ t in Set.Icc ε (2 * Real.pi - ε), F t =
      ENNReal.ofReal (1 - ε / Real.pi) *
        ∫⁻ τ in fullCircle, F (ε + (1 - ε / Real.pi) * τ) := by
  set ρ : ℝ := 1 - ε / Real.pi
  have hρ_pos : 0 < ρ := by
    simp only [ρ]
    have : ε / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hε1
    linarith
  let ψ : ℝ → ℝ := fun τ => ε + ρ * τ
  have hψ_meas : Measurable ψ := continuous_const.add (continuous_const.mul continuous_id)
    |>.measurable
  have hmap : Measure.map ψ volume = ENNReal.ofReal ρ⁻¹ • volume := by
    ext S hS
    rw [Measure.map_apply hψ_meas hS, Measure.smul_apply, smul_eq_mul]
    have hpre : ψ ⁻¹' S = (fun τ => ρ * τ) ⁻¹' ((fun x => ε + x) ⁻¹' S) := rfl
    rw [hpre, Real.volume_preimage_mul_left hρ_pos.ne', abs_of_pos (inv_pos.mpr hρ_pos),
      measure_preimage_add]
  have hvol_eq : volume = ENNReal.ofReal ρ • Measure.map ψ volume := by
    rw [hmap, smul_smul, ← ENNReal.ofReal_mul hρ_pos.le, mul_inv_cancel₀ hρ_pos.ne',
      ENNReal.ofReal_one, one_smul]
  have hind : ∀ τ, (Set.Icc ε (2 * Real.pi - ε)).indicator F (ψ τ) =
      fullCircle.indicator (fun τ => F (ψ τ)) τ := by
    intro τ
    have hmem : ψ τ ∈ Set.Icc ε (2 * Real.pi - ε) ↔ τ ∈ fullCircle := by
      simp only [ψ, fullCircle, Set.mem_Icc, ρ]
      have h2pi : 2 * Real.pi * (1 - ε / Real.pi) = 2 * Real.pi - 2 * ε := by
        field_simp [Real.pi_pos.ne']
      constructor
      · rintro ⟨h1, h2⟩
        constructor
        · nlinarith [hρ_pos]
        · have : (1 - ε / Real.pi) * τ ≤ (1 - ε / Real.pi) * (2 * Real.pi) := by linarith
          exact le_of_mul_le_mul_left this hρ_pos
      · rintro ⟨h1, h2⟩
        constructor
        · nlinarith [hρ_pos]
        · have := mul_le_mul_of_nonneg_left h2 hρ_pos.le
          linarith
    by_cases hτ : τ ∈ fullCircle
    · rw [Set.indicator_of_mem (hmem.mpr hτ), Set.indicator_of_mem hτ]
    · rw [Set.indicator_of_notMem (mt hmem.mp hτ), Set.indicator_of_notMem hτ]
  conv_lhs =>
    rw [← lintegral_indicator measurableSet_Icc, hvol_eq, lintegral_smul_measure,
      lintegral_map (hF.indicator measurableSet_Icc) hψ_meas]
  simp_rw [hind]
  rw [lintegral_indicator measurableSet_fullCircle, smul_eq_mul]

/-- Affine scale-invariance lower bound on the `Cap2Int` deficit of `[ε, 2π - ε]`. -/
private lemma Cap2Int_arc_deficit_lower {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Cap2Int fullCircle ^ 2 / (Real.pi + Cap2Int fullCircle) * ε ≤
      Cap2Int fullCircle - Cap2Int (Set.Icc ε (2 * Real.pi - ε)) := by
  have hε_pi : ε < Real.pi := lt_trans hε1 (by linarith [Real.pi_gt_three])
  set E := Set.Icc ε (2 * Real.pi - ε)
  have hE_sub : E ⊆ fullCircle := fun x hx => ⟨le_trans hε0.le hx.1, le_trans hx.2 (by linarith)⟩
  set C0 := Cap2Int fullCircle
  have hC0_pos : 0 < C0 := by
    have hper : Cap2Per fullCircle = (2 * Real.pi * hHat 0 ^ 2)⁻¹ :=
      capFromEnergy_fullCircle_eq (mul_pos (by positivity) (sq_pos_of_pos (hHat_pos 0)))
        (fun μ hfin => by rw [energy2Per_eq_fourier μ, muModeSq_zero])
        (by simp [muModeSq_volume_fullCircle])
    have hper_pos : 0 < Cap2Per fullCircle := by
      rw [hper]; exact inv_pos.mpr (mul_pos (by positivity) (sq_pos_of_pos (hHat_pos 0)))
    exact lt_of_lt_of_le hper_pos (Cap2Int_bounds fullCircle measurableSet_fullCircle
      (Set.Subset.refl _)).1
  have hS0_ne_top : sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ fullCircleᶜ = 0 ∧
      0 < μ fullCircle ∧ v = (μ fullCircle) ^ 2 / energy2Int μ} ≠ ⊤ := by
    have h3 : sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ fullCircleᶜ = 0 ∧
        0 < μ fullCircle ∧ v = (μ fullCircle) ^ 2 / energy3 μ} ≤ ENNReal.ofReal (Real.log 2)⁻¹ := by
      refine sSup_le ?_
      rintro v ⟨μ, hfin, _, hpos, rfl⟩
      rw [energy3_eq_fourier μ, muModeSq_zero]
      have hfin_m : μ fullCircle ≠ ⊤ := measure_ne_top μ fullCircle
      have hm_pos : 0 < (μ fullCircle).toReal := ENNReal.toReal_pos hpos.ne' hfin_m
      have hsq_eq : (μ fullCircle) ^ 2 = ENNReal.ofReal ((μ fullCircle).toReal ^ 2) := by
        rw [ENNReal.ofReal_pow hm_pos.le, ENNReal.ofReal_toReal hfin_m]
      calc (μ fullCircle) ^ 2 /
            (ENNReal.ofReal (Real.log 2 * (μ fullCircle).toReal ^ 2) + _)
          ≤ (μ fullCircle) ^ 2 / ENNReal.ofReal (Real.log 2 * (μ fullCircle).toReal ^ 2) :=
            ENNReal.div_le_div_left le_self_add _
        _ = ENNReal.ofReal (Real.log 2)⁻¹ := by
            rw [hsq_eq, ← ENNReal.ofReal_div_of_pos
              (mul_pos (Real.log_pos (by norm_num)) (sq_pos_of_pos hm_pos))]
            congr 1; have hne : (μ fullCircle).toReal ^ 2 ≠ 0 := (sq_pos_of_pos hm_pos).ne'
            field_simp
    exact ne_top_of_le_ne_top
      (ENNReal.mul_ne_top (by simp) (ne_top_of_le_ne_top ENNReal.ofReal_ne_top h3))
      (Cap2Int_sSup_le_four_Cap3 fullCircle measurableSet_fullCircle (Set.Subset.refl _))
  set SE : Set ℝ≥0∞ := {v | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
    v = (μ E) ^ 2 / energy2Int μ}
  have hSE_le : sSup SE ≤ ENNReal.ofReal ((C0⁻¹ + ε / Real.pi)⁻¹) := by
    refine sSup_le ?_
    rintro v ⟨μ, hfin, hsupp, hpos, rfl⟩
    set ρ : ℝ := 1 - ε / Real.pi
    have hρ_pos : 0 < ρ := by
      simp only [ρ]; have : ε / Real.pi < 1 := (div_lt_one Real.pi_pos).mpr hε_pi; linarith
    let φ : ℝ → ℝ := fun s => ρ⁻¹ * (s - ε)
    have hφ_meas : Measurable φ :=
      (continuous_const.mul (continuous_id.sub continuous_const)).measurable
    let ν : Measure ℝ := Measure.map φ μ
    have hfinν : IsFiniteMeasure ν := Measure.isFiniteMeasure_map μ φ
    have hpre_fc : φ ⁻¹' fullCircle = E := by
      ext s
      simp only [Set.mem_preimage, φ, fullCircle, E, Set.mem_Icc]
      have h2pi : ρ * (2 * Real.pi) = 2 * Real.pi - 2 * ε := by
        simp only [ρ]; field_simp [Real.pi_pos.ne']
      constructor
      · rintro ⟨h1, h2⟩
        have h1' := mul_le_mul_of_nonneg_left h1 hρ_pos.le
        have h2' := mul_le_mul_of_nonneg_left h2 hρ_pos.le
        rw [mul_zero, mul_inv_cancel_left₀ hρ_pos.ne'] at h1'
        rw [mul_inv_cancel_left₀ hρ_pos.ne', h2pi] at h2'
        exact ⟨by linarith, by linarith⟩
      · rintro ⟨h1, h2⟩
        constructor
        · exact mul_nonneg (inv_nonneg.mpr hρ_pos.le) (by linarith)
        · rw [inv_mul_le_iff₀ hρ_pos]; linarith
    have hν_compl : ν fullCircleᶜ = 0 := by
      rw [Measure.map_apply hφ_meas measurableSet_fullCircle.compl, Set.preimage_compl,
        hpre_fc, hsupp]
    have hν_fc : ν fullCircle = μ E := by
      rw [Measure.map_apply hφ_meas measurableSet_fullCircle, hpre_fc]
    have hν_pos : 0 < ν fullCircle := by rwa [hν_fc]
    let W : ℝ → ℝ≥0∞ := fun t => (∫⁻ s in fullCircle, rieszIntKernel s t ∂μ) ^ 2
    have hW_meas : Measurable W := (measurable_rieszIntKernel.lintegral_prod_left').pow_const 2
    have hint_eq : ∫⁻ t in E, W t = energy2Int ν := by
      rw [lintegral_affine_arc hε0 hε_pi hW_meas]
      unfold energy2Int
      have hW_comp_meas : Measurable (fun τ => W (ε + ρ * τ)) :=
        hW_meas.comp (continuous_const.add (continuous_const.mul continuous_id)).measurable
      rw [← lintegral_const_mul (ENNReal.ofReal ρ) hW_comp_meas]
      refine lintegral_congr fun τ => ?_
      have hW_val : W (ε + ρ * τ) = ENNReal.ofReal ρ⁻¹ *
          (∫⁻ σ in fullCircle, rieszIntKernel σ τ ∂ν) ^ 2 := by
        dsimp only [W]
        have hfc_univ : ∫⁻ s in fullCircle, rieszIntKernel s (ε + ρ * τ) ∂μ =
            ∫⁻ s, rieszIntKernel s (ε + ρ * τ) ∂μ := by
          rw [← lintegral_indicator measurableSet_fullCircle]
          refine lintegral_congr_ae ?_
          have hae : ∀ᵐ s ∂μ, s ∈ fullCircle := by
            rw [ae_iff]
            exact measure_mono_null (fun x hx => fun hxE => hx (hE_sub hxE)) hsupp
          filter_upwards [hae] with s hs
          exact Set.indicator_of_mem hs _
        have hν_univ : ∫⁻ σ in fullCircle, rieszIntKernel σ τ ∂ν =
            ∫⁻ σ, rieszIntKernel σ τ ∂ν := by
          rw [← lintegral_indicator measurableSet_fullCircle]
          refine lintegral_congr_ae ?_
          have hae : ∀ᵐ σ ∂ν, σ ∈ fullCircle := by rw [ae_iff]; exact hν_compl
          filter_upwards [hae] with σ hσ
          exact Set.indicator_of_mem hσ _
        have hker_scale : ∀ s : ℝ, rieszIntKernel s (ε + ρ * τ) =
            ENNReal.ofReal (Real.sqrt ρ)⁻¹ * rieszIntKernel (φ s) τ := by
          intro s
          unfold rieszIntKernel
          have habs : |(ε + ρ * τ) - s| = ρ * |τ - φ s| := by
            have h1 : (ε + ρ * τ) - s = ρ * (τ - φ s) := by
              simp only [φ]; field_simp [hρ_pos.ne']; ring
            rw [h1, abs_mul, abs_of_pos hρ_pos]
          rw [habs]
          by_cases h0 : |τ - φ s| = 0
          · rw [h0, mul_zero, if_pos rfl,
              ENNReal.mul_top (ENNReal.ofReal_pos.mpr (by positivity)).ne']
          · have hp0 : ρ * |τ - φ s| ≠ 0 := mul_ne_zero hρ_pos.ne' h0
            rw [if_neg hp0, if_neg h0, ← ENNReal.ofReal_mul (by positivity),
              Real.sqrt_mul hρ_pos.le, mul_inv]
        rw [hfc_univ, hν_univ]
        simp_rw [hker_scale]
        have hm_k : Measurable (fun σ => rieszIntKernel σ τ) :=
          measurable_rieszIntKernel.comp (measurable_id.prodMk (measurable_const (a := τ)))
        have hm_comp : Measurable (fun s => rieszIntKernel (φ s) τ) := hm_k.comp hφ_meas
        rw [lintegral_const_mul _ hm_comp, ← lintegral_map hm_k hφ_meas,
          mul_pow, ← ENNReal.ofReal_pow (by positivity), inv_pow, Real.sq_sqrt hρ_pos.le]
      rw [hW_val, ← mul_assoc, ← ENNReal.ofReal_mul hρ_pos.le,
        mul_inv_cancel₀ hρ_pos.ne', ENNReal.ofReal_one, one_mul]
    -- Exterior contribution on [0, ε) ∪ (2π - ε, 2π] ≥ ENNReal.ofReal (ε / π) * (μ E)^2
    let A1 : Set ℝ := Set.Ico 0 ε
    let A2 : Set ℝ := Set.Ioc (2 * Real.pi - ε) (2 * Real.pi)
    have hW_ext : ∀ t ∈ fullCircle, ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 ≤ W t := by
      intro t ht
      dsimp only [W]
      have hinner_ge : ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * μ E ≤
          ∫⁻ s in fullCircle, rieszIntKernel s t ∂μ := by
        calc ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * μ E
            = ∫⁻ _ in E, ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ ∂μ := by
              rw [setLIntegral_const]
          _ ≤ ∫⁻ s in E, rieszIntKernel s t ∂μ := by
              refine setLIntegral_mono' measurableSet_Icc fun s hs => ?_
              unfold rieszIntKernel
              split_ifs with h0
              · exact le_top
              · refine ENNReal.ofReal_le_ofReal ?_
                have hpos_ts : 0 < |t - s| := lt_of_le_of_ne (abs_nonneg _) (Ne.symm h0)
                have hle_2pi : |t - s| ≤ 2 * Real.pi := by
                  rw [abs_le]
                  have hsfc := hE_sub hs
                  exact ⟨by linarith [ht.1, hsfc.2], by linarith [ht.2, hsfc.1]⟩
                exact inv_anti₀ (Real.sqrt_pos.mpr hpos_ts) (Real.sqrt_le_sqrt hle_2pi)
          _ ≤ ∫⁻ s in fullCircle, rieszIntKernel s t ∂μ := lintegral_mono_set hE_sub
      calc ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2
          = (ENNReal.ofReal (Real.sqrt (2 * Real.pi))⁻¹ * μ E) ^ 2 := by
            rw [mul_pow, ← ENNReal.ofReal_pow (by positivity), inv_pow,
              Real.sq_sqrt (by positivity)]
        _ ≤ (∫⁻ s in fullCircle, rieszIntKernel s t ∂μ) ^ 2 := pow_le_pow_left' hinner_ge 2
    have hsplit : fullCircle = A1 ∪ E ∪ A2 := by
      ext t
      simp only [fullCircle, A1, E, A2, Set.mem_union, Set.mem_Icc, Set.mem_Ico, Set.mem_Ioc]
      constructor
      · rintro ⟨h0, h2⟩
        rcases lt_or_ge t ε with hlt | hge
        · exact Or.inl (Or.inl ⟨h0, hlt⟩)
        · rcases le_or_gt t (2 * Real.pi - ε) with hle | hgt
          · exact Or.inl (Or.inr ⟨hge, hle⟩)
          · exact Or.inr ⟨hgt, h2⟩
      · rintro ((⟨h0, h1⟩ | ⟨h0, h1⟩) | ⟨h0, h1⟩) <;> constructor <;> linarith
    have hdisj1 : Disjoint A1 E := by
      rw [Set.disjoint_left]; intro t ht1 htE; linarith [ht1.2, htE.1]
    have hdisj2 : Disjoint (A1 ∪ E) A2 := by
      rw [Set.disjoint_left]
      rintro t (ht1 | htE) ht2
      · linarith [ht1.2, ht2.1, hε_pi]
      · linarith [htE.2, ht2.1]
    have htot : energy2Int μ = (∫⁻ t in A1, W t) + (∫⁻ t in E, W t) + (∫⁻ t in A2, W t) := by
      change ∫⁻ t in fullCircle, W t = _
      rw [hsplit, Measure.restrict_union hdisj2 measurableSet_Ioc, lintegral_add_measure,
        Measure.restrict_union hdisj1 measurableSet_Icc, lintegral_add_measure]
    have hA1_ge : ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 * ENNReal.ofReal ε ≤
        ∫⁻ t in A1, W t := by
      calc ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 * ENNReal.ofReal ε
          = ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 * volume A1 := by
            simp [A1, Real.volume_Ico]
        _ = ∫⁻ _ in A1, ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 := by rw [setLIntegral_const]
        _ ≤ ∫⁻ t in A1, W t :=
            setLIntegral_mono' measurableSet_Ico fun t ht =>
              hW_ext t ⟨ht.1, by linarith [ht.2, hε_pi]⟩
    have hA2_ge : ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 * ENNReal.ofReal ε ≤
        ∫⁻ t in A2, W t := by
      calc ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 * ENNReal.ofReal ε
          = ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 * volume A2 := by
            simp [A2, Real.volume_Ioc]
        _ = ∫⁻ _ in A2, ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 := by rw [setLIntegral_const]
        _ ≤ ∫⁻ t in A2, W t :=
            setLIntegral_mono' measurableSet_Ioc fun t ht =>
              hW_ext t ⟨by linarith [ht.1, hε_pi], ht.2⟩
    have hν_bound : ENNReal.ofReal C0⁻¹ * (μ E) ^ 2 ≤ energy2Int ν := by
      have hle_sSup : (ν fullCircle) ^ 2 / energy2Int ν ≤ ENNReal.ofReal C0 := by
        have h1 : (ν fullCircle) ^ 2 / energy2Int ν ≤ sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ,
            IsFiniteMeasure μ ∧ μ fullCircleᶜ = 0 ∧ 0 < μ fullCircle ∧
            v = (μ fullCircle) ^ 2 / energy2Int μ} :=
          le_sSup ⟨ν, hfinν, hν_compl, hν_pos, rfl⟩
        have h2 : sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ fullCircleᶜ = 0 ∧
            0 < μ fullCircle ∧ v = (μ fullCircle) ^ 2 / energy2Int μ} = ENNReal.ofReal C0 :=
          (ENNReal.ofReal_toReal hS0_ne_top).symm
        rwa [h2] at h1
      rw [hν_fc] at hle_sSup
      by_cases he_top : energy2Int ν = ⊤
      · rw [he_top]; exact le_top
      by_cases he0 : energy2Int ν = 0
      · rw [he0, ENNReal.div_zero (by rw [ne_eq, sq_eq_zero_iff]; exact hpos.ne')] at hle_sSup
        exact absurd (eq_top_iff.mpr hle_sSup) ENNReal.ofReal_ne_top
      have hmul : ((μ E) ^ 2 / energy2Int ν) * energy2Int ν ≤
          ENNReal.ofReal C0 * energy2Int ν := by gcongr
      rw [ENNReal.div_mul_cancel he0 he_top] at hmul
      calc ENNReal.ofReal C0⁻¹ * (μ E) ^ 2
          ≤ ENNReal.ofReal C0⁻¹ * (ENNReal.ofReal C0 * energy2Int ν) := by gcongr
        _ = energy2Int ν := by
            rw [← mul_assoc, ← ENNReal.ofReal_mul (inv_nonneg.mpr hC0_pos.le),
              inv_mul_cancel₀ hC0_pos.ne', ENNReal.ofReal_one, one_mul]
    have he_total : ENNReal.ofReal (C0⁻¹ + ε / Real.pi) * (μ E) ^ 2 ≤ energy2Int μ := by
      have h2ext : ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 * ENNReal.ofReal ε +
          ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 * ENNReal.ofReal ε =
          ENNReal.ofReal (ε / Real.pi) * (μ E) ^ 2 := by
        rw [← two_mul, show 2 * (ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 * ENNReal.ofReal ε) =
            (2 * ENNReal.ofReal (2 * Real.pi)⁻¹ * ENNReal.ofReal ε) * (μ E) ^ 2 by ring,
          show (2 : ℝ≥0∞) = ENNReal.ofReal 2 by norm_num,
          ← ENNReal.ofReal_mul (by norm_num), ← ENNReal.ofReal_mul (by positivity)]
        congr 2; field_simp [Real.pi_pos.ne']
      rw [htot, hint_eq, ENNReal.ofReal_add (inv_nonneg.mpr hC0_pos.le) (by positivity), add_mul]
      calc ENNReal.ofReal C0⁻¹ * (μ E) ^ 2 + ENNReal.ofReal (ε / Real.pi) * (μ E) ^ 2
          = (ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 * ENNReal.ofReal ε +
              ENNReal.ofReal C0⁻¹ * (μ E) ^ 2) +
              ENNReal.ofReal (2 * Real.pi)⁻¹ * (μ E) ^ 2 * ENNReal.ofReal ε := by
            rw [← h2ext]; ring
        _ ≤ (∫⁻ t in A1, W t) + energy2Int ν + (∫⁻ t in A2, W t) :=
            add_le_add (add_le_add hA1_ge hν_bound) hA2_ge
    have hm_ne0 : (μ E) ^ 2 ≠ 0 := by rw [ne_eq, sq_eq_zero_iff]; exact hpos.ne'
    have hm_top : (μ E) ^ 2 ≠ ⊤ := ENNReal.pow_ne_top (measure_ne_top μ E)
    calc (μ E) ^ 2 / energy2Int μ
        ≤ (μ E) ^ 2 / (ENNReal.ofReal (C0⁻¹ + ε / Real.pi) * (μ E) ^ 2) :=
          ENNReal.div_le_div_left he_total _
      _ = (ENNReal.ofReal (C0⁻¹ + ε / Real.pi))⁻¹ := by
          have hc_ne0 : ENNReal.ofReal (C0⁻¹ + ε / Real.pi) ≠ 0 :=
            (ENNReal.ofReal_pos.mpr (by positivity)).ne'
          rw [ENNReal.div_eq_inv_mul,
            ENNReal.mul_inv (Or.inl hc_ne0) (Or.inl ENNReal.ofReal_ne_top),
            mul_assoc, ENNReal.inv_mul_cancel hm_ne0 hm_top, mul_one]
      _ = ENNReal.ofReal ((C0⁻¹ + ε / Real.pi)⁻¹) :=
          (ENNReal.ofReal_inv_of_pos (by positivity)).symm
  have hCapE_le : Cap2Int E ≤ (C0⁻¹ + ε / Real.pi)⁻¹ := by
    change (sSup SE).toReal ≤ _
    calc (sSup SE).toReal
        ≤ (ENNReal.ofReal ((C0⁻¹ + ε / Real.pi)⁻¹)).toReal :=
          ENNReal.toReal_mono ENNReal.ofReal_ne_top hSE_le
      _ = (C0⁻¹ + ε / Real.pi)⁻¹ := ENNReal.toReal_ofReal (by positivity)
  have hdiff : C0 - (C0⁻¹ + ε / Real.pi)⁻¹ = C0 ^ 2 * ε / (Real.pi + C0 * ε) := by
    have hden1 : C0⁻¹ + ε / Real.pi ≠ 0 := by positivity
    have hden2 : Real.pi + C0 * ε ≠ 0 := by positivity
    field_simp [hC0_pos.ne', Real.pi_pos.ne', hden1, hden2]; ring
  have hden_le : Real.pi + C0 * ε ≤ Real.pi + C0 := by nlinarith
  have hstep : C0 ^ 2 / (Real.pi + C0) * ε ≤ C0 ^ 2 * ε / (Real.pi + C0 * ε) := by
    rw [div_mul_eq_mul_div]
    exact div_le_div_of_nonneg_left (by positivity) (by positivity) hden_le
  linarith

/-- Harmonic sum bound `∑_{j=0}^{M-1} 1/(j+1) ≤ 1 + log M` for `1 ≤ M`. -/
private lemma harmonic_sum_le_one_add_log {M : ℕ} (hM : 1 ≤ M) :
    ∑ j ∈ Finset.range M, ((j : ℝ) + 1)⁻¹ ≤ 1 + Real.log (M : ℝ) := by
  induction M with
  | zero => omega
  | succ m ih =>
    by_cases hm : m = 0
    · subst hm; simp
    · have hm1 : 1 ≤ m := Nat.one_le_iff_ne_zero.mpr hm
      rw [Finset.sum_range_succ]
      have hstep : ((m : ℝ) + 1)⁻¹ ≤ Real.log ((m : ℝ) + 1) - Real.log (m : ℝ) := by
        have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
        have h1 : Real.log ((m : ℝ) / ((m : ℝ) + 1)) ≤ (m : ℝ) / ((m : ℝ) + 1) - 1 :=
          Real.log_le_sub_one_of_pos (by positivity)
        rw [Real.log_div hm_pos.ne' (by positivity)] at h1
        have hsub : (m : ℝ) / ((m : ℝ) + 1) - 1 = -(((m : ℝ) + 1)⁻¹) := by
          field_simp [(by positivity : (m : ℝ) + 1 ≠ 0)]; ring
        linarith
      have hih := ih hm1
      push_cast
      linarith

/-- Upper bound `Cap3 fullCircle - Cap3 [ε, 2π - ε] ≤ C₃ ε^{3/2}` via uniform measure on `[ε, 2π
- ε]`. -/
private lemma Cap3_arc_deficit_upper {ε : ℝ} (hε0 : 0 < ε) (hε1 : ε < 1 / 2) :
    Cap3 fullCircle - Cap3 (Set.Icc ε (2 * Real.pi - ε)) ≤
      (20 / (Real.log 2 ^ 2 * (2 * Real.pi - 1) ^ 2)) * (ε * Real.sqrt ε) := by
  set E := Set.Icc ε (2 * Real.pi - ε)
  have hE_le : ε ≤ 2 * Real.pi - ε := by linarith [Real.pi_gt_three]
  have hE_sub : E ⊆ fullCircle := fun x hx => ⟨le_trans hε0.le hx.1, le_trans hx.2 (by linarith)⟩
  have hCap3_full : Cap3 fullCircle = (Real.log 2)⁻¹ :=
    capFromEnergy_fullCircle_eq (Real.log_pos (by norm_num))
      (fun μ hfin => by rw [energy3_eq_fourier μ, muModeSq_zero])
      (by simp [muModeSq_volume_fullCircle])
  let μ : Measure ℝ := volume.restrict E
  have hfinμ : IsFiniteMeasure μ := ⟨by
    rw [Measure.restrict_apply_univ, Real.volume_Icc]; exact ENNReal.ofReal_lt_top⟩
  have hsupp : μ Eᶜ = 0 := by
    rw [Measure.restrict_apply measurableSet_Icc.compl, Set.compl_inter_self, measure_empty]
  have hμE_val : μ E = ENNReal.ofReal (2 * Real.pi - 2 * ε) := by
    rw [Measure.restrict_apply measurableSet_Icc, Set.inter_self, Real.volume_Icc]
    congr 1; ring
  have hL_pos : 0 < 2 * Real.pi - 2 * ε := by linarith [Real.pi_gt_three]
  have hμE_pos : 0 < μ E := by rw [hμE_val]; exact ENNReal.ofReal_pos.mpr hL_pos
  have hμfc_eq : μ fullCircle = μ E := by
    rw [Measure.restrict_apply measurableSet_fullCircle, Set.inter_eq_right.mpr hE_sub,
      Measure.restrict_apply measurableSet_Icc, Set.inter_self]
  -- Exact Fourier moments of μ = volume.restrict E for k ≥ 1
  have hmode_eq : ∀ k : ℕ, muModeSq μ (k + 1) =
      4 * Real.sin (((k : ℝ) + 1) * ε) ^ 2 / ((k : ℝ) + 1) ^ 2 := by
    intro k
    have hk_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    have hcos : muCos μ (k + 1) = -2 * Real.sin (((k : ℝ) + 1) * ε) / ((k : ℝ) + 1) := by
      unfold muCos
      rw [Measure.restrict_restrict measurableSet_fullCircle, Set.inter_eq_right.mpr hE_sub,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hE_le]
      have hd : ∀ x ∈ Set.uIcc ε (2 * Real.pi - ε),
          HasDerivAt (fun t => Real.sin (((k + 1 : ℕ) : ℝ) * t) / ((k + 1 : ℕ) : ℝ))
            (Real.cos (((k + 1 : ℕ) : ℝ) * x)) x := by
        intro x _
        have h := ((Real.hasDerivAt_sin _).comp x
          ((hasDerivAt_id x).const_mul (((k + 1 : ℕ) : ℝ)))).div_const (((k + 1 : ℕ) : ℝ))
        exact h.congr_deriv (by simp [hk_pos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_cos.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have hsin_2pi : Real.sin (((k + 1 : ℕ) : ℝ) * (2 * Real.pi - ε)) =
          -Real.sin (((k : ℝ) + 1) * ε) := by
        have h1 : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi - ε) =
            ((2 * (k + 1) : ℕ) : ℝ) * Real.pi - ((k : ℝ) + 1) * ε := by push_cast; ring
        rw [h1, Real.sin_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; simp
      rw [hsin_2pi]; push_cast; ring
    have hsin : muSin μ (k + 1) = 0 := by
      unfold muSin
      rw [Measure.restrict_restrict measurableSet_fullCircle, Set.inter_eq_right.mpr hE_sub,
        MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hE_le]
      have hd : ∀ x ∈ Set.uIcc ε (2 * Real.pi - ε),
          HasDerivAt (fun t => -Real.cos (((k + 1 : ℕ) : ℝ) * t) / ((k + 1 : ℕ) : ℝ))
            (Real.sin (((k + 1 : ℕ) : ℝ) * x)) x := by
        intro x _
        have h := (((Real.hasDerivAt_cos _).comp x
          ((hasDerivAt_id x).const_mul (((k + 1 : ℕ) : ℝ)))).neg).div_const (((k + 1 : ℕ) : ℝ))
        exact h.congr_deriv (by simp [hk_pos.ne'])
      rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).intervalIntegrable _ _)]
      have hcos_2pi : Real.cos (((k + 1 : ℕ) : ℝ) * (2 * Real.pi - ε)) =
          Real.cos (((k : ℝ) + 1) * ε) := by
        have h1 : ((k + 1 : ℕ) : ℝ) * (2 * Real.pi - ε) =
            ((2 * (k + 1) : ℕ) : ℝ) * Real.pi - ((k : ℝ) + 1) * ε := by push_cast; ring
        rw [h1, Real.cos_sub, Real.sin_nat_mul_pi, Real.cos_nat_mul_pi]; simp
      rw [hcos_2pi]; push_cast; ring
    unfold muModeSq
    rw [hcos, hsin]
    field_simp [hk_pos.ne']
    ring
  -- Bound ∑' k, muModeSq μ (k + 1) / (k + 1) ≤ 20 * (ε * √ε)
  have hsum_le : ∑' k : ℕ, ENNReal.ofReal (muModeSq μ (k + 1) / ((k : ℝ) + 1)) ≤
      ENNReal.ofReal (20 * (ε * Real.sqrt ε)) := by
    rw [ENNReal.tsum_eq_iSup_nat]
    refine iSup_le fun N => ?_
    have hfin_real : ∑ k ∈ Finset.range N, muModeSq μ (k + 1) / ((k : ℝ) + 1) ≤
        20 * (ε * Real.sqrt ε) := by
      set M : ℕ := ⌊ε⁻¹⌋₊
      have hM_ge2 : 2 ≤ M := by
        have : (2 : ℝ) < ε⁻¹ := by rw [lt_inv_comm₀ two_pos hε0]; linarith
        exact Nat.le_floor this.le
      have hM_le : (M : ℝ) ≤ ε⁻¹ := Nat.floor_le (inv_nonneg.mpr hε0.le)
      have hM_gt : ε⁻¹ < (M : ℝ) + 1 := Nat.lt_floor_add_one ε⁻¹
      have hM_ge_half : (1 / 2 : ℝ) * ε⁻¹ ≤ (M : ℝ) := by
        have hM1 : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast (by omega : 1 ≤ M)
        linarith
      -- Split range N into k < M and M ≤ k < N
      have hsplit_sum : ∑ k ∈ Finset.range N, muModeSq μ (k + 1) / ((k : ℝ) + 1) ≤
          (∑ k ∈ Finset.range M, 4 * ε ^ 2 * ((k : ℝ) + 1)⁻¹) +
          (∑ k ∈ Finset.Ico M (max M N),
            4 * ε * (((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹)) := by
        have hsub_range : Finset.range N ⊆ Finset.range M ∪ Finset.Ico M (max M N) := by
          intro k hk
          rw [Finset.mem_range] at hk
          rw [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]
          rcases lt_or_ge k M with hlt | hge
          · exact Or.inl hlt
          · exact Or.inr ⟨hge, lt_of_lt_of_le hk (le_max_right M N)⟩
        have hdisj : Disjoint (Finset.range M) (Finset.Ico M (max M N)) := by
          rw [Finset.disjoint_left]; intro k hk1 hk2
          rw [Finset.mem_range] at hk1; rw [Finset.mem_Ico] at hk2; omega
        calc ∑ k ∈ Finset.range N, muModeSq μ (k + 1) / ((k : ℝ) + 1)
            ≤ ∑ k ∈ Finset.range M ∪ Finset.Ico M (max M N),
                muModeSq μ (k + 1) / ((k : ℝ) + 1) :=
              Finset.sum_le_sum_of_subset_of_nonneg hsub_range
                (fun k _ _ => div_nonneg (muModeSq_nonneg μ _) (by positivity))
          _ = (∑ k ∈ Finset.range M, muModeSq μ (k + 1) / ((k : ℝ) + 1)) +
              (∑ k ∈ Finset.Ico M (max M N), muModeSq μ (k + 1) / ((k : ℝ) + 1)) :=
              Finset.sum_union hdisj
          _ ≤ (∑ k ∈ Finset.range M, 4 * ε ^ 2 * ((k : ℝ) + 1)⁻¹) +
              (∑ k ∈ Finset.Ico M (max M N), 4 * ε * (((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹)) := by
              refine add_le_add (Finset.sum_le_sum fun k _ => ?_) (Finset.sum_le_sum fun k hk => ?_)
              · rw [hmode_eq k]
                have hsin : Real.sin (((k : ℝ) + 1) * ε) ^ 2 ≤ (((k : ℝ) + 1) * ε) ^ 2 := by
                  rw [← sq_abs (Real.sin _), ← sq_abs (((k : ℝ) + 1) * ε)]
                  exact pow_le_pow_left₀ (abs_nonneg _) Real.abs_sin_le_abs 2
                have hpos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
                calc 4 * Real.sin (((k : ℝ) + 1) * ε) ^ 2 / ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1)
                    ≤ 4 * (((k : ℝ) + 1) * ε) ^ 2 / ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1) := by
                      gcongr
                  _ = 4 * ε ^ 2 * ((k : ℝ) + 1)⁻¹ := by field_simp [hpos.ne']
              · rw [Finset.mem_Ico] at hk
                rw [hmode_eq k]
                have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr (by omega)
                have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by positivity
                have hinv_lt : ((k : ℝ) + 1)⁻¹ ≤ ε := by
                  have hge : ε⁻¹ ≤ (k : ℝ) + 1 := le_trans hM_gt.le (by exact_mod_cast
                    (by omega : M + 1 ≤ k + 1))
                  rw [inv_le_comm₀ hk1_pos hε0]; exact hge
                have hsin1 : Real.sin (((k : ℝ) + 1) * ε) ^ 2 ≤ 1 := by
                  rw [← sq_abs]; exact pow_le_one₀ (abs_nonneg _) (Real.abs_sin_le_one _)
                have htel : ((k : ℝ) + 1)⁻¹ ^ 2 ≤ ((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹ := by
                  have hsub : ((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹ = ((k : ℝ) * ((k : ℝ) + 1))⁻¹ := by
                    field_simp [hk_pos.ne', hk1_pos.ne']; ring
                  rw [hsub, inv_pow]
                  exact inv_anti₀ (mul_pos hk_pos hk1_pos) (by nlinarith)
                calc 4 * Real.sin (((k : ℝ) + 1) * ε) ^ 2 / ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1)
                    ≤ 4 * 1 / ((k : ℝ) + 1) ^ 2 / ((k : ℝ) + 1) := by gcongr
                  _ = 4 * ((k : ℝ) + 1)⁻¹ * ((k : ℝ) + 1)⁻¹ ^ 2 := by
                      field_simp [hk1_pos.ne']
                  _ ≤ 4 * ε * (((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹) := by
                      refine mul_le_mul (mul_le_mul_of_nonneg_left hinv_lt (by norm_num)) htel
                        (by positivity) (by positivity)
      have hpart1 : ∑ k ∈ Finset.range M, 4 * ε ^ 2 * ((k : ℝ) + 1)⁻¹ ≤
          4 * ε ^ 2 * (1 + Real.log ε⁻¹) := by
        rw [← Finset.mul_sum]
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        have h1 := harmonic_sum_le_one_add_log (by omega : 1 ≤ M)
        have hlog := Real.log_le_log (Nat.cast_pos.mpr (by omega)) hM_le
        linarith
      have hpart2 : ∑ k ∈ Finset.Ico M (max M N),
          4 * ε * (((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹) ≤ 8 * ε ^ 2 := by
        rw [← Finset.mul_sum]
        have htel_sum : ∑ k ∈ Finset.Ico M (max M N), (((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹) =
            ((M : ℝ))⁻¹ - ((max M N : ℕ) : ℝ)⁻¹ := by
          have hind : ∀ d : ℕ, ∑ k ∈ Finset.Ico M (M + d), (((k : ℝ))⁻¹ - ((k : ℝ) + 1)⁻¹) =
              ((M : ℝ))⁻¹ - (((M + d : ℕ) : ℝ))⁻¹ := by
            intro d
            induction d with
            | zero => simp
            | succ d ih =>
              rw [show M + (d + 1) = (M + d) + 1 by omega,
                Finset.sum_Ico_succ_top (by omega), ih]
              push_cast; ring
          have hd := hind (max M N - M)
          rwa [Nat.add_sub_cancel' (le_max_left M N)] at hd
        rw [htel_sum]
        have hM_inv : ((M : ℝ))⁻¹ ≤ 2 * ε := by
          have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr (by omega)
          rw [inv_le_iff_one_le_mul₀ hM_pos]
          have := mul_le_mul_of_nonneg_left hM_ge_half (by positivity : (0 : ℝ) ≤ 2 * ε)
          have hcancel : 2 * ε * (1 / 2 * ε⁻¹) = 1 := by field_simp [hε0.ne']
          linarith
        have hsub_le : ((M : ℝ))⁻¹ - ((max M N : ℕ) : ℝ)⁻¹ ≤ 2 * ε := by
          linarith [inv_nonneg.mpr (Nat.cast_nonneg (α := ℝ) (max M N))]
        nlinarith
      have hlog_sqrt : Real.log ε⁻¹ ≤ 2 / Real.sqrt ε := by
        have hsq_pos : 0 < (Real.sqrt ε)⁻¹ := inv_pos.mpr (Real.sqrt_pos.mpr hε0)
        have h1 : Real.log ((Real.sqrt ε)⁻¹) ≤ (Real.sqrt ε)⁻¹ - 1 :=
          Real.log_le_sub_one_of_pos hsq_pos
        have h2 : ε⁻¹ = ((Real.sqrt ε)⁻¹) ^ 2 := by
          rw [inv_pow, Real.sq_sqrt hε0.le]
        rw [h2, Real.log_pow, div_eq_mul_inv]
        push_cast
        linarith
      have hsqrt_le : Real.sqrt ε ≤ 1 := by
        calc Real.sqrt ε ≤ Real.sqrt 1 := Real.sqrt_le_sqrt (by linarith)
          _ = 1 := Real.sqrt_one
      have hfinal : 4 * ε ^ 2 * (1 + Real.log ε⁻¹) + 8 * ε ^ 2 ≤ 20 * (ε * Real.sqrt ε) := by
        have h1 : ε ^ 2 * Real.log ε⁻¹ ≤ 2 * (ε * Real.sqrt ε) := by
          have hmul := mul_le_mul_of_nonneg_left hlog_sqrt (sq_nonneg ε)
          have hrw : ε ^ 2 * (2 / Real.sqrt ε) = 2 * (ε * Real.sqrt ε) := by
            have hsq := Real.sq_sqrt hε0.le
            have hne : Real.sqrt ε ≠ 0 := (Real.sqrt_pos.mpr hε0).ne'
            field_simp [hne]; nlinarith
          linarith
        have h2 : ε ^ 2 ≤ ε * Real.sqrt ε := by
          have : ε ≤ Real.sqrt ε := by
            have hsq := Real.sq_sqrt hε0.le
            nlinarith [Real.sqrt_nonneg ε]
          nlinarith
        linarith
      linarith
    have hsum_ofReal : ∑ k ∈ Finset.range N, ENNReal.ofReal (muModeSq μ (k + 1) / ((k : ℝ) + 1)) =
        ENNReal.ofReal (∑ k ∈ Finset.range N, muModeSq μ (k + 1) / ((k : ℝ) + 1)) :=
      (ENNReal.ofReal_sum_of_nonneg fun k _ => div_nonneg (muModeSq_nonneg μ _)
        (by positivity)).symm
    rw [hsum_ofReal]
    exact ENNReal.ofReal_le_ofReal hfin_real
  -- Conclude Cap3 E ≥ (log 2 + 20 ε √ε / (2π - 2ε)^2)⁻¹
  have he3_le : energy3 μ ≤
      ENNReal.ofReal (Real.log 2 * (2 * Real.pi - 2 * ε) ^ 2 + 20 * (ε * Real.sqrt ε)) := by
    rw [energy3_eq_fourier μ, muModeSq_zero, hμfc_eq, hμE_val,
      ENNReal.toReal_ofReal hL_pos.le,
      ENNReal.ofReal_add (by positivity) (by positivity)]
    exact add_le_add le_rfl hsum_le
  have hCap3_ge : (Real.log 2 + 20 * (ε * Real.sqrt ε) / (2 * Real.pi - 2 * ε) ^ 2)⁻¹ ≤
      Cap3 E := by
    have hS3_ne_top : sSup {v : ℝ≥0∞ | ∃ ν : Measure ℝ, IsFiniteMeasure ν ∧ ν Eᶜ = 0 ∧ 0 < ν E ∧
        v = (ν E) ^ 2 / energy3 ν} ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.log 2)⁻¹) ENNReal.ofReal_ne_top
        (sSup_le ?_)
      rintro v ⟨ν, hfinν, hsuppν, hposν, rfl⟩
      have hν_eq : ν E = ν fullCircle := measure_eq_fullCircle_of_subset hE_sub hsuppν
      rw [hν_eq, energy3_eq_fourier ν, muModeSq_zero]
      have hfin_ν : ν fullCircle ≠ ⊤ := measure_ne_top ν fullCircle
      have hν_pos : 0 < (ν fullCircle).toReal := ENNReal.toReal_pos (hν_eq ▸ hposν).ne' hfin_ν
      have hsq_eq : (ν fullCircle) ^ 2 = ENNReal.ofReal ((ν fullCircle).toReal ^ 2) := by
        rw [ENNReal.ofReal_pow hν_pos.le, ENNReal.ofReal_toReal hfin_ν]
      calc (ν fullCircle) ^ 2 /
            (ENNReal.ofReal (Real.log 2 * (ν fullCircle).toReal ^ 2) + _)
          ≤ (ν fullCircle) ^ 2 / ENNReal.ofReal (Real.log 2 * (ν fullCircle).toReal ^ 2) :=
            ENNReal.div_le_div_left le_self_add _
        _ = ENNReal.ofReal (Real.log 2)⁻¹ := by
            rw [hsq_eq, ← ENNReal.ofReal_div_of_pos
              (mul_pos (Real.log_pos (by norm_num)) (sq_pos_of_pos hν_pos))]
            congr 1; have hne : (ν fullCircle).toReal ^ 2 ≠ 0 := (sq_pos_of_pos hν_pos).ne'
            field_simp
    have hval_le : ENNReal.ofReal ((Real.log 2 + 20 * (ε * Real.sqrt ε) / (2 *
      Real.pi - 2 * ε) ^ 2)⁻¹) ≤
        (μ E) ^ 2 / energy3 μ := by
      calc ENNReal.ofReal ((Real.log 2 + 20 * (ε * Real.sqrt ε) / (2 * Real.pi - 2 * ε) ^ 2)⁻¹)
          = ENNReal.ofReal ((2 * Real.pi - 2 * ε) ^ 2) /
              ENNReal.ofReal (Real.log 2 * (2 * Real.pi - 2 * ε) ^ 2 + 20 * (ε * Real.sqrt ε)) := by
            rw [← ENNReal.ofReal_div_of_pos (by positivity)]
            congr 1
            have hne1 : 2 * Real.pi - 2 * ε ≠ 0 := hL_pos.ne'
            have hne2 : Real.log 2 * (2 * Real.pi - 2 * ε) ^ 2 + 20 * (ε * Real.sqrt ε) ≠ 0 := by
              positivity
            have hne3 : Real.log 2 + 20 * (ε * Real.sqrt ε) / (2 * Real.pi - 2 * ε) ^ 2 ≠ 0 := by
              positivity
            have hne1' : Real.pi - ε ≠ 0 := by linarith
            rw [inv_eq_one_div, div_eq_div_iff hne3 hne2]
            field_simp [hne1, hne1']
        _ = (μ E) ^ 2 /
              ENNReal.ofReal (Real.log 2 * (2 * Real.pi - 2 * ε) ^ 2 + 20 * (ε * Real.sqrt ε)) := by
            rw [hμE_val, ENNReal.ofReal_pow hL_pos.le]
        _ ≤ (μ E) ^ 2 / energy3 μ := ENNReal.div_le_div_left he3_le _
    unfold Cap3 capFromEnergy
    have h1 := ENNReal.toReal_mono hS3_ne_top
      (le_trans hval_le (le_sSup ⟨μ, hfinμ, hsupp, hμE_pos, rfl⟩))
    rwa [ENNReal.toReal_ofReal (by positivity)] at h1
  rw [hCap3_full]
  set δ := 20 * (ε * Real.sqrt ε) / (2 * Real.pi - 2 * ε) ^ 2
  have hδ_nn : 0 ≤ δ := by positivity
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hsub : (Real.log 2)⁻¹ - (Real.log 2 + δ)⁻¹ ≤ δ / Real.log 2 ^ 2 := by
    have h1 : (Real.log 2)⁻¹ - (Real.log 2 + δ)⁻¹ = δ / (Real.log 2 * (Real.log 2 + δ)) := by
      field_simp [hlog2.ne', (by linarith : Real.log 2 + δ ≠ 0)]; ring
    rw [h1]
    exact div_le_div_of_nonneg_left hδ_nn (sq_pos_of_pos hlog2) (by nlinarith)
  have hL_ge : 2 * Real.pi - 1 ≤ 2 * Real.pi - 2 * ε := by linarith
  have hL_ge_pos : 0 < 2 * Real.pi - 1 := by linarith [Real.pi_gt_three]
  have hδ_le : δ ≤ 20 * (ε * Real.sqrt ε) / (2 * Real.pi - 1) ^ 2 :=
    div_le_div_of_nonneg_left (by positivity) (sq_pos_of_pos hL_ge_pos)
      (pow_le_pow_left₀ hL_ge_pos.le hL_ge 2)
  have hfin : δ / Real.log 2 ^ 2 ≤
      (20 / (Real.log 2 ^ 2 * (2 * Real.pi - 1) ^ 2)) * (ε * Real.sqrt ε) := by
    calc δ / Real.log 2 ^ 2
        ≤ (20 * (ε * Real.sqrt ε) / (2 * Real.pi - 1) ^ 2) / Real.log 2 ^ 2 :=
          div_le_div_of_nonneg_right hδ_le (sq_nonneg _)
      _ = (20 / (Real.log 2 ^ 2 * (2 * Real.pi - 1) ^ 2)) * (ε * Real.sqrt ε) := by
          field_simp [hlog2.ne', hL_ge_pos.ne']
  linarith

/-! ## Section 4: Exact Fourier-energy identity `Cap1 E = capFromEnergy energy1 E` -/

/-- Hyperbolic cotangent factor `(1 + 4^{-k}) / (1 - 4^{-k}) = coth(k log 2)`. -/
private noncomputable def cothK (k : ℕ) : ℝ :=
  (1 + (1 / 4 : ℝ) ^ k) / (1 - (1 / 4 : ℝ) ^ k)

/-- Exact Fourier energy functional corresponding to the Dirichlet condenser capacity `Cap1`. -/
private noncomputable def energy1 (μ : Measure ℝ) : ℝ≥0∞ :=
  ENNReal.ofReal ((Real.log 2 / (2 * Real.pi)) * muModeSq μ 0) +
    ∑' k : ℕ, ENNReal.ofReal
      ((Real.pi * ((k : ℝ) + 1) * cothK (k + 1))⁻¹ * muModeSq μ (k + 1))

private lemma cothK_bounds (k : ℕ) (hk : 1 ≤ k) :
    1 ≤ cothK k ∧ cothK k ≤ 5 / 3 := by
  unfold cothK
  have hpow_pos : (0 : ℝ) < (1 / 4 : ℝ) ^ k := by positivity
  have hpow_le : (1 / 4 : ℝ) ^ k ≤ 1 / 4 := by
    calc (1 / 4 : ℝ) ^ k ≤ (1 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hk
      _ = 1 / 4 := pow_one _
  have hden : 0 < 1 - (1 / 4 : ℝ) ^ k := by linarith
  constructor
  · rw [one_le_div hden]; linarith
  · rw [div_le_iff₀ hden]; linarith

private lemma cothK_pos (k : ℕ) (hk : 1 ≤ k) : 0 < cothK k :=
  lt_of_lt_of_le zero_lt_one (cothK_bounds k hk).1

private lemma energy1_coeff_bounds (k : ℕ) (hk : 1 ≤ k) :
    3 / (5 * Real.pi) / (k : ℝ) ≤ (Real.pi * (k : ℝ) * cothK k)⁻¹ ∧
    (Real.pi * (k : ℝ) * cothK k)⁻¹ ≤ Real.pi⁻¹ / (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := Nat.cast_pos.mpr hk
  rcases cothK_bounds k hk with ⟨hl, hu⟩
  constructor
  · have h1 : Real.pi * (k : ℝ) * cothK k ≤ (5 / 3 : ℝ) * Real.pi * (k : ℝ) := by
      have := mul_le_mul_of_nonneg_left hu (by positivity : (0 : ℝ) ≤ Real.pi * (k : ℝ))
      linarith
    calc 3 / (5 * Real.pi) / (k : ℝ)
        = ((5 / 3 : ℝ) * Real.pi * (k : ℝ))⁻¹ := by
          have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
          field_simp [hk_pos.ne']
      _ ≤ (Real.pi * (k : ℝ) * cothK k)⁻¹ :=
          inv_anti₀ (mul_pos (mul_pos Real.pi_pos hk_pos) (cothK_pos k hk)) h1
  · have h1 : Real.pi * (k : ℝ) ≤ Real.pi * (k : ℝ) * cothK k := by
      have := mul_le_mul_of_nonneg_left hl (by positivity : (0 : ℝ) ≤ Real.pi * (k : ℝ))
      linarith
    calc (Real.pi * (k : ℝ) * cothK k)⁻¹
        ≤ (Real.pi * (k : ℝ))⁻¹ := inv_anti₀ (mul_pos Real.pi_pos hk_pos) h1
      _ = Real.pi⁻¹ / (k : ℝ) := by
          rw [mul_inv, div_eq_mul_inv]

private lemma gradSq_nonneg (u : ℝ × ℝ → ℝ) (p : ℝ × ℝ) : 0 ≤ gradSq u p := by
  unfold gradSq; positivity

private lemma gradSq_eq_of_hasFDerivAt {u : ℝ × ℝ → ℝ} {L : ℝ × ℝ →L[ℝ] ℝ} {p : ℝ × ℝ}
    (hfd : HasFDerivAt u L p) :
    gradSq u p = (L (1, 0)) ^ 2 + (L (0, 1)) ^ 2 := by
  have hx : deriv (fun x => u (x, p.2)) p.1 = L (1, 0) :=
    (hfd.comp_hasDerivAt p.1 ((hasDerivAt_id p.1).prodMk (hasDerivAt_const p.1 p.2))).deriv
  have hy : deriv (fun y => u (p.1, y)) p.2 = L (0, 1) :=
    (hfd.comp_hasDerivAt p.2 ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))).deriv
  unfold gradSq; rw [hx, hy]

private lemma isOpen_openAnnulus : IsOpen openAnnulus := by
  unfold openAnnulus
  have hc : Continuous (fun p : ℝ × ℝ => p.1 ^ 2 + p.2 ^ 2) :=
    (continuous_fst.pow 2).add (continuous_snd.pow 2)
  exact (isOpen_lt continuous_const hc).inter (isOpen_lt hc continuous_const)

private lemma isOpen_openDisc (r : ℝ) : IsOpen (openDisc r) := by
  unfold openDisc
  exact isOpen_lt ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

private lemma isClosed_closedDisc (r : ℝ) : IsClosed (closedDisc r) := by
  unfold closedDisc
  exact isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const

private lemma isCompact_closedDisc (r : ℝ) : IsCompact (closedDisc r) := by
  have hsub : closedDisc r ⊆ Metric.closedBall (0 : ℝ × ℝ) |r| := by
    intro p hp
    simp only [closedDisc, Set.mem_ofPred_eq] at hp
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
      Real.norm_eq_abs, Real.norm_eq_abs]
    have h1 : p.1 ^ 2 ≤ |r| ^ 2 := by rw [sq_abs]; nlinarith [hp, sq_nonneg p.2]
    have h2 : p.2 ^ 2 ≤ |r| ^ 2 := by rw [sq_abs]; nlinarith [hp, sq_nonneg p.1]
    exact ⟨abs_le_of_sq_le_sq h1 (abs_nonneg r), abs_le_of_sq_le_sq h2 (abs_nonneg r)⟩
  exact (isCompact_closedBall (0 : ℝ × ℝ) |r|).of_isClosed_subset (isClosed_closedDisc r) hsub

private lemma volume_circle_zero {r : ℝ} (hr : 0 < r) :
    volume {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = r ^ 2} = 0 := by
  set C : Set (ℝ × ℝ) := {p | p.1 ^ 2 + p.2 ^ 2 = r ^ 2}
  have hC_meas : MeasurableSet C :=
    measurableSet_eq_fun ((continuous_fst.pow 2).add (continuous_snd.pow 2)).measurable
      measurable_const
  have h1 : volume C = ∫⁻ p, C.indicator (fun _ => (1 : ℝ≥0∞)) p := by
    rw [lintegral_indicator hC_meas, setLIntegral_const, one_mul]
  rw [h1, ← lintegral_comp_polarCoord_symm]
  have hzero : ∀ p ∈ polarCoord.target,
      ENNReal.ofReal p.1 • C.indicator (fun _ => (1 : ℝ≥0∞)) (polarCoord.symm p) =
        ({r} ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ => ENNReal.ofReal q.1) p := by
    intro p hp
    rw [polarCoord_target] at hp
    rw [polarCoord_symm_apply]
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq p.2; nlinarith
    have hmem : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ C ↔ p.1 = r := by
      simp only [C, Set.mem_ofPred_eq, hsq]
      constructor
      · intro heq
        have hp1 : 0 < p.1 := hp.1
        nlinarith [hp1, hr, sq_nonneg (p.1 - r)]
      · intro heq; rw [heq]
    by_cases hpr : p.1 = r
    · rw [Set.indicator_of_mem (hmem.mpr hpr),
        Set.indicator_of_mem (Set.mem_prod.mpr ⟨hpr, hp.2⟩)]
      simp [smul_eq_mul]
    · rw [Set.indicator_of_notMem (mt hmem.mp hpr),
        Set.indicator_of_notMem (fun h => hpr h.1)]
      simp
  rw [setLIntegral_congr_fun
    (by rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo)
    hzero]
  have hmeas_prod : MeasurableSet (({r} : Set ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) :=
    (measurableSet_singleton r).prod measurableSet_Ioo
  rw [lintegral_indicator hmeas_prod]
  have hvol_zero : (volume.restrict polarCoord.target) ({r} ×ˢ Set.Ioo (-Real.pi) Real.pi) = 0 := by
    have hle : (volume.restrict polarCoord.target) ({r} ×ˢ Set.Ioo (-Real.pi) Real.pi) ≤
        volume ({r} ×ˢ Set.Ioo (-Real.pi) Real.pi) := Measure.restrict_le_self _
    have hv : volume (({r} : Set ℝ) ×ˢ Set.Ioo (-Real.pi) Real.pi) = 0 := by
      rw [Measure.volume_eq_prod, Measure.prod_prod, Real.volume_singleton, zero_mul]
    exact le_antisymm (hv ▸ hle) zero_le
  exact setLIntegral_measure_zero _ _ hvol_zero

private lemma openDisc_ae_eq_union :
    (openDisc 1 : Set (ℝ × ℝ)) =ᵐ[volume] (openDisc (1 / 2) ∪ openAnnulus : Set (ℝ × ℝ)) := by
  have hdiff : openDisc 1 \ (openDisc (1 / 2) ∪ openAnnulus) ⊆
      {p : ℝ × ℝ | p.1 ^ 2 + p.2 ^ 2 = (1 / 2 : ℝ) ^ 2} := by
    intro p ⟨hp1, hp2⟩
    simp only [openDisc, openAnnulus, Set.mem_union, Set.mem_ofPred_eq, not_or, not_lt,
      not_and] at hp1 hp2
    exact le_antisymm (le_of_not_gt fun hgt => by linarith [hp2.2 hgt, hp1]) hp2.1
  have hsub : openDisc (1 / 2) ∪ openAnnulus ⊆ openDisc 1 := by
    rintro p (hp | hp)
    · simp only [openDisc, Set.mem_ofPred_eq] at hp ⊢; linarith
    · simp only [openDisc, openAnnulus, Set.mem_ofPred_eq] at hp ⊢; linarith [hp.2]
  rw [MeasureTheory.ae_eq_set]
  refine ⟨measure_mono_null hdiff (volume_circle_zero (by norm_num : (0 : ℝ) < 1 / 2)), ?_⟩
  rw [Set.diff_eq_empty.mpr hsub, measure_empty]

private lemma integral_Ioo_neg_pi_pi_eq_fullCircle {g : ℝ → ℝ}
    (hper : Function.Periodic g (2 * Real.pi)) :
    ∫ θ in Set.Ioo (-Real.pi) Real.pi, g θ = ∫ θ in fullCircle, g θ := by
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by linarith [Real.pi_pos])]
  have hshift := hper.intervalIntegral_add_eq (-Real.pi) 0
  rw [show -Real.pi + 2 * Real.pi = Real.pi by ring, zero_add] at hshift
  rw [hshift, intervalIntegral.integral_of_le (by positivity),
    ← MeasureTheory.integral_Icc_eq_integral_Ioc]
  rfl

private lemma integral_annulus_polar_general {f : ℝ × ℝ → ℝ} {r1 r2 : ℝ}
    (hr1 : 0 < r1) (_hr12 : r1 < r2)
    (hf_cont : ContinuousOn f {p | r1 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ r2 ^ 2})
    {S : Set ℝ} (hS_meas : MeasurableSet S) (hS_sub : S ⊆ Set.Icc r1 r2) :
    ∫ p in {p : ℝ × ℝ | ∃ r ∈ S, p.1 ^ 2 + p.2 ^ 2 = r ^ 2}, f p =
      ∫ r in S, r * ∫ θ in fullCircle, f (r * Real.cos θ, r * Real.sin θ) := by
  set A : Set (ℝ × ℝ) := {p | ∃ r ∈ S, p.1 ^ 2 + p.2 ^ 2 = r ^ 2}
  have hA_eq : A = (fun p : ℝ × ℝ => Real.sqrt (p.1 ^ 2 + p.2 ^ 2)) ⁻¹' S := by
    ext p
    simp only [A, Set.mem_ofPred_eq, Set.mem_preimage]
    constructor
    · rintro ⟨r, hrS, hsq⟩
      have hr0 : 0 ≤ r := le_trans hr1.le (hS_sub hrS).1
      rw [hsq, Real.sqrt_sq hr0]; exact hrS
    · intro hs
      exact ⟨Real.sqrt (p.1 ^ 2 + p.2 ^ 2), hs, (Real.sq_sqrt (by positivity)).symm⟩
  have hA_meas : MeasurableSet A := by
    rw [hA_eq]
    exact hS_meas.preimage
      (Real.continuous_sqrt.comp ((continuous_fst.pow 2).add (continuous_snd.pow 2))).measurable
  rw [← integral_indicator hA_meas, ← integral_comp_polarCoord_symm]
  have hind : ∀ p ∈ polarCoord.target,
      p.1 • A.indicator f (polarCoord.symm p) =
        (S ×ˢ Set.Ioo (-Real.pi) Real.pi).indicator
          (fun q : ℝ × ℝ => q.1 * f (q.1 * Real.cos q.2, q.1 * Real.sin q.2)) p := by
    intro p hp
    rw [polarCoord_target] at hp
    rw [polarCoord_symm_apply, smul_eq_mul]
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq p.2; nlinarith
    have hmem : (p.1 * Real.cos p.2, p.1 * Real.sin p.2) ∈ A ↔ p.1 ∈ S := by
      rw [hA_eq, Set.mem_preimage, hsq, Real.sqrt_sq hp.1.le]
    by_cases hpS : p.1 ∈ S
    · rw [Set.indicator_of_mem (hmem.mpr hpS),
        Set.indicator_of_mem (Set.mem_prod.mpr ⟨hpS, hp.2⟩)]
    · rw [Set.indicator_of_notMem (mt hmem.mp hpS),
        Set.indicator_of_notMem (fun h => hpS h.1), mul_zero]
  have htarget_meas : MeasurableSet polarCoord.target := by
    rw [polarCoord_target]; exact measurableSet_Ioi.prod measurableSet_Ioo
  rw [setIntegral_congr_fun htarget_meas hind]
  have hprod_sub : S ×ˢ Set.Ioo (-Real.pi) Real.pi ⊆ polarCoord.target := by
    rw [polarCoord_target]
    intro p hp; exact ⟨lt_of_lt_of_le hr1 (hS_sub hp.1).1, hp.2⟩
  rw [setIntegral_indicator (hS_meas.prod measurableSet_Ioo),
    Set.inter_eq_right.mpr hprod_sub, Measure.volume_eq_prod, ← Measure.prod_restrict]
  have hint_prod : Integrable (fun q : ℝ × ℝ => q.1 * f (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
      ((volume.restrict S).prod (volume.restrict (Set.Ioo (-Real.pi) Real.pi))) := by
    rw [Measure.prod_restrict, ← Measure.volume_eq_prod]
    have hcont_box : ContinuousOn
        (fun q : ℝ × ℝ => q.1 * f (q.1 * Real.cos q.2, q.1 * Real.sin q.2))
        (Set.Icc r1 r2 ×ˢ Set.Icc (-Real.pi) Real.pi) := by
      refine continuous_fst.continuousOn.mul (hf_cont.comp ?_ fun q hq => ?_)
      · exact ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
          (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).continuousOn
      · have hsq : (q.1 * Real.cos q.2) ^ 2 + (q.1 * Real.sin q.2) ^ 2 = q.1 ^ 2 := by
          have hsc := Real.sin_sq_add_cos_sq q.2; nlinarith
        simp only [Set.mem_ofPred_eq, hsq]
        exact ⟨pow_le_pow_left₀ hr1.le hq.1.1 2,
          pow_le_pow_left₀ (le_trans hr1.le hq.1.1) hq.1.2 2⟩
    exact (hcont_box.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
      (Set.prod_mono hS_sub Set.Ioo_subset_Icc_self)
  rw [integral_prod _ hint_prod]
  refine setIntegral_congr_fun hS_meas fun r _ => ?_
  rw [integral_const_mul]
  congr 1
  refine integral_Ioo_neg_pi_pi_eq_fullCircle ?_
  intro θ; simp [Real.cos_add_two_pi, Real.sin_add_two_pi]

private lemma gradSq_polar {u : ℝ × ℝ → ℝ} (hu : ContDiffOn ℝ 1 u openAnnulus)
    {r : ℝ} (hr1 : 1 / 2 < r) (hr2 : r < 1) (θ : ℝ) :
    let L := fderiv ℝ u (r * Real.cos θ, r * Real.sin θ)
    HasDerivAt (fun ρ => u (ρ * Real.cos θ, ρ * Real.sin θ)) (L (Real.cos θ, Real.sin θ)) r ∧
    HasDerivAt (fun φ => u (r * Real.cos φ, r * Real.sin φ)) (L (-r * Real.sin θ, r *
      Real.cos θ)) θ ∧
    r * gradSq u (r * Real.cos θ, r * Real.sin θ) =
      r * (L (Real.cos θ, Real.sin θ)) ^ 2 + r⁻¹ * (L (-r * Real.sin θ, r * Real.cos θ)) ^ 2 := by
  intro L
  have hp_mem : (r * Real.cos θ, r * Real.sin θ) ∈ openAnnulus := by
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
    simp only [openAnnulus, Set.mem_ofPred_eq, hsq]
    exact ⟨by nlinarith, by nlinarith⟩
  have hfderiv : HasFDerivAt u L (r * Real.cos θ, r * Real.sin θ) :=
    ((hu.differentiableOn one_ne_zero).differentiableAt
      (isOpen_openAnnulus.mem_nhds hp_mem)).hasFDerivAt
  have hd_r : HasDerivAt (fun ρ => u (ρ * Real.cos θ, ρ * Real.sin θ))
      (L (Real.cos θ, Real.sin θ)) r := by
    have hpath : HasDerivAt (fun ρ : ℝ => (ρ * Real.cos θ, ρ * Real.sin θ))
        (Real.cos θ, Real.sin θ) r := by
      have h1 : HasDerivAt (fun ρ : ℝ => ρ * Real.cos θ) (Real.cos θ) r := by
        simpa using (hasDerivAt_id r).mul_const (Real.cos θ)
      have h2 : HasDerivAt (fun ρ : ℝ => ρ * Real.sin θ) (Real.sin θ) r := by
        simpa using (hasDerivAt_id r).mul_const (Real.sin θ)
      exact h1.prodMk h2
    exact hfderiv.comp_hasDerivAt r hpath
  have hd_th : HasDerivAt (fun φ => u (r * Real.cos φ, r * Real.sin φ))
      (L (-r * Real.sin θ, r * Real.cos θ)) θ := by
    have hpath : HasDerivAt (fun φ : ℝ => (r * Real.cos φ, r * Real.sin φ))
        (-r * Real.sin θ, r * Real.cos θ) θ := by
      have h1 : HasDerivAt (fun φ : ℝ => r * Real.cos φ) (-r * Real.sin θ) θ := by
        have := (Real.hasDerivAt_cos θ).const_mul r
        exact this.congr_deriv (by ring)
      have h2 : HasDerivAt (fun φ : ℝ => r * Real.sin φ) (r * Real.cos θ) θ :=
        (Real.hasDerivAt_sin θ).const_mul r
      exact h1.prodMk h2
    exact hfderiv.comp_hasDerivAt θ hpath
  have hd_x : deriv (fun x => u (x, r * Real.sin θ)) (r * Real.cos θ) = L (1, 0) :=
    (hfderiv.comp_hasDerivAt (r * Real.cos θ)
      ((hasDerivAt_id _).prodMk (hasDerivAt_const _ _))).deriv
  have hd_y : deriv (fun y => u (r * Real.cos θ, y)) (r * Real.sin θ) = L (0, 1) :=
    (hfderiv.comp_hasDerivAt (r * Real.sin θ)
      ((hasDerivAt_const _ _).prodMk (hasDerivAt_id _))).deriv
  have hLr : L (Real.cos θ, Real.sin θ) = Real.cos θ * L (1, 0) + Real.sin θ * L (0, 1) := by
    have hvec : (Real.cos θ, Real.sin θ) = Real.cos θ • ((1 : ℝ), (0 : ℝ)) +
        Real.sin θ • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  have hLth : L (-r * Real.sin θ, r * Real.cos θ) =
      -r * Real.sin θ * L (1, 0) + r * Real.cos θ * L (0, 1) := by
    have hvec : (-r * Real.sin θ, r * Real.cos θ) = (-r * Real.sin θ) • ((1 : ℝ), (0 : ℝ)) +
        (r * Real.cos θ) • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
    rw [hvec, map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  refine ⟨hd_r, hd_th, ?_⟩
  unfold gradSq
  rw [hd_x, hd_y, hLr, hLth]
  have hr0 : r ≠ 0 := by linarith
  have hsc := Real.sin_sq_add_cos_sq θ
  field_simp [hr0]
  nlinarith

/-- Finite Bessel's inequality for a continuous function on `[0, 2π]`. -/
private lemma bessel_fullCircle {f : ℝ → ℝ} (hf : ContinuousOn f fullCircle) (K : ℕ) :
    let a0 := (2 * Real.pi)⁻¹ * ∫ θ in fullCircle, f θ
    let ac := fun k : ℕ => Real.pi⁻¹ * ∫ θ in fullCircle, f θ * Real.cos ((k : ℝ) * θ)
    let as := fun k : ℕ => Real.pi⁻¹ * ∫ θ in fullCircle, f θ * Real.sin ((k : ℝ) * θ)
    2 * Real.pi * a0 ^ 2 + Real.pi * ∑ k ∈ Finset.range K, (ac (k + 1) ^ 2 + as (k + 1) ^ 2) ≤
      ∫ θ in fullCircle, f θ ^ 2 := by
  intro a0 ac as
  let P : ℝ → ℝ := fun θ =>
    a0 + ∑ k ∈ Finset.range K,
      (ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ) + as (k + 1) * Real.sin ((k + 1 : ℝ) * θ))
  have hP_cont : Continuous P :=
    continuous_const.add (continuous_finsetSum _ fun k _ =>
      (continuous_const.mul (Real.continuous_cos.comp (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))))
  have hP_sq : ∫ θ in fullCircle, P θ ^ 2 =
      2 * Real.pi * a0 ^ 2 + Real.pi * ∑ k ∈ Finset.range K, (ac (k + 1) ^ 2 + as (k + 1) ^ 2) :=
    integral_trigPoly_sq K a0 ac as
  have hfP : ∫ θ in fullCircle, f θ * P θ =
      2 * Real.pi * a0 ^ 2 + Real.pi * ∑ k ∈ Finset.range K, (ac (k + 1) ^ 2 + as (k + 1) ^ 2) := by
    have hsplit : (fun θ => f θ * P θ) = fun θ => f θ * a0 +
        ∑ k ∈ Finset.range K,
          (ac (k + 1) * (f θ * Real.cos ((k + 1 : ℝ) * θ)) +
           as (k + 1) * (f θ * Real.sin ((k + 1 : ℝ) * θ))) := by
      funext θ; dsimp only [P]; rw [mul_add, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun k _ => by ring
    rw [hsplit]
    have hi0 : IntegrableOn (fun θ => f θ * a0) fullCircle volume :=
      (hf.mul continuousOn_const).integrableOn_compact isCompact_fullCircle
    have hik : ∀ k ∈ Finset.range K, IntegrableOn (fun θ =>
        ac (k + 1) * (f θ * Real.cos ((k + 1 : ℝ) * θ)) +
        as (k + 1) * (f θ * Real.sin ((k + 1 : ℝ) * θ))) fullCircle volume := fun k _ =>
      ((continuousOn_const.mul (hf.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn)).add
        (continuousOn_const.mul (hf.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn))).integrableOn_compact
        isCompact_fullCircle
    have hiS : IntegrableOn (fun θ => ∑ k ∈ Finset.range K,
        (ac (k + 1) * (f θ * Real.cos ((k + 1 : ℝ) * θ)) +
         as (k + 1) * (f θ * Real.sin ((k + 1 : ℝ) * θ)))) fullCircle volume :=
      integrable_finsetSum _ hik
    rw [integral_add hi0 hiS, integral_mul_const, integral_finsetSum (f := fun k θ =>
        ac (k + 1) * (f θ * Real.cos ((k + 1 : ℝ) * θ)) +
        as (k + 1) * (f θ * Real.sin ((k + 1 : ℝ) * θ))) _ hik]
    have h0 : (∫ θ in fullCircle, f θ) * a0 = 2 * Real.pi * a0 ^ 2 := by
      have hpi : 2 * Real.pi ≠ 0 := by positivity
      dsimp only [a0]; field_simp [hpi]
    rw [h0, Finset.mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hi1 : IntegrableOn (fun θ => ac (k + 1) * (f θ * Real.cos ((k + 1 : ℝ) * θ)))
        fullCircle volume :=
      (continuousOn_const.mul (hf.mul (Real.continuous_cos.comp
        (continuous_const.mul continuous_id)).continuousOn)).integrableOn_compact
        isCompact_fullCircle
    have hi2 : IntegrableOn (fun θ => as (k + 1) * (f θ * Real.sin ((k + 1 : ℝ) * θ)))
        fullCircle volume :=
      (continuousOn_const.mul (hf.mul (Real.continuous_sin.comp
        (continuous_const.mul continuous_id)).continuousOn)).integrableOn_compact
        isCompact_fullCircle
    rw [integral_add hi1 hi2, integral_const_mul, integral_const_mul]
    have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
    dsimp only [ac, as]; push_cast; field_simp [hpi]
  have hnn : 0 ≤ ∫ θ in fullCircle, (f θ - P θ) ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hexp : (fun θ => (f θ - P θ) ^ 2) = fun θ => f θ ^ 2 - 2 * (f θ * P θ) + P θ ^ 2 := by
    funext θ; ring
  rw [hexp] at hnn
  have hi_f2 : IntegrableOn (fun θ => f θ ^ 2) fullCircle volume :=
    (hf.pow 2).integrableOn_compact isCompact_fullCircle
  have hi_2fP : IntegrableOn (fun θ => 2 * (f θ * P θ)) fullCircle volume :=
    (continuousOn_const.mul (hf.mul hP_cont.continuousOn)).integrableOn_compact isCompact_fullCircle
  have hi_P2 : IntegrableOn (fun θ => P θ ^ 2) fullCircle volume :=
    (hP_cont.pow 2).continuousOn.integrableOn_compact isCompact_fullCircle
  have hi_sub : IntegrableOn (fun θ => f θ ^ 2 - 2 * (f θ * P θ)) fullCircle volume :=
    hi_f2.sub hi_2fP
  rw [integral_add hi_sub hi_P2, integral_sub hi_f2 hi_2fP,
    integral_const_mul, hfP, hP_sq] at hnn
  linarith

/-- 1D radial harmonic lower bound for mode `k = 0` on `[r1, r2]`. -/
private lemma radial_energy_k0_lower {r1 r2 : ℝ} (hr1 : 0 < r1) (hr12 : r1 < r2)
    {f f' : ℝ → ℝ} (hf : ∀ r ∈ Set.Icc r1 r2, HasDerivAt f (f' r) r)
    (hf' : ContinuousOn f' (Set.Icc r1 r2)) :
    (f r2 - f r1) ^ 2 / Real.log (r2 / r1) ≤ ∫ r in Set.Icc r1 r2, r * f' r ^ 2 := by
  have hlog_pos : 0 < Real.log (r2 / r1) := Real.log_pos ((one_lt_div hr1).mpr hr12)
  set c : ℝ := (f r2 - f r1) / Real.log (r2 / r1)
  have hnn : 0 ≤ ∫ r in Set.Icc r1 r2, r * (f' r - c / r) ^ 2 := by
    refine setIntegral_nonneg measurableSet_Icc fun r hr =>
      mul_nonneg (le_trans hr1.le hr.1) (sq_nonneg _)
  have hexp : ∀ r ∈ Set.Icc r1 r2, r * (f' r - c / r) ^ 2 =
      r * f' r ^ 2 - 2 * c * f' r + c ^ 2 * r⁻¹ := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le hr1 hr.1).ne'
    field_simp [hr0]; ring
  rw [setIntegral_congr_fun measurableSet_Icc hexp] at hnn
  have hcont_inv : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc r1 r2) :=
    ContinuousOn.inv₀ continuousOn_id fun r hr => (lt_of_lt_of_le hr1 hr.1).ne'
  have hi1 : IntegrableOn (fun r => r * f' r ^ 2) (Set.Icc r1 r2) volume :=
    (continuousOn_id.mul (hf'.pow 2)).integrableOn_compact isCompact_Icc
  have hi2 : IntegrableOn (fun r => 2 * c * f' r) (Set.Icc r1 r2) volume :=
    (continuousOn_const.mul hf').integrableOn_compact isCompact_Icc
  have hi3 : IntegrableOn (fun r => c ^ 2 * r⁻¹) (Set.Icc r1 r2) volume :=
    (continuousOn_const.mul hcont_inv).integrableOn_compact isCompact_Icc
  have hi12 : IntegrableOn (fun r => r * f' r ^ 2 - 2 * c * f' r) (Set.Icc r1 r2) volume :=
    hi1.sub hi2
  rw [integral_add hi12 hi3, integral_sub hi1 hi2,
    integral_const_mul, integral_const_mul] at hnn
  have hftc_f : ∫ r in Set.Icc r1 r2, f' r = f r2 - f r1 := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr12.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hf r (Set.uIcc_of_le hr12.le ▸ hr))
      (hf'.intervalIntegrable_of_Icc hr12.le)
  have hftc_inv : ∫ r in Set.Icc r1 r2, r⁻¹ = Real.log (r2 / r1) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr12.le]
    have hd : ∀ r ∈ Set.uIcc r1 r2, HasDerivAt Real.log r⁻¹ r := fun r hr =>
      Real.hasDerivAt_log (lt_of_lt_of_le hr1 (Set.uIcc_of_le hr12.le ▸ hr).1).ne'
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      (hcont_inv.intervalIntegrable_of_Icc hr12.le),
      ← Real.log_div (lt_trans hr1 hr12).ne' hr1.ne']
  rw [hftc_f, hftc_inv] at hnn
  have hval : 2 * c * (f r2 - f r1) - c ^ 2 * Real.log (r2 / r1) =
      (f r2 - f r1) ^ 2 / Real.log (r2 / r1) := by
    simp only [c]; field_simp [hlog_pos.ne']; ring
  linarith

/-- 1D radial harmonic lower bound for mode `k ≥ 1` on `[r1, r2]`. -/
private lemma radial_energy_pos_lower (k : ℕ) (hk : 1 ≤ k) {r1 r2 : ℝ}
    (hr1 : 0 < r1) (hr12 : r1 < r2) {f f' : ℝ → ℝ}
    (hf : ∀ r ∈ Set.Icc r1 r2, HasDerivAt f (f' r) r)
    (hf' : ContinuousOn f' (Set.Icc r1 r2)) :
    (k : ℝ) * (((r2 / r1) ^ k + (r1 / r2) ^ k) * (f r2 ^ 2 + f r1 ^ 2) - 4 * f r1 * f r2) /
        ((r2 / r1) ^ k - (r1 / r2) ^ k) ≤
      ∫ r in Set.Icc r1 r2, (r * f' r ^ 2 + (k : ℝ) ^ 2 * r⁻¹ * f r ^ 2) := by
  have hr2 : 0 < r2 := lt_trans hr1 hr12
  have hratio_gt : 1 < r2 / r1 := (one_lt_div hr1).mpr hr12
  have hratio_lt : r1 / r2 < 1 := (div_lt_one hr2).mpr hr12
  set D : ℝ := (r2 / r1) ^ k - (r1 / r2) ^ k
  have hD_pos : 0 < D := by
    have h1 : 1 < (r2 / r1) ^ k := one_lt_pow₀ hratio_gt (by omega)
    have h2 : (r1 / r2) ^ k < 1 := pow_lt_one₀ (by positivity) hratio_lt (by omega)
    linarith
  set c1 : ℝ := (f r2 * (r1 ^ k)⁻¹ - f r1 * (r2 ^ k)⁻¹) / D
  set c2 : ℝ := (f r1 * r2 ^ k - f r2 * r1 ^ k) / D
  let h : ℝ → ℝ := fun r => c1 * r ^ k + c2 * (r ^ k)⁻¹
  let h' : ℝ → ℝ := fun r => (k : ℝ) * (c1 * r ^ k - c2 * (r ^ k)⁻¹) * r⁻¹
  have hh_deriv : ∀ r ∈ Set.Icc r1 r2, HasDerivAt h (h' r) r := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le hr1 hr.1).ne'
    have hpk_ne : r ^ k ≠ 0 := pow_ne_zero k hr0
    have hd1 : HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * r ^ k * r⁻¹) r := by
      have hd := hasDerivAt_pow k r
      refine hd.congr_deriv ?_
      have hpow : r ^ k * r⁻¹ = r ^ (k - 1) := by
        cases k with
        | zero => omega
        | succ m => simp [pow_succ, mul_assoc, mul_inv_cancel₀ hr0]
      rw [mul_assoc, hpow]
    have hd2 : HasDerivAt (fun x : ℝ => (x ^ k)⁻¹) (-(k : ℝ) * (r ^ k)⁻¹ * r⁻¹) r := by
      have hd := hd1.inv hpk_ne
      refine hd.congr_deriv ?_
      field_simp [hpk_ne, hr0]
    have hd := (hd1.const_mul c1).add (hd2.const_mul c2)
    exact hd.congr_deriv (by simp only [h']; ring)
  have hrh'_deriv : ∀ r ∈ Set.Icc r1 r2,
      HasDerivAt (fun x => x * h' x) ((k : ℝ) ^ 2 * r⁻¹ * h r) r := by
    intro r hr
    have hr0 : r ≠ 0 := (lt_of_lt_of_le hr1 hr.1).ne'
    have hpk_ne : r ^ k ≠ 0 := pow_ne_zero k hr0
    have hev : (fun x => x * h' x) =ᶠ[𝓝 r] fun x => (k : ℝ) * (c1 * x ^ k - c2 * (x ^ k)⁻¹) := by
      filter_upwards [eventually_ne_nhds hr0] with x hx
      simp only [h']; field_simp [hx]
    have hd1 : HasDerivAt (fun x : ℝ => x ^ k) ((k : ℝ) * r ^ k * r⁻¹) r := by
      have hd := hasDerivAt_pow k r
      refine hd.congr_deriv ?_
      cases k with
      | zero => omega
      | succ m => simp [pow_succ, mul_assoc, mul_inv_cancel₀ hr0]
    have hd2 : HasDerivAt (fun x : ℝ => (x ^ k)⁻¹) (-(k : ℝ) * (r ^ k)⁻¹ * r⁻¹) r := by
      have hd := hd1.inv hpk_ne
      refine hd.congr_deriv ?_
      field_simp [hpk_ne, hr0]
    have hd := ((hd1.const_mul c1).sub (hd2.const_mul c2)).const_mul (k : ℝ)
    exact (hd.congr_of_eventuallyEq hev).congr_deriv (by simp only [h]; ring)
  have hcross_deriv : ∀ r ∈ Set.Icc r1 r2,
      HasDerivAt (fun x => x * h' x * (2 * f x - h x))
        (2 * (r * h' r * f' r + (k : ℝ) ^ 2 * r⁻¹ * h r * f r) -
          (r * h' r ^ 2 + (k : ℝ) ^ 2 * r⁻¹ * h r ^ 2)) r := by
    intro r hr
    have hd := (hrh'_deriv r hr).mul (((hf r hr).const_mul 2).sub (hh_deriv r hr))
    exact hd.congr_deriv (by simp only [Pi.sub_apply]; ring)
  have hf_cont : ContinuousOn f (Set.Icc r1 r2) :=
    fun r hr => (hf r hr).continuousAt.continuousWithinAt
  have hh_cont : ContinuousOn h (Set.Icc r1 r2) :=
    fun r hr => (hh_deriv r hr).continuousAt.continuousWithinAt
  have hh'_cont : ContinuousOn h' (Set.Icc r1 r2) := by
    refine ContinuousOn.mul (continuousOn_const.mul ?_)
      (ContinuousOn.inv₀ continuousOn_id fun r hr => (lt_of_lt_of_le hr1 hr.1).ne')
    refine (continuousOn_const.mul (continuous_id.pow k).continuousOn).sub
      (continuousOn_const.mul (ContinuousOn.inv₀ (continuous_id.pow k).continuousOn
        fun r hr => pow_ne_zero k (lt_of_lt_of_le hr1 hr.1).ne'))
  have hinv_cont : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc r1 r2) :=
    ContinuousOn.inv₀ continuousOn_id fun r hr => (lt_of_lt_of_le hr1 hr.1).ne'
  have hnn : 0 ≤ ∫ r in Set.Icc r1 r2,
      (r * (f' r - h' r) ^ 2 + (k : ℝ) ^ 2 * r⁻¹ * (f r - h r) ^ 2) :=
    setIntegral_nonneg measurableSet_Icc fun r hr =>
      add_nonneg (mul_nonneg (le_trans hr1.le hr.1) (sq_nonneg _))
        (mul_nonneg (mul_nonneg (sq_nonneg _) (inv_nonneg.mpr (le_trans hr1.le hr.1)))
          (sq_nonneg _))
  have hexp : ∀ r, r * (f' r - h' r) ^ 2 + (k : ℝ) ^ 2 * r⁻¹ * (f r - h r) ^ 2 =
      (r * f' r ^ 2 + (k : ℝ) ^ 2 * r⁻¹ * f r ^ 2) -
      (2 * (r * h' r * f' r + (k : ℝ) ^ 2 * r⁻¹ * h r * f r) -
        (r * h' r ^ 2 + (k : ℝ) ^ 2 * r⁻¹ * h r ^ 2)) := fun r => by ring
  simp_rw [hexp] at hnn
  have hi_main : IntegrableOn (fun r => r * f' r ^ 2 + (k : ℝ) ^ 2 * r⁻¹ * f r ^ 2)
      (Set.Icc r1 r2) volume :=
    ((continuousOn_id.mul (hf'.pow 2)).add
      ((continuousOn_const.mul hinv_cont).mul (hf_cont.pow 2))).integrableOn_compact isCompact_Icc
  have hcont_sub : ContinuousOn (fun r =>
      2 * (r * h' r * f' r + (k : ℝ) ^ 2 * r⁻¹ * h r * f r) -
        (r * h' r ^ 2 + (k : ℝ) ^ 2 * r⁻¹ * h r ^ 2)) (Set.Icc r1 r2) :=
    (continuousOn_const.mul (((continuousOn_id.mul hh'_cont).mul hf').add
      (((continuousOn_const.mul hinv_cont).mul hh_cont).mul hf_cont))).sub
      ((continuousOn_id.mul (hh'_cont.pow 2)).add
        ((continuousOn_const.mul hinv_cont).mul (hh_cont.pow 2)))
  rw [integral_sub hi_main (hcont_sub.integrableOn_compact isCompact_Icc)] at hnn
  have hftc : ∫ r in Set.Icc r1 r2,
      (2 * (r * h' r * f' r + (k : ℝ) ^ 2 * r⁻¹ * h r * f r) -
        (r * h' r ^ 2 + (k : ℝ) ^ 2 * r⁻¹ * h r ^ 2)) =
      r2 * h' r2 * (2 * f r2 - h r2) - r1 * h' r1 * (2 * f r1 - h r1) := by
    rw [MeasureTheory.integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hr12.le]
    exact intervalIntegral.integral_eq_sub_of_hasDerivAt
      (fun r hr => hcross_deriv r (Set.uIcc_of_le hr12.le ▸ hr))
      (hcont_sub.intervalIntegrable_of_Icc hr12.le)
  rw [hftc] at hnn
  have hr1k : r1 ^ k ≠ 0 := pow_ne_zero k hr1.ne'
  have hr2k : r2 ^ k ≠ 0 := pow_ne_zero k hr2.ne'
  have hD_rw : D = r2 ^ k / r1 ^ k - r1 ^ k / r2 ^ k := by simp only [D, div_pow]
  have hD2_ne : (r2 ^ k) ^ 2 - (r1 ^ k) ^ 2 ≠ 0 := by
    have hlt : r1 ^ k < r2 ^ k := pow_lt_pow_left₀ hr12 hr1.le (by omega)
    nlinarith [pow_pos hr1 k]
  have hh_r1 : h r1 = f r1 := by
    simp only [h, c1, c2, hD_rw]
    field_simp [hr1k, hr2k, hD2_ne]; ring
  have hh_r2 : h r2 = f r2 := by
    simp only [h, c1, c2, hD_rw]
    field_simp [hr1k, hr2k, hD2_ne]; ring
  have hbdry : r2 * h' r2 * (2 * f r2 - h r2) - r1 * h' r1 * (2 * f r1 - h r1) =
      (k : ℝ) * (((r2 / r1) ^ k + (r1 / r2) ^ k) * (f r2 ^ 2 + f r1 ^ 2) - 4 * f r1 *
        f r2) / D := by
    rw [hh_r1, hh_r2]
    simp only [h', c1, c2, hD_rw, div_pow]
    field_simp [hr1.ne', hr2.ne', hr1k, hr2k, hD2_ne]; ring
  rw [hbdry] at hnn
  linarith

/-- Continuity of parameter-dependent integrals over `[0, 2π]` via uniform continuity. -/
private lemma continuousOn_setIntegral_fullCircle {S : Set ℝ} {F : ℝ → ℝ → ℝ}
    (hS : IsCompact S) (hF : ContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (S ×ˢ fullCircle)) :
    ContinuousOn (fun r => ∫ θ in fullCircle, F r θ) S := by
  have := isFiniteMeasure_volume_fullCircle
  have hunif : UniformContinuousOn (fun p : ℝ × ℝ => F p.1 p.2) (S ×ˢ fullCircle) :=
    (hS.prod isCompact_fullCircle).uniformContinuousOn_of_continuous hF
  intro r hr
  rw [ContinuousWithinAt, Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  have hε' : 0 < ε / (2 * Real.pi + 1) := by positivity
  rw [Metric.uniformContinuousOn_iff] at hunif
  obtain ⟨δ, hδ, hclose⟩ := hunif (ε / (2 * Real.pi + 1)) hε'
  refine ⟨δ, hδ, fun ρ hρ hdist => ?_⟩
  rw [Real.dist_eq]
  have hi_ρ : IntegrableOn (fun θ => F ρ θ) fullCircle volume :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun θ hθ => ⟨hρ, hθ⟩).integrableOn_compact isCompact_fullCircle
  have hi_r : IntegrableOn (fun θ => F r θ) fullCircle volume :=
    (hF.comp (continuous_const.prodMk continuous_id).continuousOn
      fun θ hθ => ⟨hr, hθ⟩).integrableOn_compact isCompact_fullCircle
  rw [← integral_sub hi_ρ hi_r]
  have hbound : |(∫ θ in fullCircle, (F ρ θ - F r θ))| ≤
      (2 * Real.pi) * (ε / (2 * Real.pi + 1)) := by
    calc |∫ θ in fullCircle, (F ρ θ - F r θ)|
        ≤ ∫ θ in fullCircle, |F ρ θ - F r θ| := by
          simpa [Real.norm_eq_abs] using norm_integral_le_integral_norm (fun θ => F ρ θ - F r θ)
      _ ≤ ∫ _ in fullCircle, (ε / (2 * Real.pi + 1)) := by
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _) (integrable_const _) ?_
          filter_upwards [ae_restrict_mem measurableSet_fullCircle] with θ hθ
          have hd : dist (ρ, θ) (r, θ) < δ := by
            rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg]; exact hdist
          have hc := hclose (ρ, θ) ⟨hρ, hθ⟩ (r, θ) ⟨hr, hθ⟩ hd
          rw [Real.dist_eq] at hc; exact hc.le
      _ = (2 * Real.pi) * (ε / (2 * Real.pi + 1)) := by
          rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
            volume_fullCircle, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
  have hlt : (2 * Real.pi) * (ε / (2 * Real.pi + 1)) < ε := by
    rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]
  exact lt_of_le_of_lt hbound hlt

/-- Dirichlet energy lower bound in terms of boundary Fourier modes of an admissible `u`. -/
private lemma dirichlet_energy_ge_fourier {E : Set ℝ} {u : ℝ × ℝ → ℝ}
    (hu : IsAdmissibleCap1 E u) (K : ℕ) :
    let g : ℝ → ℝ := fun θ => u (Real.cos θ, Real.sin θ)
    let a0 := (2 * Real.pi)⁻¹ * ∫ θ in fullCircle, g θ
    let ac := fun k : ℕ => Real.pi⁻¹ * ∫ θ in fullCircle, g θ * Real.cos ((k : ℝ) * θ)
    let as := fun k : ℕ => Real.pi⁻¹ * ∫ θ in fullCircle, g θ * Real.sin ((k : ℝ) * θ)
    (2 * Real.pi / Real.log 2) * a0 ^ 2 +
      ∑ k ∈ Finset.range K,
        Real.pi * ((k : ℝ) + 1) * cothK (k + 1) * (ac (k + 1) ^ 2 + as (k + 1) ^ 2) ≤
      ∫ p in openDisc 1, gradSq u p := by
  intro g a0 ac as
  rcases hu with ⟨hu_cont, hu_c1, hu_int, hu_zero, _⟩
  have hfderiv_cont : ContinuousOn (fderiv ℝ u) openAnnulus :=
    hu_c1.continuousOn_fderiv_of_isOpen isOpen_openAnnulus le_rfl
  let a0r : ℝ → ℝ := fun r => (2 * Real.pi)⁻¹ * ∫ θ in fullCircle, u (r * Real.cos θ,
    r * Real.sin θ)
  let acr : ℕ → ℝ → ℝ := fun k r =>
    Real.pi⁻¹ * ∫ θ in fullCircle, u (r * Real.cos θ, r * Real.sin θ) * Real.cos ((k : ℝ) * θ)
  let asr : ℕ → ℝ → ℝ := fun k r =>
    Real.pi⁻¹ * ∫ θ in fullCircle, u (r * Real.cos θ, r * Real.sin θ) * Real.sin ((k : ℝ) * θ)
  let ur : ℝ → ℝ → ℝ := fun r θ =>
    fderiv ℝ u (r * Real.cos θ, r * Real.sin θ) (Real.cos θ, Real.sin θ)
  let uth : ℝ → ℝ → ℝ := fun r θ =>
    fderiv ℝ u (r * Real.cos θ, r * Real.sin θ) (-r * Real.sin θ, r * Real.cos θ)
  have hpol_mem : ∀ {r : ℝ} (θ : ℝ), 1 / 2 < r → r < 1 →
      (r * Real.cos θ, r * Real.sin θ) ∈ openAnnulus := by
    intro r θ hr1 hr2
    have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
    simp only [openAnnulus, Set.mem_ofPred_eq, hsq]
    exact ⟨by nlinarith, by nlinarith⟩
  have hur_cont : ContinuousOn (fun p : ℝ × ℝ => ur p.1 p.2)
      (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ u (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
        (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Set.univ) :=
      hfderiv_cont.comp
        ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
          (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).continuousOn
        fun p hp => hpol_mem p.2 hp.1.1 hp.1.2
    exact ContinuousOn.clm_apply h1
      ((Real.continuous_cos.comp continuous_snd).prodMk
        (Real.continuous_sin.comp continuous_snd)).continuousOn
  have huth_cont : ContinuousOn (fun p : ℝ × ℝ => uth p.1 p.2)
      (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Set.univ) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => fderiv ℝ u (p.1 * Real.cos p.2, p.1 * Real.sin p.2))
        (Set.Ioo (1 / 2 : ℝ) 1 ×ˢ Set.univ) :=
      hfderiv_cont.comp
        ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
          (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).continuousOn
        fun p hp => hpol_mem p.2 hp.1.1 hp.1.2
    exact ContinuousOn.clm_apply h1
      (((continuous_fst.neg).mul (Real.continuous_sin.comp continuous_snd)).prodMk
        (continuous_fst.mul (Real.continuous_cos.comp continuous_snd))).continuousOn
  have hdiff_mode : ∀ (w : ℝ → ℝ) (hw : Continuous w) {r : ℝ} (hr1 : 1 / 2 < r) (hr2 : r < 1),
      HasDerivAt (fun ρ => ∫ θ in fullCircle, u (ρ * Real.cos θ, ρ * Real.sin θ) * w θ)
        (∫ θ in fullCircle, ur r θ * w θ) r := by
    intro w hw r hr1 hr2
    have := isFiniteMeasure_volume_fullCircle
    set δ : ℝ := min (r - 1 / 2) (1 - r) / 2
    have hδ : 0 < δ := by simp only [δ]; positivity
    have hbox_sub : Set.Icc (r - δ) (r + δ) ⊆ Set.Ioo (1 / 2 : ℝ) 1 := fun ρ hρ =>
      ⟨by simp only [δ] at hρ; linarith [hρ.1, min_le_left (r - 1 / 2) (1 - r)],
       by simp only [δ] at hρ; linarith [hρ.2, min_le_right (r - 1 / 2) (1 - r)]⟩
    have hcomp_box : IsCompact (Set.Icc (r - δ) (r + δ) ×ˢ fullCircle) :=
      isCompact_Icc.prod isCompact_fullCircle
    have hcont_prod : ContinuousOn (fun p : ℝ × ℝ => ‖ur p.1 p.2 * w p.2‖)
        (Set.Icc (r - δ) (r + δ) ×ˢ fullCircle) :=
      ((hur_cont.mono (Set.prod_mono hbox_sub (Set.subset_univ _))).mul
        (hw.comp continuous_snd).continuousOn).norm
    obtain ⟨B, hB⟩ := hcomp_box.exists_bound_of_continuousOn hcont_prod
    have hs_mem : Set.Ioo (r - δ) (r + δ) ∈ 𝓝 r := Ioo_mem_nhds (by linarith) (by linarith)
    have hres := hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (μ := volume.restrict fullCircle)
      (F := fun ρ θ => u (ρ * Real.cos θ, ρ * Real.sin θ) * w θ)
      (F' := fun ρ θ => ur ρ θ * w θ)
      (bound := fun _ => B) (s := Set.Ioo (r - δ) (r + δ)) hs_mem
      (by
        filter_upwards [hs_mem] with ρ hρ
        have hρ_mem := hbox_sub ⟨hρ.1.le, hρ.2.le⟩
        have hc : ContinuousOn (fun θ => u (ρ * Real.cos θ, ρ * Real.sin θ) * w θ) fullCircle := by
          refine (hu_cont.comp ((continuous_const.mul Real.continuous_cos).prodMk
            (continuous_const.mul Real.continuous_sin)).continuousOn fun θ _ => ?_).mul
            hw.continuousOn
          have hsq : (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 = ρ ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
          change (ρ * Real.cos θ) ^ 2 + (ρ * Real.sin θ) ^ 2 ≤ 1 ^ 2
          rw [hsq]; nlinarith [hρ_mem.1, hρ_mem.2]
        exact (hc.integrableOn_compact isCompact_fullCircle).aestronglyMeasurable)
      (by
        have hc : ContinuousOn (fun θ => u (r * Real.cos θ, r * Real.sin θ) * w θ) fullCircle := by
          refine (hu_cont.comp ((continuous_const.mul Real.continuous_cos).prodMk
            (continuous_const.mul Real.continuous_sin)).continuousOn fun θ _ => ?_).mul
            hw.continuousOn
          have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
          change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ 1 ^ 2
          rw [hsq]; nlinarith
        exact hc.integrableOn_compact isCompact_fullCircle)
      (by
        have hc : ContinuousOn (fun θ => ur r θ * w θ) fullCircle :=
          ((hur_cont.comp (continuous_const.prodMk continuous_id).continuousOn
            fun θ _ => ⟨⟨hr1, hr2⟩, trivial⟩).mul hw.continuousOn)
        exact (hc.integrableOn_compact isCompact_fullCircle).aestronglyMeasurable)
      (by
        filter_upwards [ae_restrict_mem measurableSet_fullCircle] with θ hθ
        intro ρ hρ
        have h1 := hB (ρ, θ) ⟨⟨hρ.1.le, hρ.2.le⟩, hθ⟩
        simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using h1)
      (integrable_const B)
      (by
        filter_upwards [ae_restrict_mem measurableSet_fullCircle] with θ _
        intro ρ hρ
        have hρ_mem := hbox_sub ⟨hρ.1.le, hρ.2.le⟩
        exact (gradSq_polar hu_c1 hρ_mem.1 hρ_mem.2 θ).1.mul_const (w θ))
    exact hres.2
  have hibp_cos : ∀ (k : ℕ) {r : ℝ} (hr1 : 1 / 2 < r) (hr2 : r < 1),
      Real.pi⁻¹ * ∫ θ in fullCircle, uth r θ * Real.cos ((k : ℝ) * θ) = (k : ℝ) * asr k r := by
    intro k r hr1 hr2
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun φ => u (r * Real.cos φ, r * Real.sin φ) * Real.cos ((k : ℝ) * φ))
          (uth r θ * Real.cos ((k : ℝ) * θ) -
            (k : ℝ) * (u (r * Real.cos θ, r * Real.sin θ) * Real.sin ((k : ℝ) * θ))) θ := by
      intro θ _
      have hd1 := (gradSq_polar hu_c1 hr1 hr2 θ).2.1
      have hd2 : HasDerivAt (fun φ => Real.cos ((k : ℝ) * φ)) (-Real.sin ((k : ℝ) *
        θ) * (k : ℝ)) θ :=
        (Real.hasDerivAt_cos _).comp θ (by simpa using (hasDerivAt_id θ).const_mul (k : ℝ))
      exact (hd1.mul hd2).congr_deriv (by ring)
    have hcont1 : ContinuousOn (fun θ => uth r θ * Real.cos ((k : ℝ) * θ)) fullCircle :=
      (huth_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ _ => ⟨⟨hr1, hr2⟩, trivial⟩).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn
    have hcont2 : ContinuousOn
        (fun θ => (k : ℝ) * (u (r * Real.cos θ, r * Real.sin θ) * Real.sin ((k : ℝ) * θ)))
        fullCircle :=
      continuousOn_const.mul ((hu_cont.comp ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin)).continuousOn fun θ _ => by
          have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
          change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ 1 ^ 2
          rw [hsq]; nlinarith).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont1.sub hcont2).intervalIntegrable_of_Icc (by positivity))
    have hcos_2pi : Real.cos ((k : ℝ) * (2 * Real.pi)) = 1 := by
      rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.cos_nat_mul_pi]; simp
    simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero,
      mul_zero, hcos_2pi, sub_self] at hftc
    rw [intervalIntegral.integral_of_le (by positivity),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      at hftc
    change ∫ θ in fullCircle, _ = 0 at hftc
    rw [integral_sub (hcont1.integrableOn_compact isCompact_fullCircle)
      (hcont2.integrableOn_compact isCompact_fullCircle), integral_const_mul] at hftc
    dsimp only [asr]
    have hlin : ∫ θ in fullCircle, uth r θ * Real.cos ((k : ℝ) * θ) =
        (k : ℝ) * ∫ θ in fullCircle, u (r * Real.cos θ, r * Real.sin θ) * Real.sin ((k : ℝ) *
          θ) := by
      linarith
    rw [hlin]; ring
  have hibp_sin : ∀ (k : ℕ) {r : ℝ} (hr1 : 1 / 2 < r) (hr2 : r < 1),
      Real.pi⁻¹ * ∫ θ in fullCircle, uth r θ * Real.sin ((k : ℝ) * θ) = -(k : ℝ) * acr k r := by
    intro k r hr1 hr2
    have hderiv : ∀ θ ∈ Set.uIcc (0 : ℝ) (2 * Real.pi),
        HasDerivAt (fun φ => u (r * Real.cos φ, r * Real.sin φ) * Real.sin ((k : ℝ) * φ))
          (uth r θ * Real.sin ((k : ℝ) * θ) +
            (k : ℝ) * (u (r * Real.cos θ, r * Real.sin θ) * Real.cos ((k : ℝ) * θ))) θ := by
      intro θ _
      have hd1 := (gradSq_polar hu_c1 hr1 hr2 θ).2.1
      have hd2 : HasDerivAt (fun φ => Real.sin ((k : ℝ) * φ)) (Real.cos ((k : ℝ) * θ) *
        (k : ℝ)) θ :=
        (Real.hasDerivAt_sin _).comp θ (by simpa using (hasDerivAt_id θ).const_mul (k : ℝ))
      exact (hd1.mul hd2).congr_deriv (by ring)
    have hcont1 : ContinuousOn (fun θ => uth r θ * Real.sin ((k : ℝ) * θ)) fullCircle :=
      (huth_cont.comp (continuous_const.prodMk continuous_id).continuousOn
        fun θ _ => ⟨⟨hr1, hr2⟩, trivial⟩).mul
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).continuousOn
    have hcont2 : ContinuousOn
        (fun θ => (k : ℝ) * (u (r * Real.cos θ, r * Real.sin θ) * Real.cos ((k : ℝ) * θ)))
        fullCircle :=
      continuousOn_const.mul ((hu_cont.comp ((continuous_const.mul Real.continuous_cos).prodMk
        (continuous_const.mul Real.continuous_sin)).continuousOn fun θ _ => by
          have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
          change (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 ≤ 1 ^ 2
          rw [hsq]; nlinarith).mul
        (Real.continuous_cos.comp (continuous_const.mul continuous_id)).continuousOn)
    have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((hcont1.add hcont2).intervalIntegrable_of_Icc (by positivity))
    have hsin_2pi : Real.sin ((k : ℝ) * (2 * Real.pi)) = 0 := by
      rw [show (k : ℝ) * (2 * Real.pi) = ((2 * k : ℕ) : ℝ) * Real.pi by push_cast; ring,
        Real.sin_nat_mul_pi]
    simp only [Real.cos_two_pi, Real.sin_two_pi, Real.cos_zero, Real.sin_zero,
      mul_zero, hsin_2pi, sub_self] at hftc
    rw [intervalIntegral.integral_of_le (by positivity),
      ← MeasureTheory.integral_Icc_eq_integral_Ioc]
      at hftc
    change ∫ θ in fullCircle, _ = 0 at hftc
    rw [integral_add (hcont1.integrableOn_compact isCompact_fullCircle)
      (hcont2.integrableOn_compact isCompact_fullCircle), integral_const_mul] at hftc
    dsimp only [acr]
    have hlin : ∫ θ in fullCircle, uth r θ * Real.sin ((k : ℝ) * θ) =
        -((k : ℝ) * ∫ θ in fullCircle, u (r * Real.cos θ, r * Real.sin θ) * Real.cos
          ((k : ℝ) * θ)) := by
      linarith
    rw [hlin]; ring
  have hsub_bound : ∀ {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ < 1 / 4),
      let r1 := 1 / 2 + δ
      let r2 := 1 - δ
      (2 * Real.pi) * ((a0r r2 - a0r r1) ^ 2 / Real.log (r2 / r1)) +
        ∑ k ∈ Finset.range K,
          Real.pi * (((k : ℝ) + 1) *
            (((r2 / r1) ^ (k + 1) + (r1 / r2) ^ (k + 1)) *
              (acr (k + 1) r2 ^ 2 + acr (k + 1) r1 ^ 2 +
               asr (k + 1) r2 ^ 2 + asr (k + 1) r1 ^ 2) -
             4 * (acr (k + 1) r1 * acr (k + 1) r2 + asr (k + 1) r1 * asr (k + 1) r2)) /
            ((r2 / r1) ^ (k + 1) - (r1 / r2) ^ (k + 1))) ≤
        ∫ p in openDisc 1, gradSq u p := by
    intro δ hδ0 hδ1 r1 r2
    have hr1_half : 1 / 2 < r1 := by simp only [r1]; linarith
    have hr1_pos : 0 < r1 := by linarith
    have hr12 : r1 < r2 := by simp only [r1, r2]; linarith
    have hr2_lt : r2 < 1 := by simp only [r2]; linarith
    set A : Set (ℝ × ℝ) := {p | r1 ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ r2 ^ 2}
    have hA_sub_ann : A ⊆ openAnnulus := fun p hp => ⟨by nlinarith [hp.1], by nlinarith [hp.2]⟩
    have hA_sub_disc : A ⊆ openDisc 1 := fun p hp => by
      simp only [openDisc, Set.mem_ofPred_eq]; nlinarith [hp.2]
    have hgrad_cont : ContinuousOn (gradSq u) A := by
      have heq : Set.EqOn (gradSq u)
          (fun p => (fderiv ℝ u p (1, 0)) ^ 2 + (fderiv ℝ u p (0, 1)) ^ 2) A := by
        intro p hp
        have hfd : HasFDerivAt u (fderiv ℝ u p) p :=
          ((hu_c1.differentiableOn one_ne_zero).differentiableAt
            (isOpen_openAnnulus.mem_nhds (hA_sub_ann hp))).hasFDerivAt
        exact gradSq_eq_of_hasFDerivAt hfd
      refine ContinuousOn.congr ?_ heq
      exact (((hfderiv_cont.mono hA_sub_ann).clm_apply continuousOn_const).pow 2).add
        (((hfderiv_cont.mono hA_sub_ann).clm_apply continuousOn_const).pow 2)
    have hA_eq_rad : A = {p : ℝ × ℝ | ∃ r ∈ Set.Icc r1 r2, p.1 ^ 2 + p.2 ^ 2 = r ^ 2} := by
      ext p; simp only [A, Set.mem_ofPred_eq, Set.mem_Icc]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨Real.sqrt (p.1 ^ 2 + p.2 ^ 2), ⟨?_, ?_⟩, (Real.sq_sqrt (by positivity)).symm⟩
        · calc r1 = Real.sqrt (r1 ^ 2) := (Real.sqrt_sq hr1_pos.le).symm
            _ ≤ Real.sqrt (p.1 ^ 2 + p.2 ^ 2) := Real.sqrt_le_sqrt h1
        · calc Real.sqrt (p.1 ^ 2 + p.2 ^ 2) ≤ Real.sqrt (r2 ^ 2) := Real.sqrt_le_sqrt h2
            _ = r2 := Real.sqrt_sq (lt_trans hr1_pos hr12).le
      · rintro ⟨r, ⟨h1, h2⟩, hsq⟩
        rw [hsq]
        exact ⟨pow_le_pow_left₀ hr1_pos.le h1 2, pow_le_pow_left₀ (le_trans hr1_pos.le h1) h2 2⟩
    have hpolar : ∫ p in A, gradSq u p =
        ∫ r in Set.Icc r1 r2, r * ∫ θ in fullCircle, gradSq u (r * Real.cos θ, r * Real.sin θ) := by
      rw [hA_eq_rad]
      exact integral_annulus_polar_general hr1_pos hr12 hgrad_cont measurableSet_Icc Set.Subset.rfl
    have hle_disc : ∫ p in A, gradSq u p ≤ ∫ p in openDisc 1, gradSq u p :=
      setIntegral_mono_set hu_int (ae_of_all _ fun p => gradSq_nonneg u p)
        (Eventually.of_forall hA_sub_disc)
    let a0' : ℝ → ℝ := fun r => (2 * Real.pi)⁻¹ * ∫ θ in fullCircle, ur r θ
    let ac' : ℕ → ℝ → ℝ := fun k r => Real.pi⁻¹ * ∫ θ in fullCircle, ur r θ * Real.cos ((k : ℝ) * θ)
    let as' : ℕ → ℝ → ℝ := fun k r => Real.pi⁻¹ * ∫ θ in fullCircle, ur r θ * Real.sin ((k : ℝ) * θ)
    have hsub_oo : Set.Icc r1 r2 ⊆ Set.Ioo (1 / 2 : ℝ) 1 := fun r hr =>
      ⟨lt_of_lt_of_le hr1_half hr.1, lt_of_le_of_lt hr.2 hr2_lt⟩
    have ha0'_cont : ContinuousOn a0' (Set.Icc r1 r2) :=
      continuousOn_const.mul (continuousOn_setIntegral_fullCircle isCompact_Icc
        (hur_cont.mono (Set.prod_mono hsub_oo (Set.subset_univ _))))
    have hac'_cont : ∀ k, ContinuousOn (ac' k) (Set.Icc r1 r2) := fun k =>
      continuousOn_const.mul (continuousOn_setIntegral_fullCircle isCompact_Icc
        ((hur_cont.mono (Set.prod_mono hsub_oo (Set.subset_univ _))).mul
          (Real.continuous_cos.comp (continuous_const.mul continuous_snd)).continuousOn))
    have has'_cont : ∀ k, ContinuousOn (as' k) (Set.Icc r1 r2) := fun k =>
      continuousOn_const.mul (continuousOn_setIntegral_fullCircle isCompact_Icc
        ((hur_cont.mono (Set.prod_mono hsub_oo (Set.subset_univ _))).mul
          (Real.continuous_sin.comp (continuous_const.mul continuous_snd)).continuousOn))
    have ha0_deriv : ∀ r ∈ Set.Icc r1 r2, HasDerivAt a0r (a0' r) r := by
      intro r hr
      have h := (hdiff_mode (fun _ => 1) continuous_const (hsub_oo hr).1 (hsub_oo hr).2).const_mul
        (2 * Real.pi)⁻¹
      simpa [a0r, a0'] using h
    have hac_deriv : ∀ k, ∀ r ∈ Set.Icc r1 r2, HasDerivAt (acr k) (ac' k r) r := fun k r hr =>
      (hdiff_mode (fun θ => Real.cos ((k : ℝ) * θ))
        (Real.continuous_cos.comp (continuous_const.mul continuous_id))
        (hsub_oo hr).1 (hsub_oo hr).2).const_mul Real.pi⁻¹
    have has_deriv : ∀ k, ∀ r ∈ Set.Icc r1 r2, HasDerivAt (asr k) (as' k r) r := fun k r hr =>
      (hdiff_mode (fun θ => Real.sin ((k : ℝ) * θ))
        (Real.continuous_sin.comp (continuous_const.mul continuous_id))
        (hsub_oo hr).1 (hsub_oo hr).2).const_mul Real.pi⁻¹
    -- Pointwise Bessel bound for each r ∈ [r1, r2]
    have hpt_bessel : ∀ r ∈ Set.Icc r1 r2,
        (2 * Real.pi) * (r * a0' r ^ 2) +
          ∑ k ∈ Finset.range K,
            Real.pi * ((r * ac' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * acr (k + 1) r ^ 2) +
              (r * as' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * asr (k + 1) r ^ 2)) ≤
          r * ∫ θ in fullCircle, gradSq u (r * Real.cos θ, r * Real.sin θ) := by
      intro r hr
      have hr_oo := hsub_oo hr
      have hr_pos : 0 < r := lt_of_lt_of_le hr1_pos hr.1
      have hcr : ContinuousOn (ur r) fullCircle :=
        hur_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun θ _ => ⟨hr_oo, trivial⟩
      have hcth : ContinuousOn (uth r) fullCircle :=
        huth_cont.comp (continuous_const.prodMk continuous_id).continuousOn
          fun θ _ => ⟨hr_oo, trivial⟩
      have hb_r := bessel_fullCircle hcr K
      have hb_th := bessel_fullCircle hcth K
      have hth_sum : Real.pi * ∑ k ∈ Finset.range K,
          (((k : ℝ) + 1) ^ 2 * acr (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * asr (k + 1) r ^ 2) ≤
          ∫ θ in fullCircle, uth r θ ^ 2 := by
        have h1 : Real.pi * ∑ k ∈ Finset.range K,
            ((Real.pi⁻¹ * ∫ θ in fullCircle, uth r θ * Real.cos (((k + 1 : ℕ) : ℝ) * θ)) ^ 2 +
             (Real.pi⁻¹ * ∫ θ in fullCircle, uth r θ * Real.sin (((k + 1 : ℕ) : ℝ) * θ)) ^ 2) ≤
            ∫ θ in fullCircle, uth r θ ^ 2 := by
          have h0 : 0 ≤ 2 * Real.pi * ((2 * Real.pi)⁻¹ * ∫ θ in fullCircle, uth r θ) ^ 2 := by
            positivity
          dsimp only at hb_th; push_cast at hb_th ⊢; linarith
        refine le_trans ?_ h1
        refine le_of_eq ?_
        congr 1; refine Finset.sum_congr rfl fun k _ => ?_
        rw [hibp_cos (k + 1) hr_oo.1 hr_oo.2, hibp_sin (k + 1) hr_oo.1 hr_oo.2]
        push_cast; ring
      have hsplit_int : r * ∫ θ in fullCircle, gradSq u (r * Real.cos θ, r * Real.sin θ) =
          r * (∫ θ in fullCircle, ur r θ ^ 2) + r⁻¹ * (∫ θ in fullCircle, uth r θ ^ 2) := by
        have hi_r : IntegrableOn (fun θ => r * ur r θ ^ 2) fullCircle volume :=
          (continuousOn_const.mul (hcr.pow 2)).integrableOn_compact isCompact_fullCircle
        have hi_th : IntegrableOn (fun θ => r⁻¹ * uth r θ ^ 2) fullCircle volume :=
          (continuousOn_const.mul (hcth.pow 2)).integrableOn_compact isCompact_fullCircle
        rw [← integral_const_mul, ← integral_const_mul, ← integral_const_mul,
          ← integral_add hi_r hi_th]
        refine setIntegral_congr_fun measurableSet_fullCircle fun θ _ => ?_
        exact (gradSq_polar hu_c1 hr_oo.1 hr_oo.2 θ).2.2
      rw [hsplit_int]
      have hmul_r := mul_le_mul_of_nonneg_left hb_r hr_pos.le
      have hmul_th := mul_le_mul_of_nonneg_left hth_sum (inv_nonneg.mpr hr_pos.le)
      have hcomb : (2 * Real.pi) * (r * a0' r ^ 2) +
          ∑ k ∈ Finset.range K,
            Real.pi * ((r * ac' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * acr (k + 1) r ^ 2) +
              (r * as' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * asr (k + 1) r ^ 2)) =
          r * (2 * Real.pi * a0' r ^ 2 +
            Real.pi * ∑ k ∈ Finset.range K, (ac' (k + 1) r ^ 2 + as' (k + 1) r ^ 2)) +
          r⁻¹ * (Real.pi * ∑ k ∈ Finset.range K,
            (((k : ℝ) + 1) ^ 2 * acr (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * asr (k + 1) r ^ 2)) := by
        rw [mul_add, ← mul_assoc r Real.pi, ← mul_assoc r⁻¹ Real.pi, Finset.mul_sum,
          Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
        congr 1
        · ring
        · refine Finset.sum_congr rfl fun k _ => by ring
      rw [hcomb]
      dsimp only [a0', ac', as'] at hmul_r ⊢
      push_cast at hmul_r ⊢
      linarith
    -- Integrate hpt_bessel over r ∈ [r1, r2] and apply 1D harmonic lower bounds
    have hcont_rhs : ContinuousOn
        (fun r => r * ∫ θ in fullCircle, gradSq u (r * Real.cos θ, r * Real.sin θ))
        (Set.Icc r1 r2) := by
      refine continuousOn_id.mul (continuousOn_setIntegral_fullCircle isCompact_Icc ?_)
      exact hgrad_cont.comp ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
        (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).continuousOn
        fun p hp => by
          have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
            have hsc := Real.sin_sq_add_cos_sq p.2; nlinarith
          simp only [A, Set.mem_ofPred_eq, hsq]
          exact ⟨pow_le_pow_left₀ hr1_pos.le hp.1.1 2,
            pow_le_pow_left₀ (le_trans hr1_pos.le hp.1.1) hp.1.2 2⟩
    have hinv_cont : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc r1 r2) :=
      ContinuousOn.inv₀ continuousOn_id fun r hr => (lt_of_lt_of_le hr1_pos hr.1).ne'
    have hac_cont : ∀ k, ContinuousOn (acr k) (Set.Icc r1 r2) :=
      fun k r hr => (hac_deriv k r hr).continuousAt.continuousWithinAt
    have has_cont : ∀ k, ContinuousOn (asr k) (Set.Icc r1 r2) :=
      fun k r hr => (has_deriv k r hr).continuousAt.continuousWithinAt
    have hi0 : IntegrableOn (fun r => (2 * Real.pi) * (r * a0' r ^ 2)) (Set.Icc r1 r2) volume :=
      (continuousOn_const.mul (continuousOn_id.mul (ha0'_cont.pow 2))).integrableOn_compact
        isCompact_Icc
    have hik : ∀ k ∈ Finset.range K, IntegrableOn (fun r =>
        Real.pi * ((r * ac' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * acr (k + 1) r ^ 2) +
          (r * as' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * asr (k + 1) r ^ 2)))
        (Set.Icc r1 r2) volume := fun k _ =>
      (continuousOn_const.mul (((continuousOn_id.mul ((hac'_cont _).pow 2)).add
        ((continuousOn_const.mul hinv_cont).mul ((hac_cont _).pow 2))).add
        ((continuousOn_id.mul ((has'_cont _).pow 2)).add
        ((continuousOn_const.mul hinv_cont).mul ((has_cont _).pow 2))))).integrableOn_compact
        isCompact_Icc
    have hi_sum : IntegrableOn (fun r => ∑ k ∈ Finset.range K,
        Real.pi * ((r * ac' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * acr (k + 1) r ^ 2) +
          (r * as' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * asr (k + 1) r ^ 2)))
        (Set.Icc r1 r2) volume := integrable_finsetSum _ hik
    have hint_le : (2 * Real.pi) * (∫ r in Set.Icc r1 r2, r * a0' r ^ 2) +
        ∑ k ∈ Finset.range K, Real.pi *
          ((∫ r in Set.Icc r1 r2, (r * ac' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ *
            acr (k + 1) r ^ 2)) +
           (∫ r in Set.Icc r1 r2, (r * as' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ *
             asr (k + 1) r ^ 2))) ≤
        ∫ p in openDisc 1, gradSq u p := by
      have hi_tot : IntegrableOn (fun r => (2 * Real.pi) * (r * a0' r ^ 2) +
          ∑ k ∈ Finset.range K,
            Real.pi * ((r * ac' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * acr (k + 1) r ^ 2) +
              (r * as' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * asr (k + 1) r ^ 2)))
          (Set.Icc r1 r2) volume := hi0.add hi_sum
      have h1 := setIntegral_mono_on hi_tot
        (hcont_rhs.integrableOn_compact isCompact_Icc) measurableSet_Icc hpt_bessel
      rw [integral_add hi0 hi_sum, integral_const_mul, integral_finsetSum (f := fun k r =>
        Real.pi * ((r * ac' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * acr (k + 1) r ^ 2) +
          (r * as' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * asr (k + 1) r ^ 2))) _ hik] at h1
      have h2 : ∑ k ∈ Finset.range K, ∫ r in Set.Icc r1 r2,
          Real.pi * ((r * ac' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * acr (k + 1) r ^ 2) +
            (r * as' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * asr (k + 1) r ^ 2)) =
          ∑ k ∈ Finset.range K, Real.pi *
            ((∫ r in Set.Icc r1 r2,
                (r * ac' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * acr (k + 1) r ^ 2)) +
             (∫ r in Set.Icc r1 r2,
                (r * as' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * asr (k + 1) r ^ 2))) := by
        refine Finset.sum_congr rfl fun k _ => ?_
        have hi_c : IntegrableOn
            (fun r => r * ac' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * acr (k + 1) r ^ 2)
            (Set.Icc r1 r2) volume :=
          ((continuousOn_id.mul ((hac'_cont _).pow 2)).add
            ((continuousOn_const.mul hinv_cont).mul ((hac_cont _).pow 2))).integrableOn_compact
            isCompact_Icc
        have hi_s : IntegrableOn
            (fun r => r * as' (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * asr (k + 1) r ^ 2)
            (Set.Icc r1 r2) volume :=
          ((continuousOn_id.mul ((has'_cont _).pow 2)).add
            ((continuousOn_const.mul hinv_cont).mul ((has_cont _).pow 2))).integrableOn_compact
            isCompact_Icc
        rw [integral_const_mul, integral_add hi_c hi_s]
      rw [h2] at h1
      exact le_trans h1 (hpolar ▸ hle_disc)
    refine le_trans ?_ hint_le
    refine add_le_add (mul_le_mul_of_nonneg_left
      (radial_energy_k0_lower hr1_pos hr12 ha0_deriv ha0'_cont) (by positivity)) ?_
    refine Finset.sum_le_sum fun k _ => ?_
    refine mul_le_mul_of_nonneg_left ?_ Real.pi_pos.le
    have hc_lo := radial_energy_pos_lower (k + 1) (Nat.succ_pos k) hr1_pos hr12
      (hac_deriv (k + 1)) (hac'_cont (k + 1))
    have hs_lo := radial_energy_pos_lower (k + 1) (Nat.succ_pos k) hr1_pos hr12
      (has_deriv (k + 1)) (has'_cont (k + 1))
    push_cast at hc_lo hs_lo
    have hsum_alg :
        ((k : ℝ) + 1) * (((r2 / r1) ^ (k + 1) + (r1 / r2) ^ (k + 1)) *
            (acr (k + 1) r2 ^ 2 + acr (k + 1) r1 ^ 2) - 4 * acr (k + 1) r1 * acr (k + 1) r2) /
          ((r2 / r1) ^ (k + 1) - (r1 / r2) ^ (k + 1)) +
        ((k : ℝ) + 1) * (((r2 / r1) ^ (k + 1) + (r1 / r2) ^ (k + 1)) *
            (asr (k + 1) r2 ^ 2 + asr (k + 1) r1 ^ 2) - 4 * asr (k + 1) r1 * asr (k + 1) r2) /
          ((r2 / r1) ^ (k + 1) - (r1 / r2) ^ (k + 1)) =
        ((k : ℝ) + 1) * (((r2 / r1) ^ (k + 1) + (r1 / r2) ^ (k + 1)) *
            (acr (k + 1) r2 ^ 2 + acr (k + 1) r1 ^ 2 + asr (k + 1) r2 ^ 2 + asr (k + 1) r1 ^ 2) -
          4 * (acr (k + 1) r1 * acr (k + 1) r2 + asr (k + 1) r1 * asr (k + 1) r2)) /
          ((r2 / r1) ^ (k + 1) - (r1 / r2) ^ (k + 1)) := by ring
    linarith
  -- Send δ_n = 1 / (8 * (n + 1)) → 0⁺ using continuity of a0r, acr, asr on [1/2, 1]
  have hmode_cont : ∀ (w : ℝ → ℝ) (hw : Continuous w),
      ContinuousOn (fun r => ∫ θ in fullCircle, u (r * Real.cos θ, r * Real.sin θ) * w θ)
        (Set.Icc (1 / 2 : ℝ) 1) := by
    intro w hw
    refine continuousOn_setIntegral_fullCircle isCompact_Icc ?_
    refine (hu_cont.comp ((continuous_fst.mul (Real.continuous_cos.comp continuous_snd)).prodMk
      (continuous_fst.mul (Real.continuous_sin.comp continuous_snd))).continuousOn
        fun p hp => ?_).mul
      (hw.comp continuous_snd).continuousOn
    have hsq : (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 = p.1 ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq p.2; nlinarith
    change (p.1 * Real.cos p.2) ^ 2 + (p.1 * Real.sin p.2) ^ 2 ≤ 1 ^ 2
    rw [hsq]; nlinarith [hp.1.1, hp.1.2]
  have ha0r_cont : ContinuousOn a0r (Set.Icc (1 / 2 : ℝ) 1) := by
    have h := (hmode_cont (fun _ => 1) continuous_const).const_mul (2 * Real.pi)⁻¹
    simpa [a0r] using h
  have hacr_cont : ∀ k, ContinuousOn (acr k) (Set.Icc (1 / 2 : ℝ) 1) := fun k =>
    (hmode_cont (fun θ => Real.cos ((k : ℝ) * θ))
      (Real.continuous_cos.comp (continuous_const.mul continuous_id))).const_mul Real.pi⁻¹
  have hasr_cont : ∀ k, ContinuousOn (asr k) (Set.Icc (1 / 2 : ℝ) 1) := fun k =>
    (hmode_cont (fun θ => Real.sin ((k : ℝ) * θ))
      (Real.continuous_sin.comp (continuous_const.mul continuous_id))).const_mul Real.pi⁻¹
  have hu_half : ∀ θ, u ((1 / 2 : ℝ) * Real.cos θ, (1 / 2 : ℝ) * Real.sin θ) = 0 := by
    intro θ
    refine hu_zero _ ?_
    have hsq : ((1 / 2 : ℝ) * Real.cos θ) ^ 2 + ((1 / 2 : ℝ) * Real.sin θ) ^ 2 =
      (1 / 2 : ℝ) ^ 2 := by
      have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
    simp only [closedDisc, Set.mem_ofPred_eq, hsq]; exact le_rfl
  have ha0_half : a0r (1 / 2) = 0 := by simp only [a0r, hu_half, integral_zero, mul_zero]
  have hac_half : ∀ k, acr k (1 / 2) = 0 := fun k => by
    simp only [acr, hu_half, zero_mul, integral_zero, mul_zero]
  have has_half : ∀ k, asr k (1 / 2) = 0 := fun k => by
    simp only [asr, hu_half, zero_mul, integral_zero, mul_zero]
  have ha0_one : a0r 1 = a0 := by simp [a0r, a0, g]
  have hac_one : ∀ k, acr k 1 = ac k := fun k => by simp [acr, ac, g]
  have has_one : ∀ k, asr k 1 = as k := fun k => by simp [asr, as, g]
  let δn : ℕ → ℝ := fun n => 1 / (8 * ((n : ℝ) + 1))
  have hδn_pos : ∀ n, 0 < δn n := fun n => by simp only [δn]; positivity
  have hδn_lt : ∀ n, δn n < 1 / 4 := fun n => by
    simp only [δn]
    have h8 : (8 : ℝ) ≤ 8 * ((n : ℝ) + 1) := by linarith [Nat.cast_nonneg (α := ℝ) n]
    calc 1 / (8 * ((n : ℝ) + 1)) ≤ 1 / 8 := one_div_le_one_div_of_le (by norm_num) h8
      _ < 1 / 4 := by norm_num
  have hδn_tend : Tendsto δn atTop (𝓝 (0 : ℝ)) := by
    have h : Tendsto (fun n : ℕ => (1 / 8 : ℝ) * (1 / ((n : ℝ) + 1))) atTop (𝓝 (0 : ℝ)) := by
      simpa using (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (1 / 8 : ℝ)
    exact h.congr fun n => by
      simp only [δn]
      have hn : (n : ℝ) + 1 ≠ 0 := by positivity
      field_simp [hn]
  let r1n : ℕ → ℝ := fun n => 1 / 2 + δn n
  let r2n : ℕ → ℝ := fun n => 1 - δn n
  have hr1n_tend : Tendsto r1n atTop (𝓝[Set.Icc (1 / 2 : ℝ) 1] (1 / 2)) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [r1n] using (tendsto_const_nhds (x := (1 / 2 : ℝ))).add hδn_tend)
      (Eventually.of_forall fun n => ⟨by simp only [r1n]; linarith [hδn_pos n],
        by simp only [r1n]; linarith [hδn_lt n]⟩)
  have hr2n_tend : Tendsto r2n atTop (𝓝[Set.Icc (1 / 2 : ℝ) 1] 1) :=
    tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (by simpa [r2n] using (tendsto_const_nhds (x := (1 : ℝ))).sub hδn_tend)
      (Eventually.of_forall fun n => ⟨by simp only [r2n]; linarith [hδn_lt n],
        by simp only [r2n]; linarith [hδn_pos n]⟩)
  have hr1n_tend' : Tendsto r1n atTop (𝓝 (1 / 2 : ℝ)) :=
    hr1n_tend.mono_right nhdsWithin_le_nhds
  have hr2n_tend' : Tendsto r2n atTop (𝓝 (1 : ℝ)) :=
    hr2n_tend.mono_right nhdsWithin_le_nhds
  have hrat_tend : Tendsto (fun n => r2n n / r1n n) atTop (𝓝 (2 : ℝ)) := by
    have h := hr2n_tend'.div hr1n_tend' (by norm_num)
    rw [show (1 : ℝ) / (1 / 2) = 2 by norm_num] at h
    exact h
  have hrat_inv_tend : Tendsto (fun n => r1n n / r2n n) atTop (𝓝 (1 / 2 : ℝ)) := by
    have h := hr1n_tend'.div hr2n_tend' one_ne_zero
    rw [div_one] at h
    exact h
  have hlhs_tend : Tendsto (fun n =>
      (2 * Real.pi) * ((a0r (r2n n) - a0r (r1n n)) ^ 2 / Real.log (r2n n / r1n n)) +
        ∑ k ∈ Finset.range K,
          Real.pi * (((k : ℝ) + 1) *
            (((r2n n / r1n n) ^ (k + 1) + (r1n n / r2n n) ^ (k + 1)) *
              (acr (k + 1) (r2n n) ^ 2 + acr (k + 1) (r1n n) ^ 2 +
               asr (k + 1) (r2n n) ^ 2 + asr (k + 1) (r1n n) ^ 2) -
             4 * (acr (k + 1) (r1n n) * acr (k + 1) (r2n n) +
                  asr (k + 1) (r1n n) * asr (k + 1) (r2n n))) /
            ((r2n n / r1n n) ^ (k + 1) - (r1n n / r2n n) ^ (k + 1)))) atTop
      (𝓝 ((2 * Real.pi / Real.log 2) * a0 ^ 2 +
        ∑ k ∈ Finset.range K,
          Real.pi * ((k : ℝ) + 1) * cothK (k + 1) * (ac (k + 1) ^ 2 + as (k + 1) ^ 2))) := by
    refine Tendsto.add ?_ (tendsto_finsetSum _ fun k _ => ?_)
    · have ht0 : Tendsto (fun n => a0r (r2n n) - a0r (r1n n)) atTop (𝓝 a0) := by
        have h := ((ha0r_cont 1 ⟨by norm_num, le_rfl⟩).tendsto.comp hr2n_tend).sub
          ((ha0r_cont (1 / 2) ⟨le_rfl, by norm_num⟩).tendsto.comp hr1n_tend)
        rw [ha0_one, ha0_half, sub_zero] at h
        exact h
      have hlog : Tendsto (fun n => Real.log (r2n n / r1n n)) atTop (𝓝 (Real.log 2)) :=
        (Real.continuousAt_log two_ne_zero).tendsto.comp hrat_tend
      have h := ((ht0.pow 2).div hlog (Real.log_pos (by norm_num)).ne').const_mul (2 * Real.pi)
      have hval : 2 * Real.pi * (a0 ^ 2 / Real.log 2) = 2 * Real.pi / Real.log 2 * a0 ^ 2 := by ring
      rwa [hval] at h
    · have htc2 : Tendsto (fun n => acr (k + 1) (r2n n)) atTop (𝓝 (ac (k + 1))) := by
        have h := (hacr_cont (k + 1) 1 ⟨by norm_num, le_rfl⟩).tendsto.comp hr2n_tend
        rw [hac_one] at h; exact h
      have htc1 : Tendsto (fun n => acr (k + 1) (r1n n)) atTop (𝓝 0) := by
        have h := (hacr_cont (k + 1) (1 / 2) ⟨le_rfl, by norm_num⟩).tendsto.comp hr1n_tend
        rw [hac_half] at h; exact h
      have hts2 : Tendsto (fun n => asr (k + 1) (r2n n)) atTop (𝓝 (as (k + 1))) := by
        have h := (hasr_cont (k + 1) 1 ⟨by norm_num, le_rfl⟩).tendsto.comp hr2n_tend
        rw [has_one] at h; exact h
      have hts1 : Tendsto (fun n => asr (k + 1) (r1n n)) atTop (𝓝 0) := by
        have h := (hasr_cont (k + 1) (1 / 2) ⟨le_rfl, by norm_num⟩).tendsto.comp hr1n_tend
        rw [has_half] at h; exact h
      have hden_ne : (2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ (k + 1) ≠ 0 := by
        have h1 : (1 : ℝ) < (2 : ℝ) ^ (k + 1) := one_lt_pow₀ (by norm_num) (Nat.succ_ne_zero k)
        have h2 : (1 / 2 : ℝ) ^ (k + 1) < 1 :=
          pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
        linarith
      have hnum_tend := (((hrat_tend.pow (k + 1)).add (hrat_inv_tend.pow (k + 1))).mul
        (((htc2.pow 2).add (htc1.pow 2)).add (hts2.pow 2) |>.add (hts1.pow 2))).sub
        (((htc1.mul htc2).add (hts1.mul hts2)).const_mul 4) |>.const_mul ((k : ℝ) + 1)
      have hden_tend := (hrat_tend.pow (k + 1)).sub (hrat_inv_tend.pow (k + 1))
      have hdiv_tend := (hnum_tend.div hden_tend hden_ne).const_mul Real.pi
      have hcoth_eq : ((2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1)) /
          ((2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ (k + 1)) = cothK (k + 1) := by
        unfold cothK
        have h2p : (2 : ℝ) ^ (k + 1) ≠ 0 := by positivity
        have h4p : (1 / 4 : ℝ) ^ (k + 1) = (1 / 2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ (k + 1) := by
          rw [← div_pow]; norm_num
        have hden4 : 1 - (1 / 4 : ℝ) ^ (k + 1) ≠ 0 := by
          have : (1 / 4 : ℝ) ^ (k + 1) < 1 :=
            pow_lt_one₀ (by norm_num) (by norm_num) (Nat.succ_ne_zero k)
          linarith
        rw [div_eq_div_iff hden_ne hden4, h4p]
        field_simp [h2p]
      have hval : Real.pi * (((k : ℝ) + 1) *
          (((2 : ℝ) ^ (k + 1) + (1 / 2 : ℝ) ^ (k + 1)) *
            (ac (k + 1) ^ 2 + 0 ^ 2 + as (k + 1) ^ 2 + 0 ^ 2) -
           4 * (0 * ac (k + 1) + 0 * as (k + 1))) /
          ((2 : ℝ) ^ (k + 1) - (1 / 2 : ℝ) ^ (k + 1))) =
          Real.pi * ((k : ℝ) + 1) * cothK (k + 1) * (ac (k + 1) ^ 2 + as (k + 1) ^ 2) := by
        rw [← hcoth_eq]; ring
      rwa [hval] at hdiv_tend
  exact le_of_tendsto hlhs_tend (Eventually.of_forall fun n => hsub_bound (hδn_pos n) (hδn_lt n))

/-- Uniform convergence of Poisson convolution `(2π)⁻¹ P_{r_n} * g` for continuous `2π`-periodic
`g`. -/
private lemma tendsto_poisson_conv_integral {g : ℝ → ℝ} (hg_cont : Continuous g)
    (hg_per : Function.Periodic g (2 * Real.pi)) (μ : Measure ℝ) [IsFiniteMeasure μ] :
    Tendsto (fun n => ∫ θ in fullCircle,
      ((2 * Real.pi)⁻¹ * ∫ u in fullCircle, poissonK (rSeq n) (θ - u) * g u) ∂μ)
      atTop (𝓝 (∫ θ in fullCircle, g θ ∂μ)) := by
  have := isFiniteMeasure_volume_fullCircle
  -- Uniform bound M on |g| over ℝ (using periodicity + compactness of fullCircle)
  obtain ⟨M0, hM0⟩ := isCompact_fullCircle.exists_bound_of_continuousOn hg_cont.continuousOn
  set M : ℝ := max M0 1
  have hM_pos : 0 < M := lt_of_lt_of_le zero_lt_one (le_max_right _ _)
  have hg_bd : ∀ u ∈ fullCircle, |g u| ≤ M := fun u hu => by
    have h1 := hM0 u hu; rw [Real.norm_eq_abs] at h1; exact le_trans h1 (le_max_left _ _)
  -- Uniform convergence of P_{r_n} * g to g on fullCircle
  have hunif_conv : ∀ θ ∈ fullCircle,
      Tendsto (fun n => (2 * Real.pi)⁻¹ * ∫ u in fullCircle, poissonK (rSeq n) (θ - u) * g u)
        atTop (𝓝 (g θ)) := by
    intro θ hθ
    rw [Metric.tendsto_atTop]
    intro ε hε
    have hunif_g : UniformContinuousOn g (Set.Icc (-2 * Real.pi) (4 * Real.pi)) :=
      isCompact_Icc.uniformContinuousOn_of_continuous hg_cont.continuousOn
    rw [Metric.uniformContinuousOn_iff] at hunif_g
    obtain ⟨η, hη, hclose⟩ := hunif_g (ε / 2) (by linarith)
    set δ : ℝ := 2 * η / Real.pi
    have hδ : 0 < δ := by positivity
    have htail_tend : Tendsto (fun n => (2 * M) * (4 * (1 - rSeq n) / δ ^ 2)) atTop (𝓝
      (0 : ℝ)) := by
      have h1 : Tendsto (fun n => (1 : ℝ) - rSeq n) atTop (𝓝 ((1 : ℝ) - 1)) :=
        tendsto_const_nhds.sub tendsto_rSeq
      rw [sub_self] at h1
      simpa using ((h1.const_mul 4).div_const (δ ^ 2)).const_mul (2 * M)
    obtain ⟨N0, hN0⟩ := (Metric.tendsto_atTop.mp htail_tend) (ε / 2) (by linarith)
    refine ⟨N0, fun n hn => ?_⟩
    rw [Real.dist_eq]
    have hsub_eq : ((2 * Real.pi)⁻¹ * ∫ u in fullCircle, poissonK (rSeq n) (θ - u) * g u) - g θ =
        (2 * Real.pi)⁻¹ * ∫ u in fullCircle, poissonK (rSeq n) (θ - u) * (g u - g θ) := by
      have hp_int : IntegrableOn (fun u => poissonK (rSeq n) (θ - u)) fullCircle volume :=
        (continuous_poissonK_sub (rSeq_nonneg n)
          (rSeq_lt_one n) θ).continuousOn.integrableOn_compact
          isCompact_fullCircle
      have hpg_int : IntegrableOn (fun u => poissonK (rSeq n) (θ - u) * g u) fullCircle volume :=
        ((continuous_poissonK_sub (rSeq_nonneg n) (rSeq_lt_one n) θ).mul
          hg_cont).continuousOn.integrableOn_compact isCompact_fullCircle
      have h1 : (fun u => poissonK (rSeq n) (θ - u) * (g u - g θ)) =
          fun u => poissonK (rSeq n) (θ - u) * g u - poissonK (rSeq n) (θ - u) * g θ := by
        funext u; ring
      rw [h1, integral_sub hpg_int (hp_int.mul_const (g θ)), integral_mul_const, mul_sub,
        ← mul_assoc, integral_poissonK_fullCircle (rSeq_nonneg n) (rSeq_lt_one n) θ, one_mul]
    rw [hsub_eq, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
    have hpt : ∀ u ∈ fullCircle,
        |poissonK (rSeq n) (θ - u) * (g u - g θ)| ≤
          poissonK (rSeq n) (θ - u) * (ε / 2) + (2 * M) * (4 * (1 - rSeq n) / δ ^ 2) := by
      intro u hu
      rw [abs_mul, abs_of_pos (poissonK_pos (rSeq_nonneg n) (rSeq_lt_one n) _)]
      rcases lt_or_ge (circleDist θ u) δ with hlt | hge
      · obtain ⟨k, hk⟩ := exists_period_shift_dist_le hθ hu
        have hku_lt : |(u + (k : ℝ) * (2 * Real.pi)) - θ| < η := by
          calc |(u + (k : ℝ) * (2 * Real.pi)) - θ|
              ≤ (Real.pi / 2) * circleDist θ u := hk
            _ < (Real.pi / 2) * δ := mul_lt_mul_of_pos_left hlt (by positivity)
            _ = η := by simp only [δ]; field_simp [Real.pi_pos.ne']
        have hk_mem : u + (k : ℝ) * (2 * Real.pi) ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) := by
          -- Wait: k could be larger if η is large! Let's bound |k| ≤ 1 from hk and circleDist ≤ 2!
          have hcd2 : circleDist θ u ≤ 2 := circleDist_le_two θ u
          have hbound_shift : |(u + (k : ℝ) * (2 * Real.pi)) - θ| ≤ Real.pi := by
            calc |(u + (k : ℝ) * (2 * Real.pi)) - θ|
                ≤ (Real.pi / 2) * circleDist θ u := hk
              _ ≤ (Real.pi / 2) * 2 := mul_le_mul_of_nonneg_left hcd2 (by positivity)
              _ = Real.pi := by ring
          rw [abs_le] at hbound_shift
          exact ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        have hθ_mem : θ ∈ Set.Icc (-2 * Real.pi) (4 * Real.pi) :=
          ⟨by linarith [hθ.1, Real.pi_pos], by linarith [hθ.2, Real.pi_pos]⟩
        have hgu : g (u + (k : ℝ) * (2 * Real.pi)) = g u := by
          simpa [mul_comm] using hg_per.int_mul k u
        have hdiff : |g u - g θ| < ε / 2 := by
          rw [← hgu, ← Real.dist_eq]
          exact hclose _ hk_mem _ hθ_mem (by rwa [Real.dist_eq])
        have h1 : poissonK (rSeq n) (θ - u) * |g u - g θ| ≤
            poissonK (rSeq n) (θ - u) * (ε / 2) :=
          mul_le_mul_of_nonneg_left hdiff.le (poissonK_pos (rSeq_nonneg n) (rSeq_lt_one n) _).le
        have htail_nn : 0 ≤ (2 * M) * (4 * (1 - rSeq n) / δ ^ 2) := by
          have : 0 ≤ 1 - rSeq n := by linarith [rSeq_lt_one n]
          positivity
        linarith
      · have htail := poissonK_tail_le (rSeq_ge_half n) (rSeq_lt_one n) hδ hge
        have hg_diff : |g u - g θ| ≤ 2 * M := by
          calc |g u - g θ| ≤ |g u| + |g θ| := abs_sub _ _
            _ ≤ M + M := add_le_add (hg_bd u hu) (hg_bd θ hθ)
            _ = 2 * M := by ring
        have h1 : poissonK (rSeq n) (θ - u) * |g u - g θ| ≤
            (4 * (1 - rSeq n) / δ ^ 2) * (2 * M) := by
          have h1mr : 0 ≤ 1 - rSeq n := by linarith [rSeq_lt_one n]
          exact mul_le_mul htail hg_diff (abs_nonneg _) (by positivity)
        have hnn : 0 ≤ poissonK (rSeq n) (θ - u) * (ε / 2) :=
          mul_nonneg (poissonK_pos (rSeq_nonneg n) (rSeq_lt_one n) _).le (by linarith)
        linarith
    have hp_int : IntegrableOn (fun u => poissonK (rSeq n) (θ - u) * (ε / 2)) fullCircle volume :=
      ((continuous_poissonK_sub (rSeq_nonneg n) (rSeq_lt_one n) θ).mul
        continuous_const).continuousOn.integrableOn_compact isCompact_fullCircle
    have hcalc : (2 * Real.pi)⁻¹ * |∫ u in fullCircle, poissonK (rSeq n) (θ - u) * (g u - g θ)| ≤
        ε / 2 + (2 * M) * (4 * (1 - rSeq n) / δ ^ 2) := by
      calc (2 * Real.pi)⁻¹ * |∫ u in fullCircle, poissonK (rSeq n) (θ - u) * (g u - g θ)|
          ≤ (2 * Real.pi)⁻¹ * ∫ u in fullCircle, |poissonK (rSeq n) (θ - u) * (g u - g θ)| := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            simpa [Real.norm_eq_abs] using
              norm_integral_le_integral_norm (fun u => poissonK (rSeq n) (θ - u) * (g u - g θ))
        _ ≤ (2 * Real.pi)⁻¹ * ∫ u in fullCircle,
              (poissonK (rSeq n) (θ - u) * (ε / 2) + (2 * M) * (4 * (1 - rSeq n) / δ ^ 2)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
              (hp_int.add (integrable_const _)) ?_
            filter_upwards [ae_restrict_mem measurableSet_fullCircle] with u hu
            exact hpt u hu
        _ = ε / 2 + (2 * M) * (4 * (1 - rSeq n) / δ ^ 2) := by
            rw [integral_add hp_int (integrable_const _), integral_mul_const, mul_add, ← mul_assoc,
              integral_poissonK_fullCircle (rSeq_nonneg n) (rSeq_lt_one n) θ, one_mul,
              integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
              volume_fullCircle, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi),
              ← mul_assoc, inv_mul_cancel₀ (by positivity), one_mul]
    have htail_lt := hN0 n hn
    have htail_nn' : 0 ≤ 2 * M * (4 * (1 - rSeq n) / δ ^ 2) := by
      have h1mr : 0 ≤ 1 - rSeq n := by linarith [rSeq_lt_one n]
      positivity
    rw [Real.dist_eq, sub_zero, abs_of_nonneg htail_nn'] at htail_lt
    linarith
  -- Dominated convergence against μ on fullCircle
  refine tendsto_integral_of_dominated_convergence (fun _ => M) (fun n => ?_) (integrable_const M)
    (fun n => ?_) ?_
  · have hcont_n : ContinuousOn
        (fun θ => (2 * Real.pi)⁻¹ * ∫ u in fullCircle, poissonK (rSeq n) (θ - u) *
          g u) fullCircle :=
      continuousOn_const.mul (continuousOn_setIntegral_fullCircle isCompact_fullCircle
        (((continuous_poissonK_prod (rSeq_nonneg n) (rSeq_lt_one n)).mul
          (hg_cont.comp continuous_snd)).continuousOn))
    exact (hcont_n.integrableOn_compact isCompact_fullCircle).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_fullCircle] with θ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < (2 * Real.pi)⁻¹)]
    calc (2 * Real.pi)⁻¹ * |∫ u in fullCircle, poissonK (rSeq n) (θ - u) * g u|
        ≤ (2 * Real.pi)⁻¹ * ∫ u in fullCircle, |poissonK (rSeq n) (θ - u) * g u| := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          simpa [Real.norm_eq_abs] using
            norm_integral_le_integral_norm (fun u => poissonK (rSeq n) (θ - u) * g u)
      _ ≤ (2 * Real.pi)⁻¹ * ∫ u in fullCircle, poissonK (rSeq n) (θ - u) * M := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
            (((continuous_poissonK_sub (rSeq_nonneg n) (rSeq_lt_one n) θ).mul
              continuous_const).continuousOn.integrableOn_compact isCompact_fullCircle) ?_
          filter_upwards [ae_restrict_mem measurableSet_fullCircle] with u hu
          rw [abs_mul, abs_of_pos (poissonK_pos (rSeq_nonneg n) (rSeq_lt_one n) _)]
          exact mul_le_mul_of_nonneg_left (hg_bd u hu)
            (poissonK_pos (rSeq_nonneg n) (rSeq_lt_one n) _).le
      _ = M := by
          rw [integral_mul_const, ← mul_assoc,
            integral_poissonK_fullCircle (rSeq_nonneg n) (rSeq_lt_one n) θ, one_mul]
  · filter_upwards [ae_restrict_mem measurableSet_fullCircle] with θ hθ
    exact hunif_conv θ hθ

/-- Direction A: `capFromEnergy energy1 E ≤ Cap1 E` for any `E ⊆ fullCircle`. -/
private lemma capFromEnergy_energy1_le_Cap1 (E : Set ℝ) (hE_sub : E ⊆ fullCircle) :
    capFromEnergy energy1 E ≤ Cap1 E := by
  have := isFiniteMeasure_volume_fullCircle
  have hS1_ne_top : sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
      v = (μ E) ^ 2 / energy1 μ} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal (Real.log 2 / (2 * Real.pi))⁻¹)
      ENNReal.ofReal_ne_top (sSup_le ?_)
    rintro v ⟨μ, hfin, hsupp, hpos, rfl⟩
    have hE_eq := measure_eq_fullCircle_of_subset hE_sub hsupp
    rw [hE_eq, energy1, muModeSq_zero]
    have hfin_m : μ fullCircle ≠ ⊤ := measure_ne_top μ fullCircle
    have hm_pos : 0 < (μ fullCircle).toReal := ENNReal.toReal_pos (hE_eq ▸ hpos).ne' hfin_m
    have hsq_eq : (μ fullCircle) ^ 2 = ENNReal.ofReal ((μ fullCircle).toReal ^ 2) := by
      rw [ENNReal.ofReal_pow hm_pos.le, ENNReal.ofReal_toReal hfin_m]
    calc (μ fullCircle) ^ 2 /
          (ENNReal.ofReal (Real.log 2 / (2 * Real.pi) * (μ fullCircle).toReal ^ 2) + _)
        ≤ (μ fullCircle) ^ 2 /
          ENNReal.ofReal (Real.log 2 / (2 * Real.pi) * (μ fullCircle).toReal ^ 2) :=
          ENNReal.div_le_div_left le_self_add _
      _ = ENNReal.ofReal (Real.log 2 / (2 * Real.pi))⁻¹ := by
          rw [hsq_eq, ← ENNReal.ofReal_div_of_pos (mul_pos (div_pos (Real.log_pos (by norm_num))
            (by positivity)) (sq_pos_of_pos hm_pos))]
          congr 1; have hne : (μ fullCircle).toReal ^ 2 ≠ 0 := (sq_pos_of_pos hm_pos).ne'
          field_simp
  -- Show there exists an admissible u (namely radial harmonic log(2r)/log 2 on r ≥ 1/2)
  -- Actually for Cap1 E = sInf {v | ...}, we need Nonempty {v | ...} AND ∀ u admissible, cap ≤ ∫
  -- gradSq u!
  have hnonempty : {v : ℝ | ∃ u : ℝ × ℝ → ℝ, IsAdmissibleCap1 E u ∧
      v = ∫ p in openDisc 1, gradSq u p}.Nonempty := by
    let u0 : ℝ × ℝ → ℝ := fun p =>
      if p.1 ^ 2 + p.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2 then 0
      else Real.log (4 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * Real.log 2)
    have hU_cont : ContinuousOn (fun p : ℝ × ℝ => Real.log (4 * (p.1 ^ 2 + p.2 ^ 2)) / (2 *
      Real.log 2))
        {p | (1 / 2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2} := by
      refine (ContinuousOn.log (continuousOn_const.mul
        ((continuous_fst.pow 2).add (continuous_snd.pow 2)).continuousOn) ?_).div_const _
      intro p hp
      simp only [Set.mem_ofPred_eq] at hp
      change 4 * (p.1 ^ 2 + p.2 ^ 2) ≠ 0
      linarith
    have hu0_cont : ContinuousOn u0 (closedDisc 1) := by
      have hcov : closedDisc 1 = closedDisc (1 / 2) ∪
          {p | (1 / 2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
        ext p; simp only [closedDisc, Set.mem_union, Set.mem_ofPred_eq]
        constructor
        · intro hp; rcases le_total (p.1 ^ 2 + p.2 ^ 2) ((1 / 2 : ℝ) ^ 2) with h | h
          · exact Or.inl h
          · exact Or.inr ⟨h, by linarith⟩
        · rintro (h | ⟨_, h⟩) <;> linarith
      rw [hcov]
      refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_closedDisc (1 / 2))
        ((isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
          (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const))
      · refine (continuousOn_const (c := (0 : ℝ))).congr fun p hp => ?_
        simp only [u0, closedDisc, Set.mem_ofPred_eq] at hp ⊢; rw [if_pos hp]
      · refine (hU_cont.mono fun p hp => hp.1).congr fun p hp => ?_
        simp only [u0]
        by_cases hle : p.1 ^ 2 + p.2 ^ 2 ≤ (1 / 2 : ℝ) ^ 2
        · rw [if_pos hle]
          have heq : p.1 ^ 2 + p.2 ^ 2 = (1 / 2 : ℝ) ^ 2 := le_antisymm hle hp.1
          rw [heq]; norm_num
        · rw [if_neg hle]
    have hu0_c1 : ContDiffOn ℝ 1 u0 openAnnulus := by
      have hU_c1 : ContDiffOn ℝ 1
          (fun p : ℝ × ℝ => Real.log (4 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * Real.log 2)) openAnnulus := by
        refine (ContDiffOn.log (contDiffOn_const.mul
          ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn) ?_).div_const _
        intro p hp; linarith [hp.1]
      exact hU_c1.congr fun p hp => by simp only [u0, if_neg (not_le.mpr hp.1)]
    have hu0_int : IntegrableOn (gradSq u0) (openDisc 1) volume := by
      -- Bounded on openDisc 1: 0 on openDisc (1/2), continuous on closedAnnulus, null circle r=1/2
      let U : ℝ × ℝ → ℝ := fun p => Real.log (4 * (p.1 ^ 2 + p.2 ^ 2)) / (2 * Real.log 2)
      have hU_c1_pos : ContDiffOn ℝ 1 U {p | 0 < p.1 ^ 2 + p.2 ^ 2} :=
        (ContDiffOn.log (contDiffOn_const.mul
          ((contDiff_fst.pow 2).add (contDiff_snd.pow 2)).contDiffOn)
          (fun p hp => by
            simp only [Set.mem_ofPred_eq] at hp; linarith)).div_const _
      have hopen_pos : IsOpen {p : ℝ × ℝ | 0 < p.1 ^ 2 + p.2 ^ 2} :=
        isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
      have hcl_ann : IsCompact {p : ℝ × ℝ | (1 / 2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧
          p.1 ^ 2 + p.2 ^ 2 ≤ 1} :=
        (isCompact_closedDisc 1).of_isClosed_subset
          ((isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
            (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const))
          fun p hp => by simp only [closedDisc, Set.mem_ofPred_eq]; linarith [hp.2]
      have hgradU_cont : ContinuousOn (fun p => (fderiv ℝ U p (1, 0)) ^ 2 + (fderiv ℝ U p (0,
        1)) ^ 2)
          {p | (1 / 2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 1} := by
        have hfd := hU_c1_pos.continuousOn_fderiv_of_isOpen hopen_pos le_rfl
        have hsub : {p : ℝ × ℝ | (1 / 2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 1} ⊆
            {p | 0 < p.1 ^ 2 + p.2 ^ 2} := fun p hp => by
          simp only [Set.mem_ofPred_eq] at hp ⊢; linarith [hp.1]
        exact (((hfd.mono hsub).clm_apply continuousOn_const).pow 2).add
          (((hfd.mono hsub).clm_apply continuousOn_const).pow 2)
      have hint_ann : IntegrableOn (gradSq u0) openAnnulus volume := by
        refine ((hgradU_cont.integrableOn_compact hcl_ann).mono_set
          (fun p hp => ⟨hp.1.le, hp.2.le⟩)).congr_fun
            (fun p hp => ?_) isOpen_openAnnulus.measurableSet
        have hfd : HasFDerivAt U (fderiv ℝ U p) p :=
          ((hU_c1_pos.differentiableOn one_ne_zero).differentiableAt
            (hopen_pos.mem_nhds (by
              simp only [openAnnulus, Set.mem_ofPred_eq] at hp ⊢; linarith [hp.1]))).hasFDerivAt
        have heq_nhds : u0 =ᶠ[𝓝 p] U := by
          filter_upwards [isOpen_openAnnulus.mem_nhds hp] with q hq
          simp only [u0, U, if_neg (not_le.mpr hq.1)]
        have hfd_u0 : HasFDerivAt u0 (fderiv ℝ U p) p := hfd.congr_of_eventuallyEq heq_nhds
        exact (gradSq_eq_of_hasFDerivAt hfd_u0).symm
      have hint_inner : IntegrableOn (gradSq u0) (openDisc (1 / 2)) volume := by
        refine (integrableOn_zero (μ := volume) (s := openDisc (1 / 2))).congr_fun (fun p hp => ?_)
          (isOpen_openDisc (1 / 2)).measurableSet
        have heq_nhds : u0 =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
          filter_upwards [(isOpen_openDisc (1 / 2)).mem_nhds hp] with q hq
          simp only [openDisc, Set.mem_ofPred_eq] at hq
          simp only [u0, if_pos (le_of_lt hq)]
        have hfd : HasFDerivAt u0 (0 : ℝ × ℝ →L[ℝ] ℝ) p :=
          (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq heq_nhds
        rw [gradSq_eq_of_hasFDerivAt hfd]; simp
      exact (hint_inner.union hint_ann).congr_set_ae openDisc_ae_eq_union
    refine ⟨∫ p in openDisc 1, gradSq u0 p, u0, ⟨hu0_cont, hu0_c1, hu0_int, ?_, ?_⟩, rfl⟩
    · intro p hp; simp only [u0, closedDisc, Set.mem_ofPred_eq] at hp ⊢; rw [if_pos hp]
    · intro θ _
      have hsq : Real.cos θ ^ 2 + Real.sin θ ^ 2 = 1 := by
        have := Real.sin_sq_add_cos_sq θ; linarith
      simp only [u0, hsq]
      rw [if_neg (by norm_num)]
      have h4 : Real.log 4 = 2 * Real.log 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
      rw [mul_one, h4, div_self (by positivity)]
  refine le_csInf hnonempty ?_
  rintro v ⟨u, hu, rfl⟩
  have hS_le : sSup {w : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
      w = (μ E) ^ 2 / energy1 μ} ≤ ENNReal.ofReal (∫ p in openDisc 1, gradSq u p) := by
    refine sSup_le ?_
    rintro w ⟨μ, hfin, hsupp, hpos, rfl⟩
    by_cases he_top : energy1 μ = ⊤
    · rw [he_top, ENNReal.div_top]; exact zero_le
    have hE_eq := measure_eq_fullCircle_of_subset hE_sub hsupp
    have hfin_m : μ fullCircle ≠ ⊤ := measure_ne_top μ fullCircle
    have hm_pos : 0 < (μ fullCircle).toReal := ENNReal.toReal_pos (hE_eq ▸ hpos).ne' hfin_m
    have he_pos : 0 < energy1 μ := by
      unfold energy1
      refine lt_of_lt_of_le (ENNReal.ofReal_pos.mpr ?_) le_self_add
      rw [muModeSq_zero]
      exact mul_pos (div_pos (Real.log_pos (by norm_num)) (by positivity)) (sq_pos_of_pos hm_pos)
    have hE_int : (μ E).toReal ≤ ∫ θ in fullCircle, u (Real.cos θ, Real.sin θ) ∂μ := by
      let g : ℝ → ℝ := fun θ => u (Real.cos θ, Real.sin θ)
      have hg_cont : Continuous g := by
        refine continuousOn_univ.mp
          (hu.1.comp (Real.continuous_cos.prodMk Real.continuous_sin).continuousOn fun φ _ => ?_)
        change Real.cos φ ^ 2 + Real.sin φ ^ 2 ≤ 1 ^ 2
        have := Real.sin_sq_add_cos_sq φ; linarith
      have hae_E : ∀ᵐ θ ∂(μ.restrict fullCircle), θ ∈ E := by
        rw [ae_restrict_iff' measurableSet_fullCircle, ae_iff]
        refine measure_mono_null (fun θ hθ => ?_) hsupp
        simp only [Set.mem_ofPred_eq, Classical.not_imp] at hθ; exact hθ.2
      calc (μ E).toReal = (μ fullCircle).toReal := by rw [hE_eq]
        _ = ∫ _ in fullCircle, (1 : ℝ) ∂μ := by simp [Measure.real]
        _ ≤ ∫ θ in fullCircle, g θ ∂μ := by
            refine integral_mono_ae (integrable_const 1)
              (hg_cont.continuousOn.integrableOn_compact isCompact_fullCircle) ?_
            filter_upwards [hae_E] with θ hθ
            exact hu.2.2.2.2 θ hθ
    -- Pair Poisson convolution of g against μ and apply Cauchy-Schwarz
    let g : ℝ → ℝ := fun θ => u (Real.cos θ, Real.sin θ)
    have hg_cont : Continuous g := by
      refine continuousOn_univ.mp
        (hu.1.comp (Real.continuous_cos.prodMk Real.continuous_sin).continuousOn fun φ _ => ?_)
      change Real.cos φ ^ 2 + Real.sin φ ^ 2 ≤ 1 ^ 2
      have := Real.sin_sq_add_cos_sq φ; linarith
    have hg_per : Function.Periodic g (2 * Real.pi) := fun θ => by
      simp [g, Real.cos_add_two_pi, Real.sin_add_two_pi]
    let a0 := (2 * Real.pi)⁻¹ * ∫ θ in fullCircle, g θ
    let ac := fun k : ℕ => Real.pi⁻¹ * ∫ θ in fullCircle, g θ * Real.cos ((k : ℝ) * θ)
    let as := fun k : ℕ => Real.pi⁻¹ * ∫ θ in fullCircle, g θ * Real.sin ((k : ℝ) * θ)
    set D : ℝ := ∫ p in openDisc 1, gradSq u p
    have hD_nn : 0 ≤ D := integral_nonneg fun p => gradSq_nonneg u p
    have hCS_n : ∀ n : ℕ,
        (∫ θ in fullCircle,
          ((2 * Real.pi)⁻¹ * ∫ u' in fullCircle, poissonK (rSeq n) (θ - u') * g u') ∂μ) ^ 2 ≤
          D * (energy1 μ).toReal := by
      intro n
      set r := rSeq n
      have hr0 : 0 ≤ r := rSeq_nonneg n
      have hr1 : r < 1 := rSeq_lt_one n
      -- Expand (2π)⁻¹ ∫ P_r(θ - u') g(u') du' as a0 + ∑' k, r^(k+1) (ac cos + as sin)
      obtain ⟨Mg, hMg⟩ := isCompact_fullCircle.exists_bound_of_continuousOn hg_cont.continuousOn
      have hMg_nn : 0 ≤ Mg := le_trans (norm_nonneg (g 0)) (hMg 0 ⟨le_rfl, by positivity⟩)
      have hconv_eq : ∀ θ : ℝ,
          (2 * Real.pi)⁻¹ * ∫ u' in fullCircle, poissonK r (θ - u') * g u' =
            a0 + ∑' k : ℕ, r ^ (k + 1) *
              (ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ) +
               as (k + 1) * Real.sin ((k + 1 : ℝ) * θ)) := by
        intro θ
        have heq : (fun u' => poissonK r (θ - u') * g u') =
            fun u' => g u' + 2 * ∑' k : ℕ,
              r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (θ - u')) * g u' := by
          funext u'; rw [poissonK_eq_tsum hr0 hr1 (θ - u'), add_mul, one_mul, mul_assoc,
            ← tsum_mul_right]
        have hint_p : IntegrableOn (fun u' => poissonK r (θ - u') * g u') fullCircle volume :=
          ((continuous_poissonK_sub hr0 hr1 θ).mul hg_cont).continuousOn.integrableOn_compact
            isCompact_fullCircle
        have hint_g : IntegrableOn g fullCircle volume :=
          hg_cont.continuousOn.integrableOn_compact isCompact_fullCircle
        have hint_s : IntegrableOn (fun u' => 2 * ∑' k : ℕ,
            r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (θ - u')) * g u') fullCircle volume := by
          have hsub : (fun u' => 2 * ∑' k : ℕ,
              r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (θ - u')) * g u') =
              fun u' => poissonK r (θ - u') * g u' - g u' := by
            funext u'; linarith [congrFun heq u']
          rw [hsub]; exact hint_p.sub hint_g
        rw [heq, integral_add hint_g hint_s, integral_const_mul, mul_add]
        dsimp only [a0]; congr 1
        have hfk_int : ∀ k : ℕ, IntegrableOn
            (fun u' => r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (θ - u')) * g u')
            fullCircle volume := fun k =>
          (((continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul (continuous_const.sub continuous_id)))).mul
              hg_cont).continuousOn.integrableOn_compact isCompact_fullCircle)
        rw [integral_tsum_of_uniform_bound measurableSet_fullCircle volume_fullCircle_ne_top
          (f := fun k u' => r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (θ - u')) * g u')
          (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_right Mg)
          (fun k => by positivity) hfk_int
          (fun k u' hu' => by
            rw [norm_mul, norm_mul, Real.norm_eq_abs, Real.norm_eq_abs,
              abs_of_nonneg (pow_nonneg hr0 _), pow_succ']
            calc r * r ^ k * |Real.cos ((k + 1 : ℝ) * (θ - u'))| * ‖g u'‖
                ≤ r * r ^ k * 1 * Mg :=
                  mul_le_mul (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _) (by positivity))
                    (hMg u' hu') (norm_nonneg _) (by positivity)
              _ = r * r ^ k * Mg := by ring)]
        rw [show (2 * Real.pi)⁻¹ * (2 * ∑' k : ℕ, ∫ u' in fullCircle,
            r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (θ - u')) * g u') =
            Real.pi⁻¹ * ∑' k : ℕ, ∫ u' in fullCircle,
            r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (θ - u')) * g u' by
              field_simp [Real.pi_pos.ne'],
          ← tsum_mul_left]
        refine tsum_congr fun k => ?_
        have hterm : (fun u' => r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * (θ - u')) * g u') =
            fun u' => (r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * θ)) *
                (g u' * Real.cos ((k + 1 : ℝ) * u')) +
              (r ^ (k + 1) * Real.sin ((k + 1 : ℝ) * θ)) *
                (g u' * Real.sin ((k + 1 : ℝ) * u')) := by
          funext u'; rw [mul_sub, Real.cos_sub]; ring
        have hi1 : IntegrableOn (fun u' => (r ^ (k + 1) * Real.cos ((k + 1 : ℝ) * θ)) *
            (g u' * Real.cos ((k + 1 : ℝ) * u'))) fullCircle volume :=
          (continuous_const.mul (hg_cont.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id)))).continuousOn.integrableOn_compact
            isCompact_fullCircle
        have hi2 : IntegrableOn (fun u' => (r ^ (k + 1) * Real.sin ((k + 1 : ℝ) * θ)) *
            (g u' * Real.sin ((k + 1 : ℝ) * u'))) fullCircle volume :=
          (continuous_const.mul (hg_cont.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id)))).continuousOn.integrableOn_compact
            isCompact_fullCircle
        rw [hterm, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        dsimp only [ac, as]; push_cast; ring
      simp_rw [hconv_eq]
      -- Integrate the uniformly convergent series against μ
      have hac_bd : ∀ k, |ac k| ≤ 2 * Mg := fun k => by
        dsimp only [ac]
        rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
        calc Real.pi⁻¹ * |∫ u' in fullCircle, g u' * Real.cos ((k : ℝ) * u')|
            ≤ Real.pi⁻¹ * ∫ u' in fullCircle, |g u' * Real.cos ((k : ℝ) * u')| := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun u' => g u' * Real.cos ((k : ℝ) * u'))
          _ ≤ Real.pi⁻¹ * ∫ _ in fullCircle, Mg := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrable_const Mg) ?_
              filter_upwards [ae_restrict_mem measurableSet_fullCircle] with u' hu'
              rw [abs_mul]
              calc |g u'| * |Real.cos ((k : ℝ) * u')| ≤ Mg * 1 :=
                    mul_le_mul (by simpa [Real.norm_eq_abs] using hMg u' hu')
                      (Real.abs_cos_le_one _) (abs_nonneg _) hMg_nn
                _ = Mg := mul_one _
          _ = 2 * Mg := by
              rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
                volume_fullCircle, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
              field_simp [Real.pi_pos.ne']
      have has_bd : ∀ k, |as k| ≤ 2 * Mg := fun k => by
        dsimp only [as]
        rw [abs_mul, abs_of_pos (inv_pos.mpr Real.pi_pos)]
        calc Real.pi⁻¹ * |∫ u' in fullCircle, g u' * Real.sin ((k : ℝ) * u')|
            ≤ Real.pi⁻¹ * ∫ u' in fullCircle, |g u' * Real.sin ((k : ℝ) * u')| := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              simpa [Real.norm_eq_abs] using
                norm_integral_le_integral_norm (fun u' => g u' * Real.sin ((k : ℝ) * u'))
          _ ≤ Real.pi⁻¹ * ∫ _ in fullCircle, Mg := by
              refine mul_le_mul_of_nonneg_left ?_ (by positivity)
              refine integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
                (integrable_const Mg) ?_
              filter_upwards [ae_restrict_mem measurableSet_fullCircle] with u' hu'
              rw [abs_mul]
              calc |g u'| * |Real.sin ((k : ℝ) * u')| ≤ Mg * 1 :=
                    mul_le_mul (by simpa [Real.norm_eq_abs] using hMg u' hu')
                      (Real.abs_sin_le_one _) (abs_nonneg _) hMg_nn
                _ = Mg := mul_one _
          _ = 2 * Mg := by
              rw [integral_const, smul_eq_mul, Measure.real, Measure.restrict_apply_univ,
                volume_fullCircle, ENNReal.toReal_ofReal (by positivity : (0 : ℝ) ≤ 2 * Real.pi)]
              field_simp [Real.pi_pos.ne']
      have hterm_bd : ∀ (k : ℕ) (θ : ℝ),
          ‖r ^ (k + 1) * (ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ) +
            as (k + 1) * Real.sin ((k + 1 : ℝ) * θ))‖ ≤ 4 * Mg * (r * r ^ k) := by
        intro k θ
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _),
          pow_succ']
        have h1 : |ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ) +
            as (k + 1) * Real.sin ((k + 1 : ℝ) * θ)| ≤ 4 * Mg := by
          calc |ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ) +
                as (k + 1) * Real.sin ((k + 1 : ℝ) * θ)|
              ≤ |ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ)| +
                |as (k + 1) * Real.sin ((k + 1 : ℝ) * θ)| := abs_add_le _ _
            _ = |ac (k + 1)| * |Real.cos ((k + 1 : ℝ) * θ)| +
                |as (k + 1)| * |Real.sin ((k + 1 : ℝ) * θ)| := by
                rw [abs_mul (ac _), abs_mul (as _)]
            _ ≤ |ac (k + 1)| + |as (k + 1)| :=
                add_le_add (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_cos_le_one _))
                  (mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
            _ ≤ 4 * Mg := by linarith [hac_bd (k + 1), has_bd (k + 1)]
        calc r * r ^ k * |ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ) +
              as (k + 1) * Real.sin ((k + 1 : ℝ) * θ)|
            ≤ r * r ^ k * (4 * Mg) := mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 4 * Mg * (r * r ^ k) := by ring
      have hsum_cont : Continuous (fun θ => ∑' k : ℕ, r ^ (k + 1) *
          (ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ) + as (k + 1) * Real.sin ((k + 1 : ℝ) * θ))) :=
        continuous_tsum (fun k => continuous_const.mul
          ((continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).add
           (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id)))))
          (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left (4 * Mg)) hterm_bd
      have hpair_eq : ∫ θ in fullCircle, (a0 + ∑' k : ℕ, r ^ (k + 1) *
          (ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ) + as (k + 1) * Real.sin ((k + 1 : ℝ) * θ))) ∂μ =
          a0 * (μ fullCircle).toReal + ∑' k : ℕ, r ^ (k + 1) *
            (ac (k + 1) * muCos μ (k + 1) + as (k + 1) * muSin μ (k + 1)) := by
        rw [integral_add (integrable_const a0)
          (hsum_cont.continuousOn.integrableOn_compact isCompact_fullCircle)]
        have h0 : ∫ _ in fullCircle, a0 ∂μ = a0 * (μ fullCircle).toReal := by
          simp [Measure.real, mul_comm]
        rw [h0]; congr 1
        have hfk : ∀ k : ℕ, IntegrableOn (fun θ => r ^ (k + 1) *
            (ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ) + as (k + 1) * Real.sin ((k + 1 : ℝ) * θ)))
            fullCircle μ := fun k =>
          (continuous_const.mul ((continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).add (continuous_const.mul
            (Real.continuous_sin.comp
              (continuous_const.mul continuous_id))))).continuousOn.integrableOn_compact
            isCompact_fullCircle
        rw [integral_tsum_of_uniform_bound measurableSet_fullCircle hfin_m
          (f := fun k θ => r ^ (k + 1) *
            (ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ) + as (k + 1) * Real.sin ((k + 1 : ℝ) * θ)))
          (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left (4 * Mg))
          (fun k => by positivity) hfk (fun k θ _ => hterm_bd k θ)]
        refine tsum_congr fun k => ?_
        have hi1 : IntegrableOn (fun θ => ac (k + 1) * Real.cos ((k + 1 : ℝ) * θ)) fullCircle μ :=
          (continuous_const.mul (Real.continuous_cos.comp
            (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
            isCompact_fullCircle
        have hi2 : IntegrableOn (fun θ => as (k + 1) * Real.sin ((k + 1 : ℝ) * θ)) fullCircle μ :=
          (continuous_const.mul (Real.continuous_sin.comp
            (continuous_const.mul continuous_id))).continuousOn.integrableOn_compact
            isCompact_fullCircle
        rw [integral_const_mul, integral_add hi1 hi2, integral_const_mul, integral_const_mul]
        unfold muCos muSin; push_cast; rfl
      rw [hpair_eq]
      -- Bound partial sums via Cauchy-Schwarz and take K → ∞
      have hsumm : Summable (fun k : ℕ => r ^ (k + 1) *
          (ac (k + 1) * muCos μ (k + 1) + as (k + 1) * muSin μ (k + 1))) := by
        refine Summable.of_norm (Summable.of_nonneg_of_le (fun _ => norm_nonneg _) (fun k => ?_)
          (((summable_geometric_of_lt_one hr0 hr1).mul_left r).mul_left
            (4 * Mg * (μ fullCircle).toReal)))
        rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hr0 _),
          pow_succ']
        have h1 : |ac (k + 1) * muCos μ (k + 1) + as (k + 1) * muSin μ (k + 1)| ≤
            4 * Mg * (μ fullCircle).toReal := by
          calc |ac (k + 1) * muCos μ (k + 1) + as (k + 1) * muSin μ (k + 1)|
              ≤ |ac (k + 1)| * |muCos μ (k + 1)| + |as (k + 1)| * |muSin μ (k + 1)| := by
                rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
            _ ≤ (2 * Mg) * (μ fullCircle).toReal + (2 * Mg) * (μ fullCircle).toReal :=
                add_le_add (mul_le_mul (hac_bd _) (abs_muCos_le μ _) (abs_nonneg _) (by positivity))
                  (mul_le_mul (has_bd _) (abs_muSin_le μ _) (abs_nonneg _) (by positivity))
            _ = 4 * Mg * (μ fullCircle).toReal := by ring
        calc r * r ^ k * |ac (k + 1) * muCos μ (k + 1) + as (k + 1) * muSin μ (k + 1)|
            ≤ r * r ^ k * (4 * Mg * (μ fullCircle).toReal) :=
              mul_le_mul_of_nonneg_left h1 (by positivity)
          _ = 4 * Mg * (μ fullCircle).toReal * (r * r ^ k) := by ring
      have hpartial_le : ∀ K : ℕ,
          (a0 * (μ fullCircle).toReal + ∑ k ∈ Finset.range K, r ^ (k + 1) *
            (ac (k + 1) * muCos μ (k + 1) + as (k + 1) * muSin μ (k + 1))) ^ 2 ≤
          D * (energy1 μ).toReal := by
        intro K
        let w0 : ℝ := 2 * Real.pi / Real.log 2
        let wk : ℕ → ℝ := fun k => Real.pi * ((k : ℝ) + 1) * cothK (k + 1)
        have hw0_pos : 0 < w0 := div_pos (by positivity) (Real.log_pos (by norm_num))
        have hwk_pos : ∀ k, 0 < wk k := fun k =>
          mul_pos (mul_pos Real.pi_pos (by positivity)) (cothK_pos (k + 1) (Nat.succ_pos k))
        -- Apply 2*(K+1)-term Cauchy-Schwarz using sqrt(w) and 1/sqrt(w)
        have hcs_fin :
            (a0 * (μ fullCircle).toReal + ∑ k ∈ Finset.range K, r ^ (k + 1) *
              (ac (k + 1) * muCos μ (k + 1) + as (k + 1) * muSin μ (k + 1))) ^ 2 ≤
            (w0 * a0 ^ 2 + ∑ k ∈ Finset.range K, wk k * (ac (k + 1) ^ 2 + as (k + 1) ^ 2)) *
            (w0⁻¹ * muModeSq μ 0 + ∑ k ∈ Finset.range K, (wk k)⁻¹ * muModeSq μ (k + 1)) := by
          -- Elementary Cauchy-Schwarz via Finset.sum_mul_sq_le_sq_mul_sq on Option (Fin K × Bool)
          -- Even simpler: direct 0 ≤ ∑_i (B x_i - A y_i)^2!
          set X : ℝ := w0 * a0 ^ 2 + ∑ k ∈ Finset.range K, wk k * (ac (k + 1) ^ 2 + as (k + 1) ^ 2)
          set Y : ℝ := w0⁻¹ * muModeSq μ 0 + ∑ k ∈ Finset.range K, (wk k)⁻¹ * muModeSq μ (k + 1)
          set Z : ℝ := a0 * (μ fullCircle).toReal + ∑ k ∈ Finset.range K, r ^ (k + 1) *
              (ac (k + 1) * muCos μ (k + 1) + as (k + 1) * muSin μ (k + 1))
          have hquad : ∀ t : ℝ, 0 ≤ X * t ^ 2 - 2 * Z * t + Y := by
            intro t
            have h0 : 0 ≤ w0 * (a0 * t - w0⁻¹ * (μ fullCircle).toReal) ^ 2 :=
              mul_nonneg hw0_pos.le (sq_nonneg _)
            have hk : ∀ k ∈ Finset.range K,
                0 ≤ wk k * (ac (k + 1) * t - r ^ (k + 1) * (wk k)⁻¹ * muCos μ (k + 1)) ^ 2 +
                    wk k * (as (k + 1) * t - r ^ (k + 1) * (wk k)⁻¹ * muSin μ (k + 1)) ^ 2 :=
              fun k _ => add_nonneg (mul_nonneg (hwk_pos k).le (sq_nonneg _))
                (mul_nonneg (hwk_pos k).le (sq_nonneg _))
            have hsum_nn : 0 ≤ w0 * (a0 * t - w0⁻¹ * (μ fullCircle).toReal) ^ 2 +
                ∑ k ∈ Finset.range K,
                  (wk k * (ac (k + 1) * t - r ^ (k + 1) * (wk k)⁻¹ * muCos μ (k + 1)) ^ 2 +
                   wk k * (as (k + 1) * t - r ^ (k + 1) * (wk k)⁻¹ * muSin μ (k + 1)) ^ 2) :=
              add_nonneg h0 (Finset.sum_nonneg hk)
            have hexp0 : w0 * (a0 * t - w0⁻¹ * (μ fullCircle).toReal) ^ 2 =
                w0 * a0 ^ 2 * t ^ 2 - 2 * (a0 * (μ fullCircle).toReal) * t +
                  w0⁻¹ * muModeSq μ 0 := by
              rw [muModeSq_zero]; field_simp [hw0_pos.ne']; ring
            have hexpk : ∀ k ∈ Finset.range K,
                wk k * (ac (k + 1) * t - r ^ (k + 1) * (wk k)⁻¹ * muCos μ (k + 1)) ^ 2 +
                wk k * (as (k + 1) * t - r ^ (k + 1) * (wk k)⁻¹ * muSin μ (k + 1)) ^ 2 ≤
                wk k * (ac (k + 1) ^ 2 + as (k + 1) ^ 2) * t ^ 2 -
                  2 * (r ^ (k + 1) * (ac (k + 1) * muCos μ (k + 1) +
                    as (k + 1) * muSin μ (k + 1))) * t +
                  (wk k)⁻¹ * muModeSq μ (k + 1) := by
              intro k _
              have hr2 : r ^ (2 * (k + 1)) ≤ 1 := pow_le_one₀ hr0 hr1.le
              have heq_k : wk k * (ac (k + 1) * t - r ^ (k + 1) * (wk k)⁻¹ * muCos μ (k + 1)) ^ 2 +
                  wk k * (as (k + 1) * t - r ^ (k + 1) * (wk k)⁻¹ * muSin μ (k + 1)) ^ 2 =
                  wk k * (ac (k + 1) ^ 2 + as (k + 1) ^ 2) * t ^ 2 -
                    2 * (r ^ (k + 1) * (ac (k + 1) * muCos μ (k + 1) +
                      as (k + 1) * muSin μ (k + 1))) * t +
                    r ^ (2 * (k + 1)) * (wk k)⁻¹ * muModeSq μ (k + 1) := by
                unfold muModeSq
                rw [show 2 * (k + 1) = (k + 1) + (k + 1) by ring, pow_add]
                field_simp [(hwk_pos k).ne']; ring
              rw [heq_k]
              have hle_m : r ^ (2 * (k + 1)) * (wk k)⁻¹ * muModeSq μ (k + 1) ≤
                  (wk k)⁻¹ * muModeSq μ (k + 1) := by
                have h1 := mul_le_mul_of_nonneg_right hr2
                  (mul_nonneg (inv_nonneg.mpr (hwk_pos k).le) (muModeSq_nonneg μ (k + 1)))
                linarith
              linarith
            have htot_le := add_le_add (le_of_eq hexp0) (Finset.sum_le_sum hexpk)
            have hrhs_eq :
                (w0 * a0 ^ 2 * t ^ 2 - 2 * (a0 * (μ fullCircle).toReal) * t + w0⁻¹ * muModeSq μ 0) +
                ∑ k ∈ Finset.range K,
                  (wk k * (ac (k + 1) ^ 2 + as (k + 1) ^ 2) * t ^ 2 -
                    2 * (r ^ (k + 1) * (ac (k + 1) * muCos μ (k + 1) +
                      as (k + 1) * muSin μ (k + 1))) * t +
                    (wk k)⁻¹ * muModeSq μ (k + 1)) = X * t ^ 2 - 2 * Z * t + Y := by
              simp only [X, Y, Z, Finset.sum_add_distrib, Finset.sum_sub_distrib,
                ← Finset.sum_mul, ← Finset.mul_sum]
              ring
            linarith [hsum_nn, htot_le, hrhs_eq]
          have hX_nn : 0 ≤ X := add_nonneg (mul_nonneg hw0_pos.le (sq_nonneg _))
            (Finset.sum_nonneg fun k _ => mul_nonneg (hwk_pos k).le (by positivity))
          by_cases hX0 : X = 0
          · rw [hX0, zero_mul]
            have hZ0 : Z = 0 := by
              by_contra hne
              have h1 := hquad ((Y + 1) / (2 * Z))
              rw [hX0, zero_mul, zero_sub] at h1
              have hcancel : 2 * Z * ((Y + 1) / (2 * Z)) = Y + 1 := by
                field_simp [hne]
              linarith
            rw [hZ0]; norm_num
          · have hX_pos : 0 < X := lt_of_le_of_ne hX_nn (Ne.symm hX0)
            have h1 := hquad (Z / X)
            have hsimp : X * (Z / X) ^ 2 - 2 * Z * (Z / X) + Y = (X * Y - Z ^ 2) / X := by
              field_simp [hX_pos.ne']; ring
            rw [hsimp, div_nonneg_iff] at h1
            rcases h1 with ⟨h, _⟩ | ⟨_, h⟩ <;> linarith
        have hX_le : w0 * a0 ^ 2 + ∑ k ∈ Finset.range K, wk k * (ac (k + 1) ^ 2 +
          as (k + 1) ^ 2) ≤ D :=
          dirichlet_energy_ge_fourier hu K
        have hY_le : w0⁻¹ * muModeSq μ 0 + ∑ k ∈ Finset.range K, (wk k)⁻¹ * muModeSq μ (k + 1) ≤
            (energy1 μ).toReal := by
          have hw0_inv : w0⁻¹ = Real.log 2 / (2 * Real.pi) := by simp only [w0, inv_div]
          rw [hw0_inv]
          have hof : ENNReal.ofReal (Real.log 2 / (2 * Real.pi) * muModeSq μ 0 +
              ∑ k ∈ Finset.range K, (wk k)⁻¹ * muModeSq μ (k + 1)) ≤ energy1 μ := by
            rw [ENNReal.ofReal_add (mul_nonneg (div_nonneg (Real.log_nonneg (by norm_num))
                (by positivity)) (muModeSq_nonneg μ 0))
              (Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (hwk_pos k).le)
                (muModeSq_nonneg μ _)),
              ENNReal.ofReal_sum_of_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (hwk_pos k).le)
                (muModeSq_nonneg μ _)]
            exact add_le_add le_rfl (ENNReal.sum_le_tsum _)
          have htr := ENNReal.toReal_mono he_top hof
          rwa [ENNReal.toReal_ofReal (add_nonneg (mul_nonneg (div_nonneg (Real.log_nonneg
            (by norm_num))
            (by positivity)) (muModeSq_nonneg μ 0))
            (Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (hwk_pos k).le)
              (muModeSq_nonneg μ _)))] at htr
        have hY_nn : 0 ≤ w0⁻¹ * muModeSq μ 0 + ∑ k ∈ Finset.range K, (wk k)⁻¹ *
          muModeSq μ (k + 1) :=
          add_nonneg (mul_nonneg (inv_nonneg.mpr hw0_pos.le) (muModeSq_nonneg μ 0))
            (Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (hwk_pos k).le)
              (muModeSq_nonneg μ _))
        exact le_trans hcs_fin (mul_le_mul hX_le hY_le hY_nn hD_nn)
      have htend_K : Tendsto (fun K => (a0 * (μ fullCircle).toReal +
          ∑ k ∈ Finset.range K, r ^ (k + 1) *
            (ac (k + 1) * muCos μ (k + 1) + as (k + 1) * muSin μ (k + 1))) ^ 2)
          atTop (𝓝 ((a0 * (μ fullCircle).toReal + ∑' k : ℕ, r ^ (k + 1) *
            (ac (k + 1) * muCos μ (k + 1) + as (k + 1) * muSin μ (k + 1))) ^ 2)) :=
        (tendsto_const_nhds.add hsumm.hasSum.tendsto_sum_nat).pow 2
      exact le_of_tendsto htend_K (Eventually.of_forall hpartial_le)
    have hlim_sq : (∫ θ in fullCircle, g θ ∂μ) ^ 2 ≤ D * (energy1 μ).toReal :=
      le_of_tendsto ((tendsto_poisson_conv_integral hg_cont hg_per μ).pow 2)
        (Eventually.of_forall hCS_n)
    have hmuE_sq : (μ E).toReal ^ 2 ≤ D * (energy1 μ).toReal :=
      le_trans (pow_le_pow_left₀ ENNReal.toReal_nonneg hE_int 2) hlim_sq
    have hdiv_real : (μ E).toReal ^ 2 / (energy1 μ).toReal ≤ D := by
      have he_r_pos : 0 < (energy1 μ).toReal := ENNReal.toReal_pos he_pos.ne' he_top
      exact (div_le_iff₀ he_r_pos).mpr hmuE_sq
    have hsq_eq : (μ E) ^ 2 = ENNReal.ofReal ((μ E).toReal ^ 2) := by
      rw [ENNReal.ofReal_pow ENNReal.toReal_nonneg, ENNReal.ofReal_toReal (measure_ne_top μ E)]
    rw [hsq_eq, ← ENNReal.ofReal_toReal he_top,
      ← ENNReal.ofReal_div_of_pos (ENNReal.toReal_pos he_pos.ne' he_top)]
    exact ENNReal.ofReal_le_ofReal hdiv_real
  have hD_nn : 0 ≤ ∫ p in openDisc 1, gradSq u p := integral_nonneg fun p => gradSq_nonneg u p
  unfold capFromEnergy
  calc (sSup {w : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
          w = (μ E) ^ 2 / energy1 μ}).toReal
      ≤ (ENNReal.ofReal (∫ p in openDisc 1, gradSq u p)).toReal :=
        ENNReal.toReal_mono ENNReal.ofReal_ne_top hS_le
    _ = ∫ p in openDisc 1, gradSq u p := ENNReal.toReal_ofReal hD_nn

/-! ### Direction B: `Cap1 E ≤ capFromEnergy energy1 E` via weak* compactness and harmonic
extension -/

private lemma distToSetBCF_bound (E : Set ℝ) (x y : ℝ) :
    dist (min 1 (Metric.infDist x E)) (min 1 (Metric.infDist y E)) ≤ 1 := by
  rw [Real.dist_eq, abs_le]
  have hx0 : 0 ≤ min 1 (Metric.infDist x E) := le_min zero_le_one Metric.infDist_nonneg
  have hx1 : min 1 (Metric.infDist x E) ≤ 1 := min_le_left _ _
  have hy0 : 0 ≤ min 1 (Metric.infDist y E) := le_min zero_le_one Metric.infDist_nonneg
  have hy1 : min 1 (Metric.infDist y E) ≤ 1 := min_le_left _ _
  exact ⟨by linarith, by linarith⟩

private noncomputable def distToSetBCF (E : Set ℝ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun x => min 1 (Metric.infDist x E),
      continuous_const.min (Metric.continuous_infDist_pt E)⟩
    1
    (distToSetBCF_bound E)

private lemma distToSetBCF_eq_zero_iff {E : Set ℝ} (hE_closed : IsClosed E) (hE_ne : E.Nonempty)
    (x : ℝ) : distToSetBCF E x = 0 ↔ x ∈ E := by
  change min 1 (Metric.infDist x E) = 0 ↔ x ∈ E
  constructor
  · intro h
    by_contra hx
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hE_closed.isOpen_compl x hx
    have hinf : ε ≤ Metric.infDist x E := by
      refine (Metric.le_infDist hE_ne).mpr fun y hy => ?_
      by_contra hlt
      push Not at hlt
      exact hball (Metric.mem_ball'.mpr hlt) hy
    have hpos : 0 < min 1 (Metric.infDist x E) := lt_min zero_lt_one (lt_of_lt_of_le hε hinf)
    linarith
  · intro hx
    rw [Metric.infDist_zero_of_mem hx, min_eq_right zero_le_one]

private lemma isCompact_probMeasures_supp {E : Set ℝ} (hE : IsCompact E) :
    IsCompact {μ : ProbabilityMeasure ℝ | (μ : Measure ℝ) Eᶜ = 0} := by
  by_cases hE_ne : E.Nonempty
  · set S : Set (ProbabilityMeasure ℝ) := {μ | (μ : Measure ℝ) Eᶜ = 0}
    have hS_eq : S = (fun μ : ProbabilityMeasure ℝ =>
        ∫ x, distToSetBCF E x ∂(μ : Measure ℝ)) ⁻¹' {0} := by
      ext μ
      simp only [S, Set.mem_ofPred_eq, Set.mem_preimage, Set.mem_singleton_iff]
      have hnn : ∀ x, 0 ≤ distToSetBCF E x := fun x =>
        le_min zero_le_one Metric.infDist_nonneg
      have hint : Integrable (fun x => distToSetBCF E x) (μ : Measure ℝ) :=
        Integrable.of_bound (distToSetBCF E).continuous.aestronglyMeasurable 1
          (ae_of_all _ fun x => by
            rw [Real.norm_eq_abs, abs_of_nonneg (hnn x)]; exact min_le_left _ _)
      rw [integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hnn) hint]
      change (μ : Measure ℝ) Eᶜ = 0 ↔ (fun x => distToSetBCF E x) =ᵐ[(μ : Measure ℝ)] 0
      rw [Filter.EventuallyEq, ae_iff]
      simp only [Pi.zero_apply]
      have hset : {x | ¬distToSetBCF E x = 0} = Eᶜ := by
        ext x; simp [distToSetBCF_eq_zero_iff hE.isClosed hE_ne]
      rw [hset]
    have hS_closed : IsClosed S := by
      rw [hS_eq]
      exact isClosed_singleton.preimage
        (ProbabilityMeasure.continuous_integral_boundedContinuousFunction (distToSetBCF E))
    have htight : IsTightMeasureSet {x : Measure ℝ | ∃ μ ∈ S, (μ : Measure ℝ) = x} := by
      rw [isTightMeasureSet_iff_exists_isCompact_measure_compl_le]
      intro ε _
      refine ⟨E, hE, ?_⟩
      rintro _ ⟨μ, hμ, rfl⟩
      rw [hμ]; exact zero_le
    have hcomp_cl : IsCompact (closure S) := isCompact_closure_of_isTightMeasureSet htight
    rwa [hS_closed.closure_eq] at hcomp_cl
  · rw [Set.not_nonempty_iff_eq_empty] at hE_ne
    subst hE_ne
    have hempty : {μ : ProbabilityMeasure ℝ | (μ : Measure ℝ) (∅ : Set ℝ)ᶜ = 0} = ∅ := by
      ext μ
      simp only [Set.mem_ofPred_eq, Set.compl_empty, measure_univ, one_ne_zero,
        Set.mem_empty_iff_false]
    rw [hempty]
    exact isCompact_empty

private lemma cosBCF_bound (k : ℕ) (x y : ℝ) :
    dist (Real.cos ((k : ℝ) * x)) (Real.cos ((k : ℝ) * y)) ≤ 2 := by
  rw [Real.dist_eq]
  calc |Real.cos ((k : ℝ) * x) - Real.cos ((k : ℝ) * y)|
      ≤ |Real.cos ((k : ℝ) * x)| + |Real.cos ((k : ℝ) * y)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_cos_le_one _) (Real.abs_cos_le_one _)
    _ = 2 := by norm_num

private noncomputable def cosBCF (k : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun θ => Real.cos ((k : ℝ) * θ),
      Real.continuous_cos.comp (continuous_const.mul continuous_id)⟩
    2
    (cosBCF_bound k)

private lemma sinBCF_bound (k : ℕ) (x y : ℝ) :
    dist (Real.sin ((k : ℝ) * x)) (Real.sin ((k : ℝ) * y)) ≤ 2 := by
  rw [Real.dist_eq]
  calc |Real.sin ((k : ℝ) * x) - Real.sin ((k : ℝ) * y)|
      ≤ |Real.sin ((k : ℝ) * x)| + |Real.sin ((k : ℝ) * y)| := abs_sub _ _
    _ ≤ 1 + 1 := add_le_add (Real.abs_sin_le_one _) (Real.abs_sin_le_one _)
    _ = 2 := by norm_num

private noncomputable def sinBCF (k : ℕ) : BoundedContinuousFunction ℝ ℝ :=
  BoundedContinuousFunction.mkOfBound
    ⟨fun θ => Real.sin ((k : ℝ) * θ),
      Real.continuous_sin.comp (continuous_const.mul continuous_id)⟩
    2
    (sinBCF_bound k)

private noncomputable def gCos (μ : ProbabilityMeasure ℝ) (k : ℕ) : ℝ :=
  ∫ θ, cosBCF k θ ∂(μ : Measure ℝ)

private noncomputable def gSin (μ : ProbabilityMeasure ℝ) (k : ℕ) : ℝ :=
  ∫ θ, sinBCF k θ ∂(μ : Measure ℝ)

private noncomputable def wk1 (k : ℕ) : ℝ :=
  Real.pi * ((k : ℝ) + 1) * cothK (k + 1)

private lemma wk1_pos (k : ℕ) : 0 < wk1 k :=
  mul_pos (mul_pos Real.pi_pos (by positivity)) (cothK_pos (k + 1) (Nat.succ_pos k))

private noncomputable def I1Global (N : ℕ) (μ : ProbabilityMeasure ℝ) : ℝ :=
  Real.log 2 / (2 * Real.pi) +
    ∑ k ∈ Finset.range N, (wk1 k)⁻¹ * (gCos μ (k + 1) ^ 2 + gSin μ (k + 1) ^ 2)

private lemma continuous_I1Global (N : ℕ) : Continuous (I1Global N) := by
  unfold I1Global gCos gSin
  refine continuous_const.add (continuous_finsetSum _ fun k _ => continuous_const.mul ?_)
  exact ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (cosBCF (k + 1))).pow 2).add
    ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (sinBCF (k + 1))).pow 2)

private lemma I1Global_pos (N : ℕ) (μ : ProbabilityMeasure ℝ) : 0 < I1Global N μ := by
  unfold I1Global
  have h0 : 0 < Real.log 2 / (2 * Real.pi) := div_pos (Real.log_pos (by norm_num)) (by positivity)
  have hsum : 0 ≤ ∑ k ∈ Finset.range N, (wk1 k)⁻¹ * (gCos μ (k + 1) ^ 2 + gSin μ (k + 1) ^ 2) :=
    Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (wk1_pos k).le) (by positivity)
  linarith

private lemma I1Global_mono {M N : ℕ} (hMN : M ≤ N) (μ : ProbabilityMeasure ℝ) :
    I1Global M μ ≤ I1Global N μ := by
  unfold I1Global
  refine add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono hMN) ?_)
  intro k _ _
  exact mul_nonneg (inv_nonneg.mpr (wk1_pos k).le) (by positivity)

private lemma gCos_eq_muCos {E : Set ℝ} (hE_sub : E ⊆ fullCircle)
    {μ : ProbabilityMeasure ℝ} (hsupp : (μ : Measure ℝ) Eᶜ = 0) (k : ℕ) :
    gCos μ k = muCos (μ : Measure ℝ) k := by
  unfold gCos muCos
  change ∫ θ, Real.cos ((k : ℝ) * θ) ∂(μ : Measure ℝ) =
    ∫ θ in fullCircle, Real.cos ((k : ℝ) * θ) ∂(μ : Measure ℝ)
  rw [← integral_indicator measurableSet_fullCircle]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ θ ∂(μ : Measure ℝ), θ ∈ fullCircle := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx hxE => hx (hE_sub hxE)) hsupp
  filter_upwards [hae] with θ hθ
  exact (Set.indicator_of_mem hθ (fun θ => Real.cos ((k : ℝ) * θ))).symm

private lemma gSin_eq_muSin {E : Set ℝ} (hE_sub : E ⊆ fullCircle)
    {μ : ProbabilityMeasure ℝ} (hsupp : (μ : Measure ℝ) Eᶜ = 0) (k : ℕ) :
    gSin μ k = muSin (μ : Measure ℝ) k := by
  unfold gSin muSin
  change ∫ θ, Real.sin ((k : ℝ) * θ) ∂(μ : Measure ℝ) =
    ∫ θ in fullCircle, Real.sin ((k : ℝ) * θ) ∂(μ : Measure ℝ)
  rw [← integral_indicator measurableSet_fullCircle]
  refine integral_congr_ae ?_
  have hae : ∀ᵐ θ ∂(μ : Measure ℝ), θ ∈ fullCircle := by
    rw [ae_iff]
    exact measure_mono_null (fun x hx hxE => hx (hE_sub hxE)) hsupp
  filter_upwards [hae] with θ hθ
  exact (Set.indicator_of_mem hθ (fun θ => Real.sin ((k : ℝ) * θ))).symm

private lemma prob_measure_E_eq_one {E : Set ℝ} {μ : ProbabilityMeasure ℝ}
    (hsupp : (μ : Measure ℝ) Eᶜ = 0) : (μ : Measure ℝ) E = 1 := by
  apply le_antisymm
  · calc (μ : Measure ℝ) E ≤ (μ : Measure ℝ) Set.univ := measure_mono (Set.subset_univ E)
      _ = 1 := measure_univ
  · calc (1 : ℝ≥0∞) = (μ : Measure ℝ) Set.univ := measure_univ.symm
      _ = (μ : Measure ℝ) (E ∪ Eᶜ) := by rw [Set.union_compl_self]
      _ ≤ (μ : Measure ℝ) E + (μ : Measure ℝ) Eᶜ := measure_union_le E Eᶜ
      _ = (μ : Measure ℝ) E := by rw [hsupp, add_zero]

private lemma energy1_eq_iSup_I1Global {E : Set ℝ} (hE_sub : E ⊆ fullCircle)
    {μ : ProbabilityMeasure ℝ} (hsupp : (μ : Measure ℝ) Eᶜ = 0) :
    energy1 (μ : Measure ℝ) = ⨆ N : ℕ, ENNReal.ofReal (I1Global N μ) := by
  have hfc : (μ : Measure ℝ) fullCircle = 1 := by
    rw [← measure_eq_fullCircle_of_subset hE_sub hsupp, prob_measure_E_eq_one hsupp]
  unfold energy1
  rw [muModeSq_zero, hfc, ENNReal.toReal_one, one_pow, mul_one, ENNReal.tsum_eq_iSup_nat,
    ENNReal.add_iSup]
  refine iSup_congr fun N => ?_
  unfold I1Global
  rw [ENNReal.ofReal_add (div_nonneg (Real.log_nonneg (by norm_num)) (by positivity))
      (Finset.sum_nonneg fun k _ => mul_nonneg (inv_nonneg.mpr (wk1_pos k).le) (by positivity)),
    ENNReal.ofReal_sum_of_nonneg fun k _ =>
      mul_nonneg (inv_nonneg.mpr (wk1_pos k).le) (by positivity)]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  congr 1
  unfold wk1 muModeSq
  rw [gCos_eq_muCos hE_sub hsupp, gSin_eq_muSin hE_sub hsupp]

/-! #### Explicit complex-power harmonic extension on `{1/2 ≤ |z| ≤ 1}` -/

private def rSq (p : ℝ × ℝ) : ℝ := p.1 ^ 2 + p.2 ^ 2

private def zPow (m : ℕ) (p : ℝ × ℝ) : ℂ := ((p.1 : ℂ) + (p.2 : ℂ) * Complex.I) ^ m

private noncomputable def denomK (m : ℕ) : ℝ := 1 - (1 / 4 : ℝ) ^ m

private lemma denomK_pos {m : ℕ} (hm : 1 ≤ m) : 0 < denomK m := by
  unfold denomK
  have hle : (1 / 4 : ℝ) ^ m ≤ 1 / 4 := by
    calc (1 / 4 : ℝ) ^ m ≤ (1 / 4 : ℝ) ^ 1 :=
          pow_le_pow_of_le_one (by norm_num) (by norm_num) hm
      _ = 1 / 4 := pow_one _
  linarith

private noncomputable def radHarm (m : ℕ) (p : ℝ × ℝ) : ℝ :=
  (1 - (4 * rSq p)⁻¹ ^ m) / denomK m

private noncomputable def phiK (m : ℕ) (r : ℝ) : ℝ :=
  (r ^ m - (1 / 4 : ℝ) ^ m * (r⁻¹) ^ m) / denomK m

private noncomputable def phiKDeriv (m : ℕ) (r : ℝ) : ℝ :=
  (m : ℝ) * (r ^ (m - 1) + (1 / 4 : ℝ) ^ m * (r⁻¹) ^ (m + 1)) / denomK m

private lemma zPow_polar (m : ℕ) (r θ : ℝ) :
    (zPow m (r * Real.cos θ, r * Real.sin θ)).re = r ^ m * Real.cos ((m : ℝ) * θ) ∧
    (zPow m (r * Real.cos θ, r * Real.sin θ)).im = r ^ m * Real.sin ((m : ℝ) * θ) := by
  have hz : ((r * Real.cos θ : ℝ) : ℂ) + ((r * Real.sin θ : ℝ) : ℂ) * Complex.I =
      (r : ℂ) * Complex.exp (Complex.I * (θ : ℂ)) := by
    apply Complex.ext
    · rw [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im,
        exp_I_re, exp_I_im]
      ring
    · rw [Complex.add_im, Complex.ofReal_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        Complex.I_re, Complex.I_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
        exp_I_re, exp_I_im]
      ring
  have hpow : zPow m (r * Real.cos θ, r * Real.sin θ) =
      ((r ^ m : ℝ) : ℂ) * Complex.exp (Complex.I * (((m : ℝ) * θ : ℝ) : ℂ)) := by
    unfold zPow
    rw [hz, mul_pow, ← Complex.exp_nat_mul]
    push_cast
    congr 2; ring
  rw [hpow]
  constructor
  · rw [Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im]; ring
  · rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, exp_I_re, exp_I_im]; ring

private lemma radHarm_mul_pow_polar (m : ℕ) {r : ℝ} (hr : 0 < r) (θ : ℝ) :
    radHarm m (r * Real.cos θ, r * Real.sin θ) * r ^ m = phiK m r := by
  unfold radHarm phiK rSq
  have hsq : (r * Real.cos θ) ^ 2 + (r * Real.sin θ) ^ 2 = r ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq θ; nlinarith
  rw [hsq, div_mul_eq_mul_div, sub_mul, one_mul]
  congr 2
  rw [← mul_pow, show (4 * r ^ 2)⁻¹ * r = (1 / 4 : ℝ) * r⁻¹ by field_simp [hr.ne'], mul_pow]

private lemma phiK_half {m : ℕ} : phiK m (1 / 2) = 0 := by
  unfold phiK
  have h1 : (1 / 4 : ℝ) ^ m * ((1 / 2 : ℝ)⁻¹) ^ m = (1 / 2 : ℝ) ^ m := by
    rw [← mul_pow]; norm_num
  rw [h1, sub_self, zero_div]

private lemma phiK_one {m : ℕ} (hm : 1 ≤ m) : phiK m 1 = 1 := by
  unfold phiK
  rw [one_pow, inv_one, one_pow, mul_one]
  exact div_self (denomK_pos hm).ne'

private lemma phiKDeriv_one {m : ℕ} : phiKDeriv m 1 = (m : ℝ) * cothK m := by
  unfold phiKDeriv denomK cothK
  rw [one_pow, inv_one, one_pow, mul_one, mul_div_assoc]

private lemma hasDerivAt_inv_pow (m : ℕ) (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (fun x : ℝ => (x⁻¹) ^ m) (-((m : ℝ) * (r⁻¹) ^ (m + 1))) r := by
  have h := (hasDerivAt_pow m r⁻¹).comp r (hasDerivAt_inv hr.ne')
  refine h.congr_deriv ?_
  have hpow : (r⁻¹) ^ (m - 1) * (r ^ 2)⁻¹ = (r⁻¹) ^ (m + 1) := by
    rw [← inv_pow, ← pow_add, show m - 1 + 2 = m + 1 by omega]
  calc (m : ℝ) * (r⁻¹) ^ (m - 1) * -(r ^ 2)⁻¹
      = -((m : ℝ) * ((r⁻¹) ^ (m - 1) * (r ^ 2)⁻¹)) := by ring
    _ = -((m : ℝ) * (r⁻¹) ^ (m + 1)) := by rw [hpow]

private lemma hasDerivAt_phiK {m : ℕ} (hm : 1 ≤ m) {r : ℝ} (hr : 0 < r) :
    HasDerivAt (phiK m) (phiKDeriv m r) r := by
  unfold phiK phiKDeriv
  have h := ((hasDerivAt_pow m r).sub
    ((hasDerivAt_inv_pow m hm hr).const_mul ((1 / 4 : ℝ) ^ m))).div_const (denomK m)
  exact h.congr_deriv (by ring)

private lemma integral_phiK_energy {m : ℕ} (hm : 1 ≤ m) :
    ∫ r in Set.Ioo (1 / 2 : ℝ) 1,
        (r * phiKDeriv m r ^ 2 + (m : ℝ) ^ 2 * r⁻¹ * phiK m r ^ 2) =
      (m : ℝ) * cothK m := by
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  let F : ℝ → ℝ := fun r => r * phiKDeriv m r * phiK m r
  have hderiv : ∀ r ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt F (r * phiKDeriv m r ^ 2 + (m : ℝ) ^ 2 * r⁻¹ * phiK m r ^ 2) r := by
    intro r hr_mem
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hr_mem
    have hr : 0 < r := lt_of_lt_of_le (by norm_num) hr_mem.1
    have hmul_eq : (fun x : ℝ => x * phiKDeriv m x) =ᶠ[𝓝 r]
        fun x : ℝ => (m : ℝ) * (x ^ m + (1 / 4 : ℝ) ^ m * (x⁻¹) ^ m) / denomK m := by
      filter_upwards [(isOpen_Ioi.mem_nhds hr)] with x (hx : 0 < x)
      unfold phiKDeriv
      have h1 : x * x ^ (m - 1) = x ^ m := by
        rw [← pow_succ', show m - 1 + 1 = m by omega]
      have h2 : x * (x⁻¹) ^ (m + 1) = (x⁻¹) ^ m := by
        rw [pow_succ', ← mul_assoc, mul_inv_cancel₀ hx.ne', one_mul]
      calc x * ((m : ℝ) * (x ^ (m - 1) + (1 / 4 : ℝ) ^ m * (x⁻¹) ^ (m + 1)) / denomK m)
          = (m : ℝ) * (x * x ^ (m - 1) + (1 / 4 : ℝ) ^ m * (x * (x⁻¹) ^ (m + 1))) / denomK m := by
            ring
        _ = (m : ℝ) * (x ^ m + (1 / 4 : ℝ) ^ m * (x⁻¹) ^ m) / denomK m := by rw [h1, h2]
    have hd_rphi' : HasDerivAt (fun x : ℝ => x * phiKDeriv m x)
        ((m : ℝ) ^ 2 * r⁻¹ * phiK m r) r := by
      have h := (((hasDerivAt_pow m r).add
        ((hasDerivAt_inv_pow m hm hr).const_mul ((1 / 4 : ℝ) ^ m))).const_mul (m : ℝ)).div_const
        (denomK m)
      refine (h.congr_of_eventuallyEq hmul_eq).congr_deriv ?_
      unfold phiK
      have h1 : r⁻¹ * r ^ m = r ^ (m - 1) := by
        have : r ^ m = r * r ^ (m - 1) := by rw [← pow_succ', show m - 1 + 1 = m by omega]
        rw [this, ← mul_assoc, inv_mul_cancel₀ hr.ne', one_mul]
      have h2 : r⁻¹ * (r⁻¹) ^ m = (r⁻¹) ^ (m + 1) := (pow_succ' r⁻¹ m).symm
      calc (m : ℝ) * ((m : ℝ) * r ^ (m - 1) + (1 / 4 : ℝ) ^ m * -((m : ℝ) * (r⁻¹) ^ (m + 1))) /
            denomK m
          = (m : ℝ) ^ 2 * (r⁻¹ * r ^ m - (1 / 4 : ℝ) ^ m * (r⁻¹ * (r⁻¹) ^ m)) / denomK m := by
            rw [h1, h2]; ring
        _ = (m : ℝ) ^ 2 * r⁻¹ * ((r ^ m - (1 / 4 : ℝ) ^ m * (r⁻¹) ^ m) / denomK m) := by ring
    have hprod := hd_rphi'.mul (hasDerivAt_phiK hm hr)
    exact hprod.congr_deriv (by ring)
  have hcont : ContinuousOn (fun r => r * phiKDeriv m r ^ 2 + (m : ℝ) ^ 2 * r⁻¹ * phiK m r ^ 2)
      (Set.Icc (1 / 2 : ℝ) 1) := by
    have hinv : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc (1 / 2 : ℝ) 1) :=
      continuousOn_id.inv₀ fun r hr => by dsimp only [id]; linarith [hr.1]
    have hphi_c : ContinuousOn (phiK m) (Set.Icc (1 / 2 : ℝ) 1) :=
      (((continuousOn_id.pow m).sub (continuousOn_const.mul (hinv.pow m))).div_const _)
    have hd_c : ContinuousOn (phiKDeriv m) (Set.Icc (1 / 2 : ℝ) 1) :=
      ((continuousOn_const.mul
        ((continuousOn_id.pow (m - 1)).add (continuousOn_const.mul (hinv.pow (m + 1))))).div_const
        _)
    exact (continuousOn_id.mul (hd_c.pow 2)).add
      ((continuousOn_const.mul hinv).mul (hphi_c.pow 2))
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc (by norm_num))]
  simp only [F, phiK_one hm, phiKDeriv_one, phiK_half]
  ring

private lemma integral_phi0_energy :
    ∫ r in Set.Ioo (1 / 2 : ℝ) 1, r * ((r * Real.log 2)⁻¹) ^ 2 = (Real.log 2)⁻¹ := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rw [MeasureTheory.setIntegral_congr_set MeasureTheory.Ioo_ae_eq_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)]
  have hderiv : ∀ r ∈ Set.uIcc (1 / 2 : ℝ) 1,
      HasDerivAt (fun x => (Real.log 2 ^ 2)⁻¹ * Real.log x)
        (r * ((r * Real.log 2)⁻¹) ^ 2) r := by
    intro r hr_mem
    rw [Set.uIcc_of_le (by norm_num : (1 / 2 : ℝ) ≤ 1)] at hr_mem
    have hr : 0 < r := lt_of_lt_of_le (by norm_num) hr_mem.1
    have h := (Real.hasDerivAt_log hr.ne').const_mul ((Real.log 2 ^ 2)⁻¹)
    exact h.congr_deriv (by field_simp [hr.ne', hlog2.ne'])
  have hcont : ContinuousOn (fun r => r * ((r * Real.log 2)⁻¹) ^ 2) (Set.Icc (1 / 2 : ℝ) 1) :=
    continuousOn_id.mul
      (((continuousOn_id.mul continuousOn_const).inv₀ fun r hr =>
        mul_ne_zero (by dsimp only [id]; linarith [hr.1]) hlog2.ne').pow 2)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc (by norm_num)),
    Real.log_one, mul_zero, zero_sub, one_div, Real.log_inv]
  field_simp [hlog2.ne']

private noncomputable def harmExtUN (N : ℕ) (c0 : ℝ) (cc cs : ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  c0 * (Real.log (4 * rSq p) / (2 * Real.log 2)) +
    ∑ k ∈ Finset.range N, radHarm (k + 1) p *
      (cc (k + 1) * (zPow (k + 1) p).re + cs (k + 1) * (zPow (k + 1) p).im)

private noncomputable def harmExtU (N : ℕ) (c0 : ℝ) (cc cs : ℕ → ℝ) (p : ℝ × ℝ) : ℝ :=
  if rSq p ≤ (1 / 2 : ℝ) ^ 2 then 0 else harmExtUN N c0 cc cs p

private lemma contDiffOn_harmExtUN (N : ℕ) (c0 : ℝ) (cc cs : ℕ → ℝ) :
    ContDiffOn ℝ 1 (harmExtUN N c0 cc cs) {p : ℝ × ℝ | 0 < rSq p} := by
  let Ppos : Set (ℝ × ℝ) := {p | 0 < rSq p}
  have hrSq_cd : ContDiff ℝ 1 rSq := (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hzPow_cd : ∀ m : ℕ, ContDiff ℝ 1 (zPow m) := fun m => by
    unfold zPow
    have h1 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.1 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    have h2 : ContDiff ℝ 1 (fun p : ℝ × ℝ => (p.2 : ℂ)) :=
      Complex.ofRealCLM.contDiff.comp contDiff_snd
    exact (h1.add (h2.mul contDiff_const)).pow m
  have h4r : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => 4 * rSq p) Ppos :=
    contDiffOn_const.mul hrSq_cd.contDiffOn
  have h4r_ne : ∀ p ∈ Ppos, 4 * rSq p ≠ 0 := fun p hp => by
    simp only [Ppos, Set.mem_ofPred_eq] at hp; linarith
  have h0 : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => c0 * (Real.log (4 * rSq p) / (2 * Real.log 2)))
      Ppos :=
    contDiffOn_const.mul ((h4r.log h4r_ne).div_const _)
  have hsum : ContDiffOn ℝ 1 (fun p : ℝ × ℝ => ∑ k ∈ Finset.range N, radHarm (k + 1) p *
      (cc (k + 1) * (zPow (k + 1) p).re + cs (k + 1) * (zPow (k + 1) p).im)) Ppos := by
    refine ContDiffOn.sum fun k _ => ?_
    have hrad : ContDiffOn ℝ 1 (radHarm (k + 1)) Ppos :=
      (contDiffOn_const.sub ((h4r.inv h4r_ne).pow (k + 1))).div_const _
    have hre : ContDiff ℝ 1 (fun p : ℝ × ℝ => (zPow (k + 1) p).re) :=
      Complex.reCLM.contDiff.comp (hzPow_cd (k + 1))
    have him : ContDiff ℝ 1 (fun p : ℝ × ℝ => (zPow (k + 1) p).im) :=
      Complex.imCLM.contDiff.comp (hzPow_cd (k + 1))
    have htrig : ContDiffOn ℝ 1 (fun p : ℝ × ℝ =>
        cc (k + 1) * (zPow (k + 1) p).re + cs (k + 1) * (zPow (k + 1) p).im) Ppos :=
      (contDiffOn_const.mul hre.contDiffOn).add (contDiffOn_const.mul him.contDiffOn)
    exact hrad.mul htrig
  exact h0.add hsum

private lemma harmExtUN_half (N : ℕ) (c0 : ℝ) (cc cs : ℕ → ℝ) {p : ℝ × ℝ}
    (hp : rSq p = (1 / 2 : ℝ) ^ 2) : harmExtUN N c0 cc cs p = 0 := by
  simp only [harmExtUN, radHarm, hp]
  have h4 : (4 : ℝ) * (1 / 2 : ℝ) ^ 2 = 1 := by norm_num
  rw [h4, Real.log_one, zero_div, mul_zero, zero_add]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [inv_one, one_pow, sub_self, zero_div, zero_mul]

private lemma continuousOn_harmExtU (N : ℕ) (c0 : ℝ) (cc cs : ℕ → ℝ) :
    ContinuousOn (harmExtU N c0 cc cs) (closedDisc 1) := by
  let Acl : Set (ℝ × ℝ) := {p | (1 / 2 : ℝ) ^ 2 ≤ rSq p ∧ rSq p ≤ 1}
  have hAcl_sub : Acl ⊆ {p : ℝ × ℝ | 0 < rSq p} := fun p hp => by
    simp only [Set.mem_ofPred_eq]; linarith [hp.1]
  have hAcl_closed : IsClosed Acl :=
    (isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have hunion : closedDisc 1 = closedDisc (1 / 2) ∪ Acl := by
    ext p
    simp only [closedDisc, Acl, rSq, Set.mem_union, Set.mem_ofPred_eq]
    constructor
    · intro h
      rcases le_or_gt (p.1 ^ 2 + p.2 ^ 2) ((1 / 2 : ℝ) ^ 2) with h1 | h2
      · exact Or.inl h1
      · exact Or.inr ⟨h2.le, by linarith⟩
    · rintro (h | ⟨_, h⟩) <;> linarith
  rw [hunion]
  refine ContinuousOn.union_of_isClosed ?_ ?_ (isClosed_closedDisc (1 / 2)) hAcl_closed
  · refine (continuousOn_const (c := (0 : ℝ))).congr fun p hp => ?_
    have hp' : rSq p ≤ (1 / 2 : ℝ) ^ 2 := hp
    dsimp only [harmExtU]; exact if_pos hp'
  · refine ((contDiffOn_harmExtUN N c0 cc cs).continuousOn.mono hAcl_sub).congr fun p hp => ?_
    dsimp only [harmExtU]
    split_ifs with hle
    · exact (harmExtUN_half N c0 cc cs (le_antisymm hle hp.1)).symm
    · rfl

private lemma gradSq_harmExtU_props (N : ℕ) (c0 : ℝ) (cc cs : ℕ → ℝ) :
    ContDiffOn ℝ 1 (harmExtU N c0 cc cs) openAnnulus ∧
    ContinuousOn (gradSq (harmExtUN N c0 cc cs))
      {p : ℝ × ℝ | (1 / 2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 1} ∧
    IntegrableOn (gradSq (harmExtU N c0 cc cs)) (openDisc 1) ∧
    ∫ p in openDisc 1, gradSq (harmExtU N c0 cc cs) p =
      ∫ p in openAnnulus, gradSq (harmExtUN N c0 cc cs) p := by
  let UN := harmExtUN N c0 cc cs
  let uN := harmExtU N c0 cc cs
  let Ppos : Set (ℝ × ℝ) := {p | 0 < rSq p}
  let Acl : Set (ℝ × ℝ) := {p | (1 / 2 : ℝ) ^ 2 ≤ p.1 ^ 2 + p.2 ^ 2 ∧ p.1 ^ 2 + p.2 ^ 2 ≤ 1}
  have hPpos_open : IsOpen Ppos :=
    isOpen_lt continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))
  have hUN_cd : ContDiffOn ℝ 1 UN Ppos := contDiffOn_harmExtUN N c0 cc cs
  have hann_sub_Ppos : openAnnulus ⊆ Ppos := fun p hp => by
    simp only [openAnnulus, Ppos, rSq, Set.mem_ofPred_eq] at hp ⊢; linarith [hp.1]
  have hAcl_sub : Acl ⊆ Ppos := fun p hp => by
    simp only [Acl, Ppos, rSq, Set.mem_ofPred_eq] at hp ⊢; linarith [hp.1]
  have huN_cd : ContDiffOn ℝ 1 uN openAnnulus := by
    refine (hUN_cd.mono hann_sub_Ppos).congr fun p hp => ?_
    have hp' : ¬rSq p ≤ (1 / 2 : ℝ) ^ 2 := not_le.mpr hp.1
    dsimp only [uN, harmExtU]; exact if_neg hp'
  have hgrad_UN_cont : ContinuousOn (gradSq UN) Acl := by
    have hfderiv_cont : ContinuousOn (fderiv ℝ UN) Ppos :=
      hUN_cd.continuousOn_fderiv_of_isOpen hPpos_open le_rfl
    have heq : Set.EqOn (gradSq UN)
        (fun p => (fderiv ℝ UN p (1, 0)) ^ 2 + (fderiv ℝ UN p (0, 1)) ^ 2) Ppos := by
      intro p hp
      have hfd : HasFDerivAt UN (fderiv ℝ UN p) p :=
        ((hUN_cd.differentiableOn one_ne_zero).differentiableAt
          (hPpos_open.mem_nhds hp)).hasFDerivAt
      exact gradSq_eq_of_hasFDerivAt hfd
    have hcont_P : ContinuousOn
        (fun p => (fderiv ℝ UN p (1, 0)) ^ 2 + (fderiv ℝ UN p (0, 1)) ^ 2) Ppos :=
      ((hfderiv_cont.clm_apply continuousOn_const).pow 2).add
        ((hfderiv_cont.clm_apply continuousOn_const).pow 2)
    exact (hcont_P.congr heq).mono hAcl_sub
  have hgrad_ann : Set.EqOn (gradSq uN) (gradSq UN) openAnnulus := by
    intro p hp
    have heq_nhds : uN =ᶠ[𝓝 p] UN := by
      filter_upwards [isOpen_openAnnulus.mem_nhds hp] with q hq
      have hq' : ¬rSq q ≤ (1 / 2 : ℝ) ^ 2 := not_le.mpr hq.1
      dsimp only [uN, harmExtU]; exact if_neg hq'
    have hfd_UN : HasFDerivAt UN (fderiv ℝ UN p) p :=
      ((hUN_cd.differentiableOn one_ne_zero).differentiableAt
        (hPpos_open.mem_nhds (hann_sub_Ppos hp))).hasFDerivAt
    have hfd_uN : HasFDerivAt uN (fderiv ℝ UN p) p := hfd_UN.congr_of_eventuallyEq heq_nhds
    rw [gradSq_eq_of_hasFDerivAt hfd_uN, gradSq_eq_of_hasFDerivAt hfd_UN]
  have hgrad_inner : Set.EqOn (gradSq uN) (fun _ => (0 : ℝ)) (openDisc (1 / 2)) := by
    intro p hp
    have heq_nhds : uN =ᶠ[𝓝 p] fun _ => (0 : ℝ) := by
      filter_upwards [(isOpen_openDisc (1 / 2)).mem_nhds hp] with q hq
      have hq' : rSq q ≤ (1 / 2 : ℝ) ^ 2 := le_of_lt hq
      dsimp only [uN, harmExtU]; exact if_pos hq'
    have hfd : HasFDerivAt uN (0 : ℝ × ℝ →L[ℝ] ℝ) p :=
      (hasFDerivAt_const (0 : ℝ) p).congr_of_eventuallyEq heq_nhds
    rw [gradSq_eq_of_hasFDerivAt hfd]; simp
  have hAcl_closed : IsClosed Acl :=
    (isClosed_le continuous_const ((continuous_fst.pow 2).add (continuous_snd.pow 2))).inter
      (isClosed_le ((continuous_fst.pow 2).add (continuous_snd.pow 2)) continuous_const)
  have hAcl_comp : IsCompact Acl :=
    (isCompact_closedDisc 1).of_isClosed_subset hAcl_closed fun p hp => by
      simp only [closedDisc, Set.mem_ofPred_eq]; linarith [hp.2]
  have hint_ann_UN : IntegrableOn (gradSq UN) openAnnulus :=
    (hgrad_UN_cont.integrableOn_compact hAcl_comp).mono_set fun p hp => ⟨hp.1.le, hp.2.le⟩
  have hint_ann_uN : IntegrableOn (gradSq uN) openAnnulus :=
    hint_ann_UN.congr_fun (fun p hp => (hgrad_ann hp).symm) isOpen_openAnnulus.measurableSet
  have hint_inner_uN : IntegrableOn (gradSq uN) (openDisc (1 / 2)) :=
    (integrableOn_zero (μ := volume) (s := openDisc (1 / 2))).congr_fun
      (fun p hp => (hgrad_inner hp).symm) (isOpen_openDisc (1 / 2)).measurableSet
  have hint_disc : IntegrableOn (gradSq uN) (openDisc 1) :=
    (hint_inner_uN.union hint_ann_uN).congr_set_ae openDisc_ae_eq_union
  have hdisj : Disjoint (openDisc (1 / 2)) openAnnulus := by
    rw [Set.disjoint_left]; intro p hp1 hp2
    simp only [openDisc, openAnnulus, Set.mem_ofPred_eq] at hp1 hp2
    linarith [hp2.1]
  have hdisc_eq_ann : ∫ p in openDisc 1, gradSq uN p = ∫ p in openAnnulus, gradSq UN p := by
    have hset : ∫ p in openDisc 1, gradSq uN p =
        ∫ p in (openDisc (1 / 2) : Set (ℝ × ℝ)) ∪ openAnnulus, gradSq uN p :=
      setIntegral_congr_set openDisc_ae_eq_union
    rw [hset,
      setIntegral_union hdisj isOpen_openAnnulus.measurableSet hint_inner_uN hint_ann_uN,
      setIntegral_congr_fun (isOpen_openDisc (1 / 2)).measurableSet hgrad_inner,
      integral_zero, zero_add,
      setIntegral_congr_fun isOpen_openAnnulus.measurableSet hgrad_ann]
  exact ⟨huN_cd, hgrad_UN_cont, hint_disc, hdisc_eq_ann⟩

private lemma hasDerivAt_finset_sum {ι : Type*} (s : Finset ι) (f f' : ι → ℝ → ℝ) (x : ℝ)
    (h : ∀ i ∈ s, HasDerivAt (f i) (f' i x) x) :
    HasDerivAt (fun y => ∑ i ∈ s, f i y) (∑ i ∈ s, f' i x) x := by
  classical
  induction s using Finset.induction with
  | empty => simpa using hasDerivAt_const x (0 : ℝ)
  | @insert a t ha ih =>
    simp only [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a t)).add
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private lemma energy_harmExtUN (N : ℕ) (c0 : ℝ) (cc cs : ℕ → ℝ) :
    ∫ p in openAnnulus, gradSq (harmExtUN N c0 cc cs) p =
      (2 * Real.pi / Real.log 2) * c0 ^ 2 +
        ∑ k ∈ Finset.range N, wk1 k * (cc (k + 1) ^ 2 + cs (k + 1) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let UN := harmExtUN N c0 cc cs
  have hUN_cd_ann : ContDiffOn ℝ 1 UN openAnnulus :=
    (contDiffOn_harmExtUN N c0 cc cs).mono fun p hp => by
      simp only [openAnnulus, rSq, Set.mem_ofPred_eq] at hp ⊢; linarith [hp.1]
  have hgrad_UN_cont := (gradSq_harmExtU_props N c0 cc cs).2.1
  have hann_set : openAnnulus =
      {p : ℝ × ℝ | ∃ r ∈ Set.Ioo (1 / 2 : ℝ) 1, p.1 ^ 2 + p.2 ^ 2 = r ^ 2} := by
    ext p
    simp only [openAnnulus, Set.mem_ofPred_eq, Set.mem_Ioo]
    constructor
    · rintro ⟨h1, h2⟩
      refine ⟨Real.sqrt (p.1 ^ 2 + p.2 ^ 2), ⟨?_, ?_⟩, (Real.sq_sqrt (by positivity)).symm⟩
      · rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 2)]
        exact Real.sqrt_lt_sqrt (by positivity) h1
      · rw [← Real.sqrt_one]
        exact Real.sqrt_lt_sqrt (by positivity) h2
    · rintro ⟨r, ⟨hr1, hr2⟩, hsq⟩
      rw [hsq]; exact ⟨by nlinarith, by nlinarith⟩
  rw [hann_set, integral_annulus_polar_general (by norm_num) (by norm_num)
    (by simpa only [one_pow] using hgrad_UN_cont)
    measurableSet_Ioo Set.Ioo_subset_Icc_self]
  have hUN_polar : ∀ (ρ : ℝ) (φ : ℝ), 0 < ρ →
      UN (ρ * Real.cos φ, ρ * Real.sin φ) =
        c0 * (Real.log (4 * ρ ^ 2) / (2 * Real.log 2)) +
          ∑ k ∈ Finset.range N, phiK (k + 1) ρ *
            (cc (k + 1) * Real.cos (((k : ℝ) + 1) * φ) +
              cs (k + 1) * Real.sin (((k : ℝ) + 1) * φ)) := by
    intro ρ φ hρ
    simp only [UN, harmExtUN]
    have hsq : rSq (ρ * Real.cos φ, ρ * Real.sin φ) = ρ ^ 2 := by
      unfold rSq; have := Real.sin_sq_add_cos_sq φ; nlinarith
    rw [hsq]
    congr 1
    refine Finset.sum_congr rfl fun k _ => ?_
    have hz := zPow_polar (k + 1) ρ φ
    simp only [Nat.cast_add, Nat.cast_one] at hz
    rw [hz.1, hz.2, ← radHarm_mul_pow_polar (k + 1) hρ φ]
    ring
  have hinner_eq : ∀ r ∈ Set.Ioo (1 / 2 : ℝ) 1,
      r * ∫ θ in fullCircle, gradSq UN (r * Real.cos θ, r * Real.sin θ) =
        2 * Real.pi * c0 ^ 2 * (r * ((r * Real.log 2)⁻¹) ^ 2) +
          ∑ k ∈ Finset.range N, Real.pi * (cc (k + 1) ^ 2 + cs (k + 1) ^ 2) *
            (r * phiKDeriv (k + 1) r ^ 2 +
              ((k : ℝ) + 1) ^ 2 * r⁻¹ * phiK (k + 1) r ^ 2) := by
    intro r hr
    have hr0 : 0 < r := lt_trans (by norm_num) hr.1
    have hpoint : ∀ θ : ℝ, r * gradSq UN (r * Real.cos θ, r * Real.sin θ) =
        r * (c0 * (r * Real.log 2)⁻¹ + ∑ k ∈ Finset.range N,
            (phiKDeriv (k + 1) r * cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ) +
              phiKDeriv (k + 1) r * cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ))) ^ 2 +
          r⁻¹ * (0 + ∑ k ∈ Finset.range N,
            ((((k : ℝ) + 1) * phiK (k + 1) r * cs (k + 1)) * Real.cos (((k : ℝ) + 1) * θ) +
              (-(((k : ℝ) + 1) * phiK (k + 1) r * cc (k + 1))) *
                Real.sin (((k : ℝ) + 1) * θ))) ^ 2 := by
      intro θ
      have hgp := gradSq_polar hUN_cd_ann hr.1 hr.2 θ
      dsimp only at hgp
      rcases hgp with ⟨hdr, hdth, hgrad_eq⟩
      have hdr_val : HasDerivAt (fun ρ => UN (ρ * Real.cos θ, ρ * Real.sin θ))
          (c0 * (r * Real.log 2)⁻¹ + ∑ k ∈ Finset.range N,
            (phiKDeriv (k + 1) r * cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ) +
              phiKDeriv (k + 1) r * cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ))) r := by
        have heq_r : (fun ρ => UN (ρ * Real.cos θ, ρ * Real.sin θ)) =ᶠ[𝓝 r]
            fun ρ => c0 * (Real.log (4 * ρ ^ 2) / (2 * Real.log 2)) +
              ∑ k ∈ Finset.range N, phiK (k + 1) ρ *
                (cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ) +
                  cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ)) := by
          filter_upwards [isOpen_Ioi.mem_nhds hr0] with ρ hρ
          exact hUN_polar ρ θ hρ
        have hd0 : HasDerivAt (fun ρ => c0 * (Real.log (4 * ρ ^ 2) / (2 * Real.log 2)))
            (c0 * (r * Real.log 2)⁻¹) r := by
          have h := ((((hasDerivAt_pow 2 r).const_mul 4).log (by positivity)).div_const
            (2 * Real.log 2)).const_mul c0
          exact h.congr_deriv (by
            norm_num
            field_simp [hr0.ne', hlog2.ne']
            exact Or.inl trivial)
        have hds : HasDerivAt (fun ρ => ∑ k ∈ Finset.range N, phiK (k + 1) ρ *
            (cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ) +
              cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ)))
            (∑ k ∈ Finset.range N,
              (phiKDeriv (k + 1) r * cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ) +
                phiKDeriv (k + 1) r * cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ))) r := by
          refine hasDerivAt_finset_sum (Finset.range N)
            (fun k ρ => phiK (k + 1) ρ * (cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ) +
              cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ)))
            (fun k ρ => phiKDeriv (k + 1) ρ * cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ) +
              phiKDeriv (k + 1) ρ * cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ)) r fun k _ => ?_
          exact ((hasDerivAt_phiK (Nat.succ_pos k) hr0).mul_const _).congr_deriv (by ring)
        exact (hd0.add hds).congr_of_eventuallyEq heq_r
      have hdth_val : HasDerivAt (fun φ => UN (r * Real.cos φ, r * Real.sin φ))
          (0 + ∑ k ∈ Finset.range N,
            ((((k : ℝ) + 1) * phiK (k + 1) r * cs (k + 1)) * Real.cos (((k : ℝ) + 1) * θ) +
              (-(((k : ℝ) + 1) * phiK (k + 1) r * cc (k + 1))) *
                Real.sin (((k : ℝ) + 1) * θ))) θ := by
        have heq_th : (fun φ => UN (r * Real.cos φ, r * Real.sin φ)) =
            fun φ => c0 * (Real.log (4 * r ^ 2) / (2 * Real.log 2)) +
              ∑ k ∈ Finset.range N, phiK (k + 1) r *
                (cc (k + 1) * Real.cos (((k : ℝ) + 1) * φ) +
                  cs (k + 1) * Real.sin (((k : ℝ) + 1) * φ)) := by
          funext φ; exact hUN_polar r φ hr0
        rw [heq_th]
        refine (hasDerivAt_const θ _).add (hasDerivAt_finset_sum (Finset.range N)
          (fun k φ => phiK (k + 1) r * (cc (k + 1) * Real.cos (((k : ℝ) + 1) * φ) +
            cs (k + 1) * Real.sin (((k : ℝ) + 1) * φ)))
          (fun k φ => (((k : ℝ) + 1) * phiK (k + 1) r * cs (k + 1)) *
              Real.cos (((k : ℝ) + 1) * φ) +
            (-(((k : ℝ) + 1) * phiK (k + 1) r * cc (k + 1))) *
              Real.sin (((k : ℝ) + 1) * φ)) θ fun k _ => ?_)
        have hc := ((Real.hasDerivAt_cos (((k : ℝ) + 1) * θ)).comp θ
          ((hasDerivAt_id θ).const_mul ((k : ℝ) + 1))).const_mul (cc (k + 1))
        have hs := ((Real.hasDerivAt_sin (((k : ℝ) + 1) * θ)).comp θ
          ((hasDerivAt_id θ).const_mul ((k : ℝ) + 1))).const_mul (cs (k + 1))
        exact ((hc.add hs).const_mul (phiK (k + 1) r)).congr_deriv (by ring)
      rw [hgrad_eq, hdr.unique hdr_val, hdth.unique hdth_val]
    rw [← integral_const_mul]
    simp_rw [hpoint]
    have hcont_r : Continuous (fun θ : ℝ =>
        r * (c0 * (r * Real.log 2)⁻¹ + ∑ k ∈ Finset.range N,
          (phiKDeriv (k + 1) r * cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ) +
            phiKDeriv (k + 1) r * cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ))) ^ 2) :=
      continuous_const.mul ((continuous_const.add (continuous_finsetSum _ fun k _ =>
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))))).pow 2)
    have hcont_th : Continuous (fun θ : ℝ =>
        r⁻¹ * (0 + ∑ k ∈ Finset.range N,
          ((((k : ℝ) + 1) * phiK (k + 1) r * cs (k + 1)) * Real.cos (((k : ℝ) + 1) * θ) +
            (-(((k : ℝ) + 1) * phiK (k + 1) r * cc (k + 1))) *
              Real.sin (((k : ℝ) + 1) * θ))) ^ 2) :=
      continuous_const.mul ((continuous_const.add (continuous_finsetSum _ fun k _ =>
        (continuous_const.mul (Real.continuous_cos.comp
          (continuous_const.mul continuous_id))).add
        (continuous_const.mul (Real.continuous_sin.comp
          (continuous_const.mul continuous_id))))).pow 2)
    rw [integral_add (hcont_r.continuousOn.integrableOn_compact isCompact_fullCircle)
        (hcont_th.continuousOn.integrableOn_compact isCompact_fullCircle),
      integral_const_mul, integral_const_mul]
    have h1 := integral_trigPoly_sq N (c0 * (r * Real.log 2)⁻¹)
      (fun m => phiKDeriv m r * cc m) (fun m => phiKDeriv m r * cs m)
    have h2 := integral_trigPoly_sq N 0
      (fun m => (m : ℝ) * phiK m r * cs m) (fun m => -((m : ℝ) * phiK m r * cc m))
    simp only [Nat.cast_add, Nat.cast_one] at h1 h2
    rw [h1, h2]
    rw [mul_add, zero_pow two_ne_zero, mul_zero, zero_add,
      ← mul_assoc r Real.pi, ← mul_assoc r⁻¹ Real.pi,
      Finset.mul_sum, Finset.mul_sum, add_assoc, ← Finset.sum_add_distrib]
    congr 1
    · ring
    · refine Finset.sum_congr rfl fun k _ => ?_; ring
  rw [setIntegral_congr_fun measurableSet_Ioo hinner_eq]
  have hcont0 : ContinuousOn (fun r : ℝ => 2 * Real.pi * c0 ^ 2 * (r * ((r * Real.log 2)⁻¹) ^ 2))
      (Set.Icc (1 / 2 : ℝ) 1) :=
    continuousOn_const.mul (continuousOn_id.mul
      (((continuousOn_id.mul continuousOn_const).inv₀ fun r hr =>
        mul_ne_zero (by dsimp only [id]; linarith [hr.1]) hlog2.ne').pow 2))
  have hcontk : ∀ k : ℕ, ContinuousOn (fun r : ℝ =>
      Real.pi * (cc (k + 1) ^ 2 + cs (k + 1) ^ 2) *
        (r * phiKDeriv (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * phiK (k + 1) r ^ 2))
      (Set.Icc (1 / 2 : ℝ) 1) := fun k => by
    have hinv : ContinuousOn (fun r : ℝ => r⁻¹) (Set.Icc (1 / 2 : ℝ) 1) :=
      continuousOn_id.inv₀ fun r hr => by dsimp only [id]; linarith [hr.1]
    have hphi_c : ContinuousOn (phiK (k + 1)) (Set.Icc (1 / 2 : ℝ) 1) :=
      ((continuousOn_id.pow (k + 1)).sub (continuousOn_const.mul (hinv.pow (k + 1)))).div_const _
    have hd_c : ContinuousOn (phiKDeriv (k + 1)) (Set.Icc (1 / 2 : ℝ) 1) :=
      (continuousOn_const.mul ((continuousOn_id.pow k).add
        (continuousOn_const.mul (hinv.pow (k + 2))))).div_const _
    exact continuousOn_const.mul ((continuousOn_id.mul (hd_c.pow 2)).add
      ((continuousOn_const.mul hinv).mul (hphi_c.pow 2)))
  have hint0 : IntegrableOn
      (fun r : ℝ => 2 * Real.pi * c0 ^ 2 * (r * ((r * Real.log 2)⁻¹) ^ 2))
      (Set.Ioo (1 / 2 : ℝ) 1) :=
    (hcont0.integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  have hintk : ∀ k ∈ Finset.range N, IntegrableOn (fun r : ℝ =>
      Real.pi * (cc (k + 1) ^ 2 + cs (k + 1) ^ 2) *
        (r * phiKDeriv (k + 1) r ^ 2 + ((k : ℝ) + 1) ^ 2 * r⁻¹ * phiK (k + 1) r ^ 2))
      (Set.Ioo (1 / 2 : ℝ) 1) := fun k _ =>
    ((hcontk k).integrableOn_compact isCompact_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [integral_add hint0 (integrable_finsetSum _ hintk), integral_const_mul,
    integral_phi0_energy, integral_finsetSum _ hintk]
  congr 1
  · ring
  · refine Finset.sum_congr rfl fun k _ => ?_
    rw [integral_const_mul]
    have hk := integral_phiK_energy (Nat.succ_pos k)
    push_cast at hk
    rw [hk]
    unfold wk1; ring

/-- Explicit `C¹` harmonic extension of a finite trigonometric polynomial `fN` on `∂𝔻₁` with
boundary value `0` on `cl(𝔻_{1/2})`, proving admissibility and exact Dirichlet energy. -/
private lemma harmonic_extension_admissible_and_energy
    {E : Set ℝ} (N : ℕ) (c0 : ℝ) (cc cs : ℕ → ℝ)
    (hbound : ∀ θ ∈ E, 1 ≤ c0 + ∑ k ∈ Finset.range N,
      (cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ) + cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ))) :
    ∃ u : ℝ × ℝ → ℝ, IsAdmissibleCap1 E u ∧
      ∫ p in openDisc 1, gradSq u p =
        (2 * Real.pi / Real.log 2) * c0 ^ 2 +
          ∑ k ∈ Finset.range N, wk1 k * (cc (k + 1) ^ 2 + cs (k + 1) ^ 2) := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  rcases gradSq_harmExtU_props N c0 cc cs with ⟨huN_cd, _, hint_disc, hdisc_eq_ann⟩
  refine ⟨harmExtU N c0 cc cs,
    ⟨continuousOn_harmExtU N c0 cc cs, huN_cd, hint_disc, ?_, ?_⟩,
    hdisc_eq_ann.trans (energy_harmExtUN N c0 cc cs)⟩
  · intro p hp
    have hp' : rSq p ≤ (1 / 2 : ℝ) ^ 2 := hp
    dsimp only [harmExtU]; exact if_pos hp'
  · intro θ hθ
    have hsq : rSq (Real.cos θ, Real.sin θ) = 1 := by
      unfold rSq; have := Real.sin_sq_add_cos_sq θ; linarith
    have hu_val : harmExtU N c0 cc cs (Real.cos θ, Real.sin θ) = c0 + ∑ k ∈ Finset.range N,
        (cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ) +
          cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ)) := by
      have hnot : ¬rSq (Real.cos θ, Real.sin θ) ≤ (1 / 2 : ℝ) ^ 2 := by rw [hsq]; norm_num
      dsimp only [harmExtU]; rw [if_neg hnot]
      dsimp only [harmExtUN]; rw [hsq]
      have h4 : Real.log (4 * 1) / (2 * Real.log 2) = 1 := by
        rw [mul_one, show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]
        push_cast; field_simp [hlog2.ne']
      rw [h4, mul_one]
      congr 1
      refine Finset.sum_congr rfl fun k _ => ?_
      have hrad1 : radHarm (k + 1) (Real.cos θ, Real.sin θ) = 1 := by
        unfold radHarm
        rw [hsq, mul_one, show (4 : ℝ)⁻¹ = 1 / 4 by norm_num]
        exact div_self (denomK_pos (Nat.succ_pos k)).ne'
      have hz := zPow_polar (k + 1) 1 θ
      simp only [one_mul, one_pow, Nat.cast_add, Nat.cast_one] at hz
      rw [hrad1, one_mul, hz.1, hz.2]
    rw [hu_val]
    exact hbound θ hθ

private lemma Cap1_le_capFromEnergy_energy1 {E : Set ℝ} (hE : IsCompact E)
    (hE_sub : E ⊆ fullCircle) (hE_ne : E.Nonempty) :
    Cap1 E ≤ capFromEnergy energy1 E := by
  by_cases hcap_pos : 0 < Cap1 E
  · set S_E : Set (ProbabilityMeasure ℝ) := {μ | (μ : Measure ℝ) Eᶜ = 0}
    have hS_comp : IsCompact S_E := isCompact_probMeasures_supp hE
    obtain ⟨θ_init, hθ_init⟩ := hE_ne
    have hS_ne : S_E.Nonempty := by
      let δ : ProbabilityMeasure ℝ := ⟨Measure.dirac θ_init, ⟨by simp⟩⟩
      refine ⟨δ, ?_⟩
      change Measure.dirac θ_init Eᶜ = 0
      rw [Measure.dirac_apply' _ hE.isClosed.measurableSet.compl,
        Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hθ_init)]
    -- For every N, pick a minimizer μN ∈ S_E of I1Global N and bound I1Global N μN ≤ (Cap1 E)⁻¹
    have hex_min : ∀ N : ℕ, ∃ μN ∈ S_E, I1Global N μN ≤ (Cap1 E)⁻¹ := by
      intro N
      obtain ⟨μN, hμN_mem, hμN_min⟩ :=
        hS_comp.exists_isMinOn hS_ne (continuous_I1Global N).continuousOn
      refine ⟨μN, hμN_mem, ?_⟩
      set mN : ℝ := I1Global N μN
      have hmN_pos : 0 < mN := I1Global_pos N μN
      let c0 : ℝ := mN⁻¹ * (Real.log 2 / (2 * Real.pi))
      let cc : ℕ → ℝ := fun m => mN⁻¹ * (wk1 (m - 1))⁻¹ * gCos μN m
      let cs : ℕ → ℝ := fun m => mN⁻¹ * (wk1 (m - 1))⁻¹ * gSin μN m
      -- First-order optimality: trig polynomial fN ≥ 1 on E
      have hopt : ∀ θ₀ ∈ E, 1 ≤ c0 + ∑ k ∈ Finset.range N,
          (cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ₀) +
            cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ₀)) := by
        intro θ₀ hθ₀
        set fval : ℝ := c0 + ∑ k ∈ Finset.range N,
          (cc (k + 1) * Real.cos (((k : ℝ) + 1) * θ₀) +
            cs (k + 1) * Real.sin (((k : ℝ) + 1) * θ₀))
        set Q : ℝ := ∑ k ∈ Finset.range N, (wk1 k)⁻¹ *
          ((Real.cos (((k : ℝ) + 1) * θ₀) - gCos μN (k + 1)) ^ 2 +
            (Real.sin (((k : ℝ) + 1) * θ₀) - gSin μN (k + 1)) ^ 2)
        have hQ_nn : 0 ≤ Q := Finset.sum_nonneg fun k _ =>
          mul_nonneg (inv_nonneg.mpr (wk1_pos k).le) (by positivity)
        have hvar : ∀ t : ℝ, 0 < t → t < 1 →
            0 ≤ 2 * mN * (fval - 1) + t * Q := by
          intro t ht0 ht1
          let νt : Measure ℝ := ENNReal.ofReal (1 - t) • (μN : Measure ℝ) +
            ENNReal.ofReal t • Measure.dirac θ₀
          have hprob : IsProbabilityMeasure νt := ⟨by
            simp only [νt, Measure.add_apply, Measure.smul_apply, smul_eq_mul, measure_univ,
              mul_one]
            rw [← ENNReal.ofReal_add (by linarith) ht0.le, show 1 - t + t = 1 by ring,
              ENNReal.ofReal_one]⟩
          let pt : ProbabilityMeasure ℝ := ⟨νt, hprob⟩
          have hpt_mem : pt ∈ S_E := by
            change νt Eᶜ = 0
            have hμN_c : (μN : Measure ℝ) Eᶜ = 0 := hμN_mem
            have hdir : Measure.dirac θ₀ Eᶜ = 0 := by
              rw [Measure.dirac_apply' _ hE.isClosed.measurableSet.compl,
                Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hθ₀)]
            simp [νt, hμN_c, hdir]
          have hmin_t : mN ≤ I1Global N pt := hμN_min hpt_mem
          have hgCos_t : ∀ k : ℕ, gCos pt (k + 1) =
              (1 - t) * gCos μN (k + 1) + t * Real.cos (((k : ℝ) + 1) * θ₀) := by
            intro k
            unfold gCos
            have hfin1 : IsFiniteMeasure (ENNReal.ofReal (1 - t) • (μN : Measure ℝ)) := ⟨by
              rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
              exact ENNReal.ofReal_lt_top⟩
            have hfin2 : IsFiniteMeasure (ENNReal.ofReal t • Measure.dirac θ₀) := ⟨by
              rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
              exact ENNReal.ofReal_lt_top⟩
            have hi1 : Integrable (fun θ => cosBCF (k + 1) θ)
                (ENNReal.ofReal (1 - t) • (μN : Measure ℝ)) :=
              Integrable.of_bound (cosBCF (k + 1)).continuous.aestronglyMeasurable 1
                (ae_of_all _ fun θ => by
                  change ‖Real.cos (((k + 1 : ℕ) : ℝ) * θ)‖ ≤ 1
                  simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
            have hi2 : Integrable (fun θ => cosBCF (k + 1) θ)
                (ENNReal.ofReal t • Measure.dirac θ₀) :=
              Integrable.of_bound (cosBCF (k + 1)).continuous.aestronglyMeasurable 1
                (ae_of_all _ fun θ => by
                  change ‖Real.cos (((k + 1 : ℕ) : ℝ) * θ)‖ ≤ 1
                  simpa [Real.norm_eq_abs] using Real.abs_cos_le_one _)
            change ∫ θ, cosBCF (k + 1) θ ∂νt = _
            rw [show νt = ENNReal.ofReal (1 - t) • (μN : Measure ℝ) +
                ENNReal.ofReal t • Measure.dirac θ₀ from rfl,
              integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
              integral_dirac' _ θ₀ (cosBCF (k + 1)).continuous.stronglyMeasurable,
              ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0.le,
              smul_eq_mul, smul_eq_mul]
            change (1 - t) * ∫ θ, cosBCF (k + 1) θ ∂(μN : Measure ℝ) +
                t * Real.cos (((k + 1 : ℕ) : ℝ) * θ₀) = _
            push_cast; rfl
          have hgSin_t : ∀ k : ℕ, gSin pt (k + 1) =
              (1 - t) * gSin μN (k + 1) + t * Real.sin (((k : ℝ) + 1) * θ₀) := by
            intro k
            unfold gSin
            have hfin1 : IsFiniteMeasure (ENNReal.ofReal (1 - t) • (μN : Measure ℝ)) := ⟨by
              rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
              exact ENNReal.ofReal_lt_top⟩
            have hfin2 : IsFiniteMeasure (ENNReal.ofReal t • Measure.dirac θ₀) := ⟨by
              rw [Measure.smul_apply, smul_eq_mul, measure_univ, mul_one]
              exact ENNReal.ofReal_lt_top⟩
            have hi1 : Integrable (fun θ => sinBCF (k + 1) θ)
                (ENNReal.ofReal (1 - t) • (μN : Measure ℝ)) :=
              Integrable.of_bound (sinBCF (k + 1)).continuous.aestronglyMeasurable 1
                (ae_of_all _ fun θ => by
                  change ‖Real.sin (((k + 1 : ℕ) : ℝ) * θ)‖ ≤ 1
                  simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
            have hi2 : Integrable (fun θ => sinBCF (k + 1) θ)
                (ENNReal.ofReal t • Measure.dirac θ₀) :=
              Integrable.of_bound (sinBCF (k + 1)).continuous.aestronglyMeasurable 1
                (ae_of_all _ fun θ => by
                  change ‖Real.sin (((k + 1 : ℕ) : ℝ) * θ)‖ ≤ 1
                  simpa [Real.norm_eq_abs] using Real.abs_sin_le_one _)
            change ∫ θ, sinBCF (k + 1) θ ∂νt = _
            rw [show νt = ENNReal.ofReal (1 - t) • (μN : Measure ℝ) +
                ENNReal.ofReal t • Measure.dirac θ₀ from rfl,
              integral_add_measure hi1 hi2, integral_smul_measure, integral_smul_measure,
              integral_dirac' _ θ₀ (sinBCF (k + 1)).continuous.stronglyMeasurable,
              ENNReal.toReal_ofReal (by linarith), ENNReal.toReal_ofReal ht0.le,
              smul_eq_mul, smul_eq_mul]
            change (1 - t) * ∫ θ, sinBCF (k + 1) θ ∂(μN : Measure ℝ) +
                t * Real.sin (((k + 1 : ℕ) : ℝ) * θ₀) = _
            push_cast; rfl
          have hdiff_eq : I1Global N pt - mN = 2 * t * mN * (fval - 1) + t ^ 2 * Q := by
            have hmN_fval : mN * fval = Real.log 2 / (2 * Real.pi) +
                ∑ k ∈ Finset.range N, (wk1 k)⁻¹ *
                  (gCos μN (k + 1) * Real.cos (((k : ℝ) + 1) * θ₀) +
                    gSin μN (k + 1) * Real.sin (((k : ℝ) + 1) * θ₀)) := by
              simp only [fval, c0, cc, cs, Nat.add_sub_cancel, mul_add, Finset.mul_sum]
              rw [mul_inv_cancel_left₀ hmN_pos.ne']
              congr 1
              refine Finset.sum_congr rfl fun k _ => ?_
              field_simp [hmN_pos.ne']
            have hsub_sum : I1Global N pt - mN =
                (∑ k ∈ Finset.range N, 2 * t * ((wk1 k)⁻¹ *
                    (gCos μN (k + 1) * Real.cos (((k : ℝ) + 1) * θ₀) +
                      gSin μN (k + 1) * Real.sin (((k : ℝ) + 1) * θ₀)) -
                  (wk1 k)⁻¹ * (gCos μN (k + 1) ^ 2 + gSin μN (k + 1) ^ 2))) +
                (∑ k ∈ Finset.range N, t ^ 2 * ((wk1 k)⁻¹ *
                  ((Real.cos (((k : ℝ) + 1) * θ₀) - gCos μN (k + 1)) ^ 2 +
                    (Real.sin (((k : ℝ) + 1) * θ₀) - gSin μN (k + 1)) ^ 2))) := by
              rw [← Finset.sum_add_distrib]
              simp only [mN, I1Global, hgCos_t, hgSin_t]
              rw [show ∀ a b c : ℝ, (a + b) - (a + c) = b - c by intros; ring,
                ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun k _ => ?_; ring
            rw [hsub_sum, ← Finset.mul_sum, ← Finset.mul_sum, Finset.sum_sub_distrib]
            have hQ_eq : ∑ k ∈ Finset.range N, (wk1 k)⁻¹ *
                ((Real.cos (((k : ℝ) + 1) * θ₀) - gCos μN (k + 1)) ^ 2 +
                  (Real.sin (((k : ℝ) + 1) * θ₀) - gSin μN (k + 1)) ^ 2) = Q := rfl
            rw [hQ_eq]
            have hB : ∑ k ∈ Finset.range N, (wk1 k)⁻¹ *
                (gCos μN (k + 1) * Real.cos (((k : ℝ) + 1) * θ₀) +
                  gSin μN (k + 1) * Real.sin (((k : ℝ) + 1) * θ₀)) =
                mN * fval - Real.log 2 / (2 * Real.pi) := by linarith
            have hA : ∑ k ∈ Finset.range N, (wk1 k)⁻¹ *
                (gCos μN (k + 1) ^ 2 + gSin μN (k + 1) ^ 2) =
                mN - Real.log 2 / (2 * Real.pi) := by
              simp only [mN, I1Global]; ring
            rw [hB, hA]; ring
          have hnn_t : 0 ≤ t * (2 * mN * (fval - 1) + t * Q) := by linarith
          exact nonneg_of_mul_nonneg_right hnn_t ht0
        by_contra hlt
        push Not at hlt
        set t0 : ℝ := min (1 / 2) (mN * (1 - fval) / (Q + 1))
        have ht0_pos : 0 < t0 := lt_min (by norm_num) (div_pos (mul_pos hmN_pos
          (by linarith)) (by linarith))
        have ht0_lt1 : t0 < 1 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
        have hstep := hvar t0 ht0_pos ht0_lt1
        have htQ : t0 * Q < mN * (1 - fval) := by
          have h1 : t0 * (Q + 1) ≤ mN * (1 - fval) := by
            have := mul_le_mul_of_nonneg_right (min_le_right (1 / 2) (mN * (1 - fval) / (Q + 1)))
              (by linarith : 0 ≤ Q + 1)
            rwa [div_mul_cancel₀ _ (by linarith : Q + 1 ≠ 0)] at this
          have h2 : t0 * Q + t0 = t0 * (Q + 1) := by ring
          linarith
        nlinarith
      -- Obtain admissible harmonic extension uN with exact energy mN⁻¹
      obtain ⟨uN, huN_adm, huN_en⟩ := harmonic_extension_admissible_and_energy N c0 cc cs hopt
      have hen_eq : (2 * Real.pi / Real.log 2) * c0 ^ 2 +
          ∑ k ∈ Finset.range N, wk1 k * (cc (k + 1) ^ 2 + cs (k + 1) ^ 2) = mN⁻¹ := by
        have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
        have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
        have hterm0 : (2 * Real.pi / Real.log 2) * c0 ^ 2 =
            mN⁻¹ ^ 2 * (Real.log 2 / (2 * Real.pi)) := by
          simp only [c0]; field_simp [hmN_pos.ne', hlog2, hpi]
        have htermk : ∀ k ∈ Finset.range N,
            wk1 k * (cc (k + 1) ^ 2 + cs (k + 1) ^ 2) =
              mN⁻¹ ^ 2 * ((wk1 k)⁻¹ * (gCos μN (k + 1) ^ 2 + gSin μN (k + 1) ^ 2)) := by
          intro k _
          simp only [cc, cs, Nat.add_sub_cancel]
          field_simp [hmN_pos.ne', (wk1_pos k).ne']
        rw [hterm0, Finset.sum_congr rfl htermk, ← Finset.mul_sum, ← mul_add]
        change mN⁻¹ ^ 2 * mN = mN⁻¹
        field_simp [hmN_pos.ne']
      have hcap_le : Cap1 E ≤ mN⁻¹ := by
        have hbdd : BddBelow {v : ℝ | ∃ u : ℝ × ℝ → ℝ, IsAdmissibleCap1 E u ∧
            v = ∫ p in openDisc 1, gradSq u p} := by
          refine ⟨0, ?_⟩
          rintro v ⟨u, _, rfl⟩
          exact integral_nonneg fun p => gradSq_nonneg u p
        calc Cap1 E ≤ ∫ p in openDisc 1, gradSq uN p :=
              csInf_le hbdd ⟨uN, huN_adm, rfl⟩
          _ = mN⁻¹ := by rw [huN_en, hen_eq]
      exact (le_inv_comm₀ hcap_pos hmN_pos).mp hcap_le
    choose μN hμN_mem hμN_bound using hex_min
    -- Extract a weak* cluster point μStar ∈ S_E
    have hle_princ : Filter.map μN atTop ≤ 𝓟 S_E :=
      Filter.le_principal_iff.mpr (Filter.eventually_map.mpr (Eventually.of_forall hμN_mem))
    obtain ⟨μStar, hμStar_mem, hclust⟩ := hS_comp.exists_clusterPt hle_princ
    have hI1_le : ∀ M : ℕ, I1Global M μStar ≤ (Cap1 E)⁻¹ := by
      intro M
      by_contra hlt
      push Not at hlt
      have hopen : IsOpen ((I1Global M) ⁻¹' Set.Ioi (Cap1 E)⁻¹) :=
        isOpen_Ioi.preimage (continuous_I1Global M)
      have hfreq := (clusterPt_iff_frequently.mp hclust) _ (hopen.mem_nhds hlt)
      rw [Filter.frequently_map] at hfreq
      have hev : ∀ᶠ N in atTop, I1Global M (μN N) ≤ (Cap1 E)⁻¹ :=
        Filter.eventually_atTop.mpr ⟨M, fun N hMN =>
          le_trans (I1Global_mono hMN (μN N)) (hμN_bound N)⟩
      rcases (hfreq.and_eventually hev).exists with ⟨N, hgt, hle⟩
      exact not_lt_of_ge hle hgt
    have he1_le : energy1 (μStar : Measure ℝ) ≤ ENNReal.ofReal (Cap1 E)⁻¹ := by
      rw [energy1_eq_iSup_I1Global hE_sub hμStar_mem]
      exact iSup_le fun M => ENNReal.ofReal_le_ofReal (hI1_le M)
    have hμE_one : (μStar : Measure ℝ) E = 1 := prob_measure_E_eq_one hμStar_mem
    have hS1_ne_top : sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
        v = (μ E) ^ 2 / energy1 μ} ≠ ⊤ := by
      refine ne_top_of_le_ne_top (b := ENNReal.ofReal (2 * Real.pi / Real.log 2))
        ENNReal.ofReal_ne_top (sSup_le ?_)
      rintro v ⟨μ, hfin, hsupp, hpos, rfl⟩
      have hE_eq := measure_eq_fullCircle_of_subset hE_sub hsupp
      rw [hE_eq]; unfold energy1; rw [muModeSq_zero]
      have hfin_m : μ fullCircle ≠ ⊤ := measure_ne_top μ fullCircle
      have hm_pos : 0 < (μ fullCircle).toReal := ENNReal.toReal_pos (hE_eq ▸ hpos).ne' hfin_m
      have hsq_eq : (μ fullCircle) ^ 2 = ENNReal.ofReal ((μ fullCircle).toReal ^ 2) := by
        rw [ENNReal.ofReal_pow hm_pos.le, ENNReal.ofReal_toReal hfin_m]
      calc (μ fullCircle) ^ 2 /
            (ENNReal.ofReal (Real.log 2 / (2 * Real.pi) * (μ fullCircle).toReal ^ 2) + _)
          ≤ (μ fullCircle) ^ 2 /
              ENNReal.ofReal (Real.log 2 / (2 * Real.pi) * (μ fullCircle).toReal ^ 2) :=
            ENNReal.div_le_div_left le_self_add _
        _ = ENNReal.ofReal (2 * Real.pi / Real.log 2) := by
            rw [hsq_eq, ← ENNReal.ofReal_div_of_pos
              (mul_pos (div_pos (Real.log_pos (by norm_num)) (by positivity))
                (sq_pos_of_pos hm_pos))]
            congr 1
            have hne : (μ fullCircle).toReal ^ 2 ≠ 0 := (sq_pos_of_pos hm_pos).ne'
            have hlog2 : Real.log 2 ≠ 0 := (Real.log_pos (by norm_num)).ne'
            have hpi : Real.pi ≠ 0 := Real.pi_pos.ne'
            field_simp
    have hval_ge : ENNReal.ofReal (Cap1 E) ≤
        ((μStar : Measure ℝ) E) ^ 2 / energy1 (μStar : Measure ℝ) := by
      calc ENNReal.ofReal (Cap1 E)
          = 1 / ENNReal.ofReal (Cap1 E)⁻¹ := by
            rw [ENNReal.ofReal_inv_of_pos hcap_pos, one_div, inv_inv]
        _ = ((μStar : Measure ℝ) E) ^ 2 / ENNReal.ofReal (Cap1 E)⁻¹ := by rw [hμE_one, one_pow]
        _ ≤ ((μStar : Measure ℝ) E) ^ 2 / energy1 (μStar : Measure ℝ) :=
            ENNReal.div_le_div_left he1_le _
    unfold capFromEnergy
    have htr := ENNReal.toReal_mono hS1_ne_top
      (le_trans hval_ge (le_sSup ⟨(μStar : Measure ℝ), inferInstance, hμStar_mem,
        by rw [hμE_one]; exact zero_lt_one, rfl⟩))
    rwa [ENNReal.toReal_ofReal hcap_pos.le] at htr
  · push Not at hcap_pos
    exact le_trans hcap_pos (ENNReal.toReal_nonneg)

/-- Exact identity `Cap1 E = capFromEnergy energy1 E` for every compact `E ⊆ [0, 2π]`. -/
private lemma Cap1_eq_capFromEnergy {E : Set ℝ} (hE : IsCompact E) (hE_sub : E ⊆ fullCircle) :
    Cap1 E = capFromEnergy energy1 E := by
  by_cases hE_ne : E.Nonempty
  · exact le_antisymm (Cap1_le_capFromEnergy_energy1 hE hE_sub hE_ne)
      (capFromEnergy_energy1_le_Cap1 E hE_sub)
  · rw [Set.not_nonempty_iff_eq_empty] at hE_ne
    subst hE_ne
    have hcap_e1 : capFromEnergy energy1 ∅ = 0 := by
      unfold capFromEnergy
      have hempty : {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ (∅ : Set ℝ)ᶜ = 0 ∧
          0 < μ ∅ ∧ v = (μ ∅) ^ 2 / energy1 μ} = ∅ := by
        ext v; simp only [Set.mem_ofPred_eq, measure_empty, lt_self_iff_false,
          Set.mem_empty_iff_false, iff_false]; rintro ⟨_, _, _, h, _⟩; exact h
      rw [hempty, sSup_empty, ENNReal.bot_eq_zero, ENNReal.toReal_zero]
    have hcap1 : Cap1 ∅ = 0 := by
      unfold Cap1
      apply le_antisymm
      · have h0_adm : IsAdmissibleCap1 ∅ (fun _ => (0 : ℝ)) := by
          have hgrad0 : gradSq (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
            funext p; unfold gradSq; simp
          refine ⟨continuousOn_const, contDiffOn_const, ?_, fun _ _ => rfl, fun _ h => h.elim⟩
          rw [hgrad0]; exact integrableOn_zero
        have h0_en : ∫ p in openDisc 1, gradSq (fun _ => (0 : ℝ)) p = 0 := by
          have hgrad0 : gradSq (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
            funext p; unfold gradSq; simp
          rw [hgrad0, integral_zero]
        have hbdd : BddBelow {v : ℝ | ∃ u : ℝ × ℝ → ℝ, IsAdmissibleCap1 ∅ u ∧
            v = ∫ p in openDisc 1, gradSq u p} :=
          ⟨0, fun v ⟨u, _, hv⟩ => hv ▸ integral_nonneg fun p => gradSq_nonneg u p⟩
        exact csInf_le hbdd ⟨fun _ => 0, h0_adm, h0_en.symm⟩
      · have hne : {v : ℝ | ∃ u : ℝ × ℝ → ℝ, IsAdmissibleCap1 ∅ u ∧
            v = ∫ p in openDisc 1, gradSq u p}.Nonempty := by
          have hgrad0 : gradSq (fun _ => (0 : ℝ)) = fun _ => (0 : ℝ) := by
            funext p; unfold gradSq; simp
          refine ⟨0, fun _ => 0, ⟨continuousOn_const, contDiffOn_const,
            by rw [hgrad0]; exact integrableOn_zero, fun _ _ => rfl, fun _ h => h.elim⟩,
            by rw [hgrad0, integral_zero]⟩
        refine le_csInf hne ?_
        rintro v ⟨u, _, rfl⟩
        exact integral_nonneg fun p => gradSq_nonneg u p
    rw [hcap1, hcap_e1]

/-! ## Section 7: Final assembly of `OMA.solution` -/

private lemma capFromEnergy_mono_fullCircle {energy : Measure ℝ → ℝ≥0∞} {a0 : ℝ}
    (ha0 : 0 < a0)
    (hdecomp : ∀ μ : Measure ℝ, IsFiniteMeasure μ →
      energy μ = ENNReal.ofReal (a0 * (μ fullCircle).toReal ^ 2) +
        (energy μ - ENNReal.ofReal (a0 * (μ fullCircle).toReal ^ 2)))
    {E : Set ℝ} (hE_sub : E ⊆ fullCircle) :
    capFromEnergy energy E ≤ capFromEnergy energy fullCircle := by
  unfold capFromEnergy
  have hS_sub : {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ Eᶜ = 0 ∧ 0 < μ E ∧
      v = (μ E) ^ 2 / energy μ} ⊆
      {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ fullCircleᶜ = 0 ∧ 0 < μ fullCircle ∧
      v = (μ fullCircle) ^ 2 / energy μ} := by
    rintro v ⟨μ, hfin, hsupp, hpos, rfl⟩
    have hE_eq := measure_eq_fullCircle_of_subset hE_sub hsupp
    refine ⟨μ, hfin, measure_mono_null (Set.compl_subset_compl.mpr hE_sub) hsupp,
      hE_eq ▸ hpos, by rw [hE_eq]⟩
  have hne_top : sSup {v : ℝ≥0∞ | ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ μ fullCircleᶜ = 0 ∧
      0 < μ fullCircle ∧ v = (μ fullCircle) ^ 2 / energy μ} ≠ ⊤ := by
    refine ne_top_of_le_ne_top (b := ENNReal.ofReal a0⁻¹) ENNReal.ofReal_ne_top (sSup_le ?_)
    rintro v ⟨μ, hfin, _, hpos, rfl⟩
    rw [hdecomp μ hfin]
    have hfin_m : μ fullCircle ≠ ⊤ := measure_ne_top μ fullCircle
    have hm_pos : 0 < (μ fullCircle).toReal := ENNReal.toReal_pos hpos.ne' hfin_m
    have hsq_eq : (μ fullCircle) ^ 2 = ENNReal.ofReal ((μ fullCircle).toReal ^ 2) := by
      rw [ENNReal.ofReal_pow hm_pos.le, ENNReal.ofReal_toReal hfin_m]
    calc (μ fullCircle) ^ 2 / (ENNReal.ofReal (a0 * (μ fullCircle).toReal ^ 2) + _)
        ≤ (μ fullCircle) ^ 2 / ENNReal.ofReal (a0 * (μ fullCircle).toReal ^ 2) :=
          ENNReal.div_le_div_left le_self_add _
      _ = ENNReal.ofReal a0⁻¹ := by
          rw [hsq_eq, ← ENNReal.ofReal_div_of_pos (mul_pos ha0 (sq_pos_of_pos hm_pos))]
          congr 1; have hne : (μ fullCircle).toReal ^ 2 ≠ 0 := (sq_pos_of_pos hm_pos).ne'
          field_simp
  exact ENNReal.toReal_mono hne_top (sSup_le_sSup hS_sub)

end Mo333672Proof

open OMA.S_mo_333672 Mo333672Proof MeasureTheory ENNReal

theorem OMA.solution : type_of% @OMA.S_mo_333672.main := by
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  -- Universal equivalence (energy1, energy3)
  let R1 : Measure ℝ → ℝ≥0∞ := fun μ =>
    ∑' k : ℕ, ENNReal.ofReal ((Real.pi * ((k : ℝ) + 1) * cothK (k + 1))⁻¹ * muModeSq μ (k + 1))
  let R2 : Measure ℝ → ℝ≥0∞ := fun μ =>
    ∑' k : ℕ, ENNReal.ofReal (4 * Real.pi * hHat (k + 1) ^ 2 * muModeSq μ (k + 1))
  let R3 : Measure ℝ → ℝ≥0∞ := fun μ =>
    ∑' k : ℕ, ENNReal.ofReal (muModeSq μ (k + 1) / ((k : ℝ) + 1))
  have hR1_0 : R1 (volume.restrict fullCircle) = 0 := by
    simp [R1, muModeSq_volume_fullCircle]
  have hR2_0 : R2 (volume.restrict fullCircle) = 0 := by
    simp [R2, muModeSq_volume_fullCircle]
  have hR3_0 : R3 (volume.restrict fullCircle) = 0 := by
    simp [R3, muModeSq_volume_fullCircle]
  have heq13 := universal_capacity_and_deficit_equiv
    (energyA := energy1) (energyB := energy3) (RA := R1) (RB := R3)
    (a0 := Real.log 2 / (2 * Real.pi)) (b0 := Real.log 2)
    (α := 3 / (5 * Real.pi)) (β := Real.pi⁻¹)
    (div_pos hlog2_pos (by positivity)) hlog2_pos (by positivity) (by positivity)
    (fun μ _ => by unfold energy1; rw [muModeSq_zero])
    (fun μ hfin => by rw [energy3_eq_fourier μ, muModeSq_zero])
    hR1_0 hR3_0
    (fun μ _ => by
      simp only [R1, R3]
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := (energy1_coeff_bounds (k + 1) (Nat.succ_pos k)).1
      simp only [Nat.cast_add, Nat.cast_one] at hb
      have hmul := mul_le_mul_of_nonneg_right hb (muModeSq_nonneg μ (k + 1))
      linarith [show 3 / (5 * Real.pi) * (muModeSq μ (k + 1) / ((k : ℝ) + 1)) =
        3 / (5 * Real.pi) / ((k : ℝ) + 1) * muModeSq μ (k + 1) by ring])
    (fun μ _ => by
      simp only [R1, R3]
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := (energy1_coeff_bounds (k + 1) (Nat.succ_pos k)).2
      simp only [Nat.cast_add, Nat.cast_one] at hb
      have hmul := mul_le_mul_of_nonneg_right hb (muModeSq_nonneg μ (k + 1))
      linarith [show Real.pi⁻¹ * (muModeSq μ (k + 1) / ((k : ℝ) + 1)) =
        Real.pi⁻¹ / ((k : ℝ) + 1) * muModeSq μ (k + 1) by ring])
  have hJ0_pos : 0 < J 0 := J_pos 0
  have heq23 := universal_capacity_and_deficit_equiv
    (energyA := energy2Per) (energyB := energy3) (RA := R2) (RB := R3)
    (a0 := 2 * Real.pi * hHat 0 ^ 2) (b0 := Real.log 2)
    (α := 2 * J 0 ^ 2 / (9 * Real.pi)) (β := J 0 ^ 2 / (2 * Real.pi))
    (mul_pos (by positivity) (sq_pos_of_pos (hHat_pos 0))) hlog2_pos
    (by positivity) (by positivity)
    (fun μ hfin => by rw [energy2Per_eq_fourier μ, muModeSq_zero])
    (fun μ hfin => by rw [energy3_eq_fourier μ, muModeSq_zero])
    hR2_0 hR3_0
    (fun μ _ => by
      simp only [R2, R3]
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := (four_pi_hHat_sq_bounds (k + 1) (Nat.succ_pos k)).1
      simp only [Nat.cast_add, Nat.cast_one] at hb
      have hmul := mul_le_mul_of_nonneg_right hb (muModeSq_nonneg μ (k + 1))
      linarith [show 2 * J 0 ^ 2 / (9 * Real.pi) * (muModeSq μ (k + 1) / ((k : ℝ) + 1)) =
        2 * J 0 ^ 2 / (9 * Real.pi) / ((k : ℝ) + 1) * muModeSq μ (k + 1) by ring])
    (fun μ _ => by
      simp only [R2, R3]
      rw [← ENNReal.tsum_mul_left]
      refine ENNReal.tsum_le_tsum fun k => ?_
      rw [← ENNReal.ofReal_mul (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have hb := (four_pi_hHat_sq_bounds (k + 1) (Nat.succ_pos k)).2
      simp only [Nat.cast_add, Nat.cast_one] at hb
      have hmul := mul_le_mul_of_nonneg_right hb (muModeSq_nonneg μ (k + 1))
      linarith [show J 0 ^ 2 / (2 * Real.pi) * (muModeSq μ (k + 1) / ((k : ℝ) + 1)) =
        J 0 ^ 2 / (2 * Real.pi) / ((k : ℝ) + 1) * muModeSq μ (k + 1) by ring])
  have hCap1_full : Cap1 fullCircle = capFromEnergy energy1 fullCircle :=
    Cap1_eq_capFromEnergy isCompact_fullCircle (Set.Subset.refl _)
  -- Extract explicit positive constants for Parts (1), (2), (3)
  set c1 : ℝ := (max ((Real.log 2 / (2 * Real.pi)) / Real.log 2) Real.pi⁻¹)⁻¹
  set C1 : ℝ := max (Real.log 2 / (Real.log 2 / (2 * Real.pi))) (3 / (5 * Real.pi))⁻¹
  set c2 : ℝ := (max ((2 * Real.pi * hHat 0 ^ 2) / Real.log 2) (J 0 ^ 2 / (2 * Real.pi)))⁻¹
  set C2 : ℝ := max (Real.log 2 / (2 * Real.pi * hHat 0 ^ 2)) (2 * J 0 ^ 2 / (9 * Real.pi))⁻¹
  have hc1_pos : 0 < c1 := inv_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  have hC1_pos : 0 < C1 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  have hc2_pos : 0 < c2 := inv_pos.mpr (lt_of_lt_of_le (by positivity) (le_max_right _ _))
  have hC2_pos : 0 < C2 := lt_of_lt_of_le (by positivity) (le_max_right _ _)
  set d1 : ℝ := (max ((3 / (5 * Real.pi))⁻¹ * (Real.log 2 / (2 * Real.pi)) ^ 2 / Real.log 2 ^ 2)
    ((Real.log 2 / (2 * Real.pi)) / Real.log 2))⁻¹
  set D1 : ℝ := max (Real.pi⁻¹ * Real.log 2 ^ 2 / (Real.log 2 / (2 * Real.pi)) ^ 2)
    (Real.log 2 / (Real.log 2 / (2 * Real.pi)))
  have hd1_pos : 0 < d1 :=
    inv_pos.mpr (lt_of_lt_of_le (div_pos (div_pos hlog2_pos (by positivity)) hlog2_pos)
      (le_max_right _ _))
  have hD1_pos : 0 < D1 :=
    lt_of_lt_of_le (div_pos hlog2_pos (div_pos hlog2_pos (by positivity))) (le_max_right _ _)
  set d2 : ℝ := (max ((2 * J 0 ^ 2 / (9 * Real.pi))⁻¹ * (2 * Real.pi * hHat 0 ^ 2) ^ 2 /
      Real.log 2 ^ 2) ((2 * Real.pi * hHat 0 ^ 2) / Real.log 2))⁻¹
  set D2 : ℝ := max (J 0 ^ 2 / (2 * Real.pi) * Real.log 2 ^ 2 / (2 * Real.pi * hHat 0 ^ 2) ^ 2)
    (Real.log 2 / (2 * Real.pi * hHat 0 ^ 2))
  have hd2_pos : 0 < d2 :=
    inv_pos.mpr (lt_of_lt_of_le (div_pos (mul_pos (by positivity)
      (sq_pos_of_pos (hHat_pos 0))) hlog2_pos) (le_max_right _ _))
  have hD2_pos : 0 < D2 :=
    lt_of_lt_of_le (div_pos hlog2_pos (mul_pos (by positivity)
      (sq_pos_of_pos (hHat_pos 0)))) (le_max_right _ _)
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- Part (1): Mutual equivalence of Cap1, Cap2Per, Cap2Int, Cap3
    refine ⟨min c1 c2, max (max C1 C2) 4, lt_min hc1_pos hc2_pos,
      lt_of_lt_of_le (by norm_num) (le_max_right _ _), fun E hE hE_sub => ?_⟩
    have h1 := heq13.1 E hE_sub
    have h2 := heq23.1 E hE_sub
    have h2int := Cap2Int_bounds E hE.measurableSet hE_sub
    have hcap1_eq := Cap1_eq_capFromEnergy hE hE_sub
    have h3_nn : 0 ≤ Cap3 E := ENNReal.toReal_nonneg
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [hcap1_eq]
      exact le_trans (mul_le_mul_of_nonneg_right (min_le_left c1 c2) h3_nn) h1.1
    · rw [hcap1_eq]
      exact le_trans h1.2 (mul_le_mul_of_nonneg_right
        (le_trans (le_max_left C1 C2) (le_max_left _ 4)) h3_nn)
    · exact le_trans (mul_le_mul_of_nonneg_right (min_le_right c1 c2) h3_nn) h2.1
    · exact le_trans h2.2 (mul_le_mul_of_nonneg_right
        (le_trans (le_max_right C1 C2) (le_max_left _ 4)) h3_nn)
    · exact le_trans (le_trans (mul_le_mul_of_nonneg_right (min_le_right c1 c2) h3_nn) h2.1)
        h2int.1
    · exact le_trans h2int.2 (mul_le_mul_of_nonneg_right (le_max_right _ 4) h3_nn)
  · -- Part (2): Deficit equivalence Cap1 ≈ Cap3
    refine ⟨d1, D1, hd1_pos, hD1_pos, fun E hE hE_sub => ?_⟩
    rw [hCap1_full, Cap1_eq_capFromEnergy hE hE_sub]
    exact heq13.2 E hE_sub
  · -- Part (3): Deficit equivalence Cap2Per ≈ Cap3
    refine ⟨d2, D2, hd2_pos, hD2_pos, fun E _ hE_sub => heq23.2 E hE_sub⟩
  · -- Part (4): Failure of deficit equivalence for Cap2Int on single closed arcs
    intro C
    have hCap2Int_pos : 0 < Cap2Int fullCircle := by
      have hper : Cap2Per fullCircle = (2 * Real.pi * hHat 0 ^ 2)⁻¹ :=
        capFromEnergy_fullCircle_eq (mul_pos (by positivity) (sq_pos_of_pos (hHat_pos 0)))
          (fun μ hfin => by rw [energy2Per_eq_fourier μ, muModeSq_zero]) hR2_0
      have hper_pos : 0 < Cap2Per fullCircle := by
        rw [hper]; exact inv_pos.mpr (mul_pos (by positivity) (sq_pos_of_pos (hHat_pos 0)))
      exact lt_of_lt_of_le hper_pos
        (Cap2Int_bounds fullCircle measurableSet_fullCircle (Set.Subset.refl _)).1
    set K2 : ℝ := Cap2Int fullCircle ^ 2 / (Real.pi + Cap2Int fullCircle)
    set K3 : ℝ := 20 / (Real.log 2 ^ 2 * (2 * Real.pi - 1) ^ 2)
    have hK2_pos : 0 < K2 := div_pos (sq_pos_of_pos hCap2Int_pos) (by positivity)
    have hK3_pos : 0 < K3 :=
      div_pos (by norm_num) (mul_pos (sq_pos_of_pos hlog2_pos)
        (sq_pos_of_pos (by linarith [Real.pi_gt_three])))
    set C' : ℝ := max (max C 1) (max C 1 * D1)
    have hC'_pos : 0 < C' :=
      lt_of_lt_of_le (lt_of_lt_of_le zero_lt_one (le_max_right C 1)) (le_max_left _ _)
    set ε : ℝ := min (1 / 4) ((K2 / (2 * C' * K3 + 1)) ^ 2)
    have hε0 : 0 < ε := lt_min (by norm_num) (sq_pos_of_pos (div_pos hK2_pos (by positivity)))
    have hε1 : ε < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    set E : Set ℝ := Set.Icc ε (2 * Real.pi - ε)
    have hE_sub : E ⊆ fullCircle := fun x hx =>
      ⟨le_trans hε0.le hx.1, le_trans hx.2 (by linarith)⟩
    have hE_arcs : IsFiniteUnionOfClosedArcs E := by
      refine ⟨1, fun _ => ε, fun _ => 2 * Real.pi - ε, ?_, ?_, ?_⟩
      · intro _; exact ⟨hε0.le, by linarith [Real.pi_gt_three], by linarith⟩
      · intro i j hij; exact absurd (Subsingleton.elim i j) hij
      · ext x; simp [E]
    have hdef3_nn : 0 ≤ Cap3 fullCircle - Cap3 E := by
      have hle : Cap3 E ≤ Cap3 fullCircle :=
        capFromEnergy_mono_fullCircle hlog2_pos
          (fun μ hfin => by
            rw [energy3_eq_fourier μ, muModeSq_zero,
              ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]) hE_sub
      linarith
    have hdef1_nn : 0 ≤ Cap1 fullCircle - Cap1 E := by
      rw [hCap1_full, Cap1_eq_capFromEnergy isCompact_Icc hE_sub]
      have hle : capFromEnergy energy1 E ≤ capFromEnergy energy1 fullCircle :=
        capFromEnergy_mono_fullCircle (a0 := Real.log 2 / (2 * Real.pi))
          (div_pos hlog2_pos (by positivity))
          (fun μ _ => by
            unfold energy1; rw [muModeSq_zero,
              ENNReal.add_sub_cancel_left ENNReal.ofReal_ne_top]) hE_sub
      linarith
    have hlow2 : K2 * ε ≤ Cap2Int fullCircle - Cap2Int E := Cap2Int_arc_deficit_lower hε0 hε1
    have hup3 : Cap3 fullCircle - Cap3 E ≤ K3 * (ε * Real.sqrt ε) :=
      Cap3_arc_deficit_upper hε0 hε1
    have hsqrt_le : Real.sqrt ε ≤ K2 / (2 * C' * K3 + 1) := by
      calc Real.sqrt ε
          ≤ Real.sqrt ((K2 / (2 * C' * K3 + 1)) ^ 2) := Real.sqrt_le_sqrt (min_le_right _ _)
        _ = K2 / (2 * C' * K3 + 1) := Real.sqrt_sq (div_nonneg hK2_pos.le (by positivity))
    have hstrict : C' * (K3 * (ε * Real.sqrt ε)) < K2 * ε := by
      have h1 : C' * K3 * Real.sqrt ε ≤ C' * K3 * (K2 / (2 * C' * K3 + 1)) :=
        mul_le_mul_of_nonneg_left hsqrt_le (by positivity)
      have h2 : C' * K3 * (K2 / (2 * C' * K3 + 1)) < K2 := by
        rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith [mul_pos hC'_pos hK3_pos]
      have h3 : C' * K3 * Real.sqrt ε < K2 := lt_of_le_of_lt h1 h2
      have h4 := mul_lt_mul_of_pos_right h3 hε0
      linarith
    refine ⟨E, hE_arcs, ?_, ?_⟩
    · calc C * (Cap3 fullCircle - Cap3 E)
          ≤ C' * (Cap3 fullCircle - Cap3 E) :=
            mul_le_mul_of_nonneg_right
              (le_trans (le_max_left C 1) (le_max_left _ _)) hdef3_nn
        _ ≤ C' * (K3 * (ε * Real.sqrt ε)) := mul_le_mul_of_nonneg_left hup3 hC'_pos.le
        _ < K2 * ε := hstrict
        _ ≤ Cap2Int fullCircle - Cap2Int E := hlow2
    · have h13_up : Cap1 fullCircle - Cap1 E ≤ D1 * (Cap3 fullCircle - Cap3 E) := by
        rw [hCap1_full, Cap1_eq_capFromEnergy isCompact_Icc hE_sub]
        exact (heq13.2 E hE_sub).2
      calc C * (Cap1 fullCircle - Cap1 E)
          ≤ max C 1 * (Cap1 fullCircle - Cap1 E) :=
            mul_le_mul_of_nonneg_right (le_max_left C 1) hdef1_nn
        _ ≤ max C 1 * (D1 * (Cap3 fullCircle - Cap3 E)) :=
            mul_le_mul_of_nonneg_left h13_up (le_trans zero_le_one (le_max_right C 1))
        _ = (max C 1 * D1) * (Cap3 fullCircle - Cap3 E) := by ring
        _ ≤ C' * (Cap3 fullCircle - Cap3 E) :=
            mul_le_mul_of_nonneg_right (le_max_right _ _) hdef3_nn
        _ ≤ C' * (K3 * (ε * Real.sqrt ε)) := mul_le_mul_of_nonneg_left hup3 hC'_pos.le
        _ < K2 * ε := hstrict
        _ ≤ Cap2Int fullCircle - Cap2Int E := hlow2
