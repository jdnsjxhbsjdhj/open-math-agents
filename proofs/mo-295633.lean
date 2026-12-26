import OMAStatements.S_mo_295633

open OMA.S_mo_295633
open Complex MeasureTheory Set Filter Topology
open scoped ComplexConjugate

namespace OMA.Mo295633

lemma modulus (r : ℝ) (z : ℂ) : ‖exp (I * r * z)‖ = Real.exp (-r * z.im) := by
  simp [Complex.norm_exp]

lemma derivative (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    (S : E → ℂ) (x : E) (r : ℝ) (hl : r ≠ 0) (hS : DifferentiableAt ℝ S x) :
    fderiv ℝ (fun y => exp (I * r * S y)) x = 0 ↔ fderiv ℝ S x = 0 := by
  rw [(hS.hasFDerivAt.const_mul (I * r)).cexp.fderiv]
  constructor
  · intro he
    apply ContinuousLinearMap.ext
    intro y
    have hz := congrArg (fun f : E →L[ℝ] ℂ => f y) he
    simpa [smul_eq_mul, Complex.exp_ne_zero, I_ne_zero, hl] using hz
  · intro he
    rw [he]
    apply ContinuousLinearMap.ext
    intro y
    simp [smul_eq_mul]

lemma real_parts (x : ℝ) :
    (lagrangian x).re = x ^ 2 ∧ (lagrangian x).im = x := by
  simp [lagrangian, sq]

lemma regulator_ne (ε : ℝ) : (ε : ℂ) - I ≠ 0 := by
  intro h
  have he := congrArg Complex.im h
  simp at he

lemma exponent_eq (ε : ℝ) (z : ℂ) :
    exponent ε z = -((ε : ℂ) - I) * z ^ 2 - z := by
  unfold exponent lagrangian
  rw [mul_add, ← mul_assoc I I, I_mul_I]
  ring

lemma critical (ε : ℝ) (z : ℂ) : deriv (exponent ε) z = 0 ↔ z = saddle ε := by
  rw [funext (exponent_eq ε)]
  have he : HasDerivAt (fun x : ℂ => -((ε : ℂ) - I) * x ^ 2 - x)
      (-((ε : ℂ) - I) * (2 * z) - 1) z := by
    simpa [Pi.sub_def] using ((((hasDerivAt_id z).pow 2).const_mul (-((ε : ℂ) - I))).sub
      (hasDerivAt_id z))
  rw [he.deriv, saddle, eq_div_iff (mul_ne_zero (by norm_num) (regulator_ne ε))]
  constructor <;> intro h <;> linear_combination -h

lemma limiting_saddle : saddle 0 = -I / 2 := by
  rw [saddle, div_eq_iff (mul_ne_zero (by norm_num) (regulator_ne 0))]
  push_cast
  linear_combination -I_sq

lemma nonreal (x : ℝ) : (lagrangian x).re = x ^ 2 ∧ (lagrangian x).im = x ∧
    deriv (exponent 0) (x : ℂ) ≠ 0 := by
  refine ⟨(real_parts x).1, (real_parts x).2, ?_⟩
  rw [Ne, critical, limiting_saddle]
  intro h
  have he := congrArg Complex.im h
  norm_num at he

lemma divergent : ¬ Integrable (fun x : ℝ => exp (exponent 0 x)) := by
  intro hi
  have hu : IntegrableOn (fun _ => (1 : ℝ)) (Iic (0 : ℝ)) := by
    refine (hi.norm.integrableOn (s := Iic (0 : ℝ))).mono'
      aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem measurableSet_Iic] with x hx
    simp only [norm_one, exponent, Complex.ofReal_zero, zero_mul, sub_zero, Complex.norm_exp,
      Complex.mul_re, I_re, I_im, zero_mul, one_mul, zero_sub, (real_parts x).2]
    exact Real.one_le_exp_iff.mpr (neg_nonneg.mpr hx)
  rw [integrableOn_const_iff] at hu
  simp [Real.volume_Iic] at hu

lemma variation (T : ℝ) {φ h : ℝ → ℂ} (hφ : Continuous φ) (hh : Continuous h) :
    HasDerivAt (fun r : ℂ => action T (fun t => φ t + r * h t))
      (∫ t in Icc 0 T, (2 * φ t + I) * h t) 0 := by
  let A := action T φ
  let B := ∫ t in Icc 0 T, (2 * φ t + I) * h t
  let C := ∫ t in Icc 0 T, h t ^ 2
  have he (r : ℂ) : action T (fun t => φ t + r * h t) = A + r * B + r ^ 2 * C := by
    have hf : (fun t => lagrangian (φ t + r * h t)) =
        fun t => lagrangian (φ t) + r * ((2 * φ t + I) * h t) + r ^ 2 * h t ^ 2 := by
      funext t
      unfold lagrangian
      ring
    have ha : IntegrableOn (fun t => lagrangian (φ t)) (Icc 0 T) :=
      (show Continuous (fun t => lagrangian (φ t)) by unfold lagrangian; fun_prop
        ).continuousOn.integrableOn_compact isCompact_Icc
    have hb : IntegrableOn (fun t => r * ((2 * φ t + I) * h t)) (Icc 0 T) :=
      (show Continuous (fun t => r * ((2 * φ t + I) * h t)) by fun_prop
        ).continuousOn.integrableOn_compact isCompact_Icc
    have hc : IntegrableOn (fun t => r ^ 2 * h t ^ 2) (Icc 0 T) :=
      (show Continuous (fun t => r ^ 2 * h t ^ 2) by fun_prop
        ).continuousOn.integrableOn_compact isCompact_Icc
    rw [action, hf, integral_add (ha.fun_add hb) hc, integral_add ha hb,
      integral_const_mul, integral_const_mul]
    rfl
  rw [funext he]
  simpa [Pi.add_def] using (((hasDerivAt_const (0 : ℂ) A).add
    ((hasDerivAt_id (0 : ℂ)).mul_const B)).add
    (((hasDerivAt_id (0 : ℂ)).pow 2).mul_const C))

lemma stationary (T : ℝ) (hT : 0 < T) (φ : ℝ → ℂ) (hφ : Continuous φ) :
    Stationary T φ ↔ ∀ t ∈ Icc 0 T, φ t = -I / 2 := by
  constructor
  · intro hs
    let g := fun t => 2 * φ t + I
    have hg : Continuous g := by unfold g; fun_prop
    have hv := (variation T hφ hg.star).unique (hs _ hg.star)
    change (∫ t in Icc 0 T, g t * conj (g t)) = 0 at hv
    simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq] at hv
    rw [integral_complex_ofReal, Complex.ofReal_eq_zero] at hv
    have hi : IntegrableOn (fun t => ‖g t‖ ^ 2) (Icc 0 T) :=
      (hg.norm.pow 2).continuousOn.integrableOn_compact isCompact_Icc
    have hz := (integral_eq_zero_iff_of_nonneg
      (show 0 ≤ (fun t => ‖g t‖ ^ 2) from fun t => sq_nonneg _) hi).mp hv
    have hp := Measure.eqOn_Icc_of_ae_eq volume hT.ne hz (hg.norm.pow 2).continuousOn continuousOn_const
    intro t ht
    have hgt : ‖g t‖ ^ 2 = 0 := hp ht
    have he : 2 * φ t + I = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hgt)
    linear_combination he / 2
  · intro hs h hh
    have hv := variation T hφ hh
    have hzero : EqOn (fun t => (2 * φ t + I) * h t) (fun _ => 0) (Icc 0 T) := by
      intro t ht
      change (2 * φ t + I) * h t = 0
      rw [hs t ht]
      ring
    rw [setIntegral_congr_fun measurableSet_Icc hzero, integral_zero] at hv
    exact hv

variable {n : ℕ} (w : Fin n → ℝ) (ε : ℝ)

noncomputable def b (j : Fin n) : ℂ := w j * ((ε : ℂ) - I)

noncomputable def gaussian (u v : Fin n → ℂ) (x : Fin n → ℝ) : ℂ :=
  exp (-∑ j, u j * (x j : ℂ) ^ 2 + ∑ j, v j * x j)

noncomputable def determinantFactor (u : Fin n → ℂ) : ℂ :=
  ∏ j, ((Real.pi : ℂ) / u j) ^ (1 / 2 : ℂ)

lemma b_pos (hw : ∀ j, 0 < w j) (hε : 0 < ε) (j : Fin n) : 0 < (b w ε j).re := by
  simpa [b] using mul_pos (hw j) hε

lemma full_eq : kernel w ε = gaussian (b w ε) (fun j => -(w j : ℂ)) := by
  funext x
  rw [kernel, gaussian, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [exponent_eq, b]
  ring

lemma free_eq : freeKernel w ε = gaussian (b w ε) (fun _ => 0) := by
  funext x
  rw [freeKernel, gaussian, ← Finset.sum_neg_distrib, ← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [b]
  ring

lemma det_ne {u : Fin n → ℂ} (hu : ∀ j, 0 < (u j).re) : determinantFactor u ≠ 0 := by
  rw [determinantFactor, Finset.prod_ne_zero_iff]
  intro j _
  have hn : u j ≠ 0 := fun h => (hu j).ne' (by simp [h])
  exact Complex.cpow_ne_zero_iff.mpr (Or.inl
    (div_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_pos.ne') hn))

lemma free_integral (hw : ∀ j, 0 < w j) (hε : 0 < ε) :
    (∫ v, freeKernel w ε v) = determinantFactor (b w ε) := by
  rw [free_eq w ε]
  simpa [gaussian, determinantFactor] using
    GaussianFourier.integral_cexp_neg_sum_mul_add (b_pos w ε hw hε) (fun _ => 0)

lemma gaussian_integral (hw : ∀ j, 0 < w j) (hε : 0 < ε) :
    (∫ v, kernel w ε v) =
      determinantFactor (b w ε) * exp (((∑ j, w j : ℝ) : ℂ) / (4 * (ε - I))) := by
  rw [full_eq w ε]
  have he := GaussianFourier.integral_cexp_neg_sum_mul_add
    (b_pos w ε hw hε) (fun j => -(w j : ℂ))
  rw [Finset.prod_mul_distrib, ← Complex.exp_sum] at he
  unfold gaussian
  rw [he, Complex.ofReal_sum, Finset.sum_div]
  congr 2
  refine Finset.sum_congr rfl fun j _ => ?_
  have hn := Complex.ofReal_ne_zero.mpr (hw j).ne'
  have hm := regulator_ne ε
  rw [b]
  field_simp

lemma saddle_value : exponent ε (saddle ε) = 1 / (4 * ((ε : ℂ) - I)) := by
  rw [exponent_eq, saddle]
  have hn := regulator_ne ε
  field_simp
  ring

lemma regularized (hw : ∀ j, 0 < w j) (hε : 0 < ε) :
    Integrable (kernel w ε) ∧ Integrable (freeKernel w ε) ∧
      (∫ v, freeKernel w ε v) ≠ 0 ∧
      ratio w ε = exp (((∑ j, w j : ℝ) : ℂ) * exponent ε (saddle ε)) ∧
      ratio w ε = exp (((∑ j, w j : ℝ) : ℂ) / (4 * (ε - I))) := by
  have hb := b_pos w ε hw hε
  have hn := det_ne hb
  have hr : ratio w ε = exp (((∑ j, w j : ℝ) : ℂ) / (4 * (ε - I))) := by
    rw [ratio, free_integral w ε hw hε, gaussian_integral w ε hw hε, mul_div_cancel_left₀ _ hn]
  refine ⟨?_, ?_, ?_, ?_, hr⟩
  · rw [full_eq]
    exact GaussianFourier.integrable_cexp_neg_sum_mul_add hb _
  · rw [free_eq]
    exact GaussianFourier.integrable_cexp_neg_sum_mul_add hb _
  · rw [free_integral w ε hw hε]
    exact hn
  · rw [saddle_value, mul_one_div]
    exact hr

lemma abel (hw : ∀ j, 0 < w j) :
    Tendsto (ratio w) (𝓝[>] 0) (𝓝 (exp (I * (∑ j, w j : ℝ) / 4))) := by
  let W : ℂ := ((∑ j, w j : ℝ) : ℂ)
  let F := fun r : ℝ => exp (W / (4 * ((r : ℂ) - I)))
  have hcont : Continuous F := by
    unfold F
    exact Complex.continuous_exp.comp (continuous_const.div
      (continuous_const.mul (Complex.continuous_ofReal.sub continuous_const))
      (fun r => mul_ne_zero (by norm_num) (regulator_ne r)))
  have hval : F 0 = exp (I * (∑ j, w j : ℝ) / 4) := by
    change exp (W / (4 * ((0 : ℝ) - I))) = exp (I * W / 4)
    congr 1
    rw [div_eq_iff (mul_ne_zero (by norm_num) (regulator_ne 0))]
    push_cast
    linear_combination W * I_sq
  rw [← hval]
  refine (hcont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact (regularized w r hw hr).2.2.2.2.symm

lemma fixed_amplitude (r x y : ℝ) : exp (I * ((r : ℂ) * x + I * y)) =
    (Real.exp (-y) : ℂ) * exp (I * (r : ℂ) * x) := by
  rw [Complex.ofReal_exp, ← Complex.exp_add, Complex.ofReal_neg, mul_add, ← mul_assoc I I, I_mul_I]
  congr 1
  ring

lemma prefactor_limit (hw : ∀ j, 0 < w j) :
    Tendsto (prefactor w) (𝓝[>] 0) (𝓝 (prefactor w 0)) := by
  let f := fun (j : Fin n) (r : ℝ) =>
    ((Real.pi : ℂ) / b w r j) ^ (1 / 2 : ℂ)
  have hf (j : Fin n) : ContinuousAt (f j) 0 := by
    have hn : b w 0 j ≠ 0 := mul_ne_zero (Complex.ofReal_ne_zero.mpr (hw j).ne')
      (regulator_ne 0)
    have him : (b w 0 j).im ≠ 0 := by simp [b, (hw j).ne']
    have hs : (Real.pi : ℂ) / b w 0 j ∈ slitPlane := by
      refine mem_slitPlane_iff.mpr (Or.inr ?_)
      rw [Complex.div_im, ofReal_im, zero_mul, zero_div, zero_sub, ofReal_re]
      exact neg_ne_zero.mpr (div_ne_zero (mul_ne_zero Real.pi_pos.ne' him)
        (Complex.normSq_pos.mpr hn).ne')
    have hc : Continuous (fun r => b w r j) := by unfold b; fun_prop
    exact (continuousAt_const.div hc.continuousAt hn).cpow continuousAt_const hs
  exact tendsto_finsetProd (f := f) (a := fun j => f j 0) Finset.univ
    (fun j _ => (hf j).tendsto.mono_left nhdsWithin_le_nhds)

lemma unnormalized (hw : ∀ j, 0 < w j) :
    Tendsto (fun ε => ∫ v, kernel w ε v) (𝓝[>] 0)
      (𝓝 (prefactor w 0 * exp (I * (∑ j, w j : ℝ) / 4))) := by
  refine ((prefactor_limit w hw).mul (abel w hw)).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  rw [(regularized w r hw hr).2.2.2.2]
  exact (gaussian_integral w r hw hr).symm

end OMA.Mo295633

open OMA.Mo295633

theorem OMA.solution : type_of% @OMA.S_mo_295633.main := by
  exact ⟨modulus, fixed_amplitude, derivative, stationary, nonreal, divergent, critical, limiting_saddle,
    fun _ w hw => ⟨fun ε hε =>
      let h := regularized w ε hw hε
      ⟨h.1, h.2.1, h.2.2.1, gaussian_integral w ε hw hε, h.2.2.2⟩,
      unnormalized w hw, abel w hw⟩⟩
