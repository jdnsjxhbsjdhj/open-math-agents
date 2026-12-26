import OMAStatements.S_mo_17577
import Mathlib

namespace OMA_Helpers
open MeasureTheory ProbabilityTheory Filter Topology OMA.S_mo_17577

noncomputable def pl : Measure (ℝ × ℝ) := (gaussianReal 0 1).prod (gaussianReal 0 1)

instance : IsProbabilityMeasure pl := by unfold pl; infer_instance

lemma modes_eq : modes = Measure.infinitePi fun _ : ℕ => pl := rfl

instance : IsProbabilityMeasure modes := by rw [modes_eq]; infer_instance

lemma gauss1 (s : ℝ) (hs : 0 ≤ s) :
    ∫ x, Real.exp (-(s * x ^ 2 / 2)) ∂(gaussianReal 0 1) = (√(1 + s))⁻¹ := by
  rw [integral_gaussianReal_eq_integral_smul one_ne_zero]
  have h : ∀ x : ℝ, gaussianPDFReal 0 1 x • Real.exp (-(s * x ^ 2 / 2))
      = (√(2 * Real.pi))⁻¹ * Real.exp (-((1 + s) / 2) * x ^ 2) := by
    intro x
    simp only [gaussianPDFReal, smul_eq_mul, NNReal.coe_one, mul_one, sub_zero]
    rw [mul_assoc, ← Real.exp_add]
    congr 2
    ring
  simp_rw [h]
  rw [integral_const_mul, integral_gaussian, ← Real.sqrt_inv, ← Real.sqrt_inv,
    ← Real.sqrt_mul (by positivity)]
  congr 1
  have := Real.pi_pos
  field_simp

lemma gauss2 (s : ℝ) (hs : 0 ≤ s) :
    ∫ p, Real.exp (-(s * (p.1 ^ 2 + p.2 ^ 2) / 2)) ∂pl = (1 + s)⁻¹ := by
  have h : ∀ p : ℝ × ℝ, Real.exp (-(s * (p.1 ^ 2 + p.2 ^ 2) / 2))
      = Real.exp (-(s * p.1 ^ 2 / 2)) * Real.exp (-(s * p.2 ^ 2 / 2)) := by
    intro p
    rw [← Real.exp_add]
    congr 1
    ring
  simp_rw [h, pl]
  rw [integral_prod_mul (fun x : ℝ => Real.exp (-(s * x ^ 2 / 2)))
    (fun x : ℝ => Real.exp (-(s * x ^ 2 / 2))), gauss1 s hs, ← mul_inv,
    Real.mul_self_sqrt (by positivity)]

lemma int_q : Integrable (fun p : ℝ × ℝ => (p.1 ^ 2 + p.2 ^ 2) / 2) pl := by
  have h : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 1) :=
    (memLp_id_gaussianReal (μ := 0) (v := 1) 2).integrable_sq
  exact ((h.comp_fst _).add (h.comp_snd _)).div_const 2

lemma ae_sum (lam : ℕ → ℝ) (h0 : ∀ n, 0 ≤ lam n) (hs : Summable lam) :
    ∀ᵐ ω ∂modes, Summable fun n => lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2 := by
  have hm : ∀ n, Measurable fun ω : ℕ → ℝ × ℝ =>
      ENNReal.ofReal (lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2) := by
    intro n; fun_prop
  have key : ∫⁻ ω, ∑' n, ENNReal.ofReal (lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2) ∂modes ≠ ⊤ := by
    rw [lintegral_tsum fun n => (hm n).aemeasurable]
    have h1 : ∀ n, ∫⁻ ω, ENNReal.ofReal (lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2) ∂modes
        = ENNReal.ofReal (lam n) * ∫⁻ p, ENNReal.ofReal ((p.1 ^ 2 + p.2 ^ 2) / 2) ∂pl := by
      intro n
      have hmp : MeasurePreserving (Function.eval n) modes pl :=
        measurePreserving_eval_infinitePi (fun _ : ℕ => pl) n
      rw [← lintegral_const_mul _ (by fun_prop), ← hmp.lintegral_comp (by fun_prop)]
      refine lintegral_congr fun ω => ?_
      rw [← ENNReal.ofReal_mul (h0 n), mul_div_assoc]
    simp_rw [h1]
    rw [ENNReal.tsum_mul_right]
    refine ENNReal.mul_ne_top hs.tsum_ofReal_ne_top ?_
    exact int_q.lintegral_lt_top.ne
  filter_upwards [ae_lt_top (Measurable.ennreal_tsum hm) key] with ω hω
  have := ENNReal.summable_toReal hω.ne
  refine this.congr fun n => ?_
  rw [ENNReal.toReal_ofReal]
  have := h0 n
  positivity

lemma fin_prod (lam : ℕ → ℝ) (h0 : ∀ n, 0 ≤ lam n) (t : ℝ) (ht : 0 ≤ t) (N : ℕ) :
    ∫ ω, Real.exp (-(t * ∑ n ∈ Finset.range N, lam n * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2)) ∂modes
      = ∏ n ∈ Finset.range N, (1 + t * lam n)⁻¹ := by
  let F : ℕ → ℝ × ℝ → ℝ := fun n p => Real.exp (-((t * lam n) * (p.1 ^ 2 + p.2 ^ 2) / 2))
  have hF : ∀ n, Measurable (F n) := by intro n; fun_prop
  have hi : iIndepFun (fun n (ω : ℕ → ℝ × ℝ) => F n (ω n)) modes :=
    iIndepFun_infinitePi (P := fun _ : ℕ => pl) hF
  have hi2 := hi.precomp (g := fun i : Fin N => (i : ℕ)) Fin.val_injective
  have h3 := hi2.integral_fun_prod_eq_prod_integral
    (fun i => ((hF i).comp (measurable_pi_apply _)).aestronglyMeasurable)
  have h4 : ∀ n, ∫ ω, F n (ω n) ∂modes = (1 + t * lam n)⁻¹ := by
    intro n
    have hmp : MeasurePreserving (Function.eval n) modes pl :=
      measurePreserving_eval_infinitePi (fun _ : ℕ => pl) n
    rw [← gauss2 _ (mul_nonneg ht (h0 n)), ← hmp.map_eq]
    exact (integral_map hmp.measurable.aemeasurable (hF n).aestronglyMeasurable).symm
  rw [← Fin.prod_univ_eq_prod_range (fun n => (1 + t * lam n)⁻¹)]
  simp_rw [← h4]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun ω => ?_)) h3
  simp only [Function.comp, F]
  rw [Fin.prod_univ_eq_prod_range
    (fun n => Real.exp (-((t * lam n) * ((ω n).1 ^ 2 + (ω n).2 ^ 2) / 2))), ← Real.exp_sum]
  congr 1
  rw [Finset.mul_sum, ← Finset.sum_neg_distrib]
  exact Finset.sum_congr rfl fun n _ => by ring

lemma part1 (lam : ℕ → ℝ) (h0 : ∀ n, 0 ≤ lam n) (hs : Summable lam) (t : ℝ) (ht : 0 ≤ t) :
    Tendsto (fun N => ∏ n ∈ Finset.range N, (1 + t * lam n)⁻¹) atTop
        (𝓝 (∫ ω, Real.exp (-(t * ham lam ω)) ∂modes)) := by
  simp_rw [← fin_prod lam h0 t ht]
  refine tendsto_integral_of_dominated_convergence (fun _ => 1) (fun N => ?_)
    (integrable_const _) (fun N => ?_) ?_
  · exact Measurable.aestronglyMeasurable (by fun_prop)
  · refine Eventually.of_forall fun ω => ?_
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
    refine mul_nonneg ht (Finset.sum_nonneg fun n _ => ?_)
    have := h0 n
    positivity
  · filter_upwards [ae_sum lam h0 hs] with ω hω
    exact (Real.continuous_exp.tendsto _).comp ((hω.hasSum.tendsto_sum_nat.const_mul t).neg)

lemma euler (x : ℝ) : Tendsto (fun N => (x / 2) * ∏ n ∈ Finset.range N,
    (1 + x ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2))) atTop (𝓝 (Real.sinh (x / 2))) := by
  have h := Complex.tendsto_euler_sin_prod (((x / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
  have hp : (Real.pi : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have e : (Real.pi : ℂ) * (((x / (2 * Real.pi) : ℝ) : ℂ) * Complex.I)
      = ((x / 2 : ℝ) : ℂ) * Complex.I := by
    push_cast; field_simp
  rw [e, Complex.sin_mul_I, ← Complex.ofReal_sinh] at h
  have h2 := (Complex.continuous_im.tendsto _).comp h
  rw [Complex.im_ofReal_mul, Complex.I_im, mul_one] at h2
  refine h2.congr fun N => ?_
  have e2 : ∏ j ∈ Finset.range N, ((1 : ℂ) - (((x / (2 * Real.pi) : ℝ) : ℂ) * Complex.I) ^ 2
      / ((j : ℂ) + 1) ^ 2)
      = ((∏ n ∈ Finset.range N, (1 + x ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2)) : ℝ) : ℂ) := by
    rw [Complex.ofReal_prod]
    refine Finset.prod_congr rfl fun n _ => ?_
    have hn : (n : ℂ) + 1 ≠ 0 := by exact_mod_cast n.succ_ne_zero
    rw [mul_pow, Complex.I_sq]
    push_cast
    field_simp
    ring
  simp only [Function.comp]
  rw [e2, mul_right_comm, ← Complex.ofReal_mul, Complex.im_ofReal_mul, Complex.I_im, mul_one]

end OMA_Helpers

open MeasureTheory ProbabilityTheory Filter Topology OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_17577.main := by
  refine ⟨fun lam h0 hs t ht => ⟨ae_sum lam h0 hs, part1 lam h0 hs t ht⟩, fun x hx => ?_⟩
  have hs : Summable fun n : ℕ => x ^ 2 / (4 * Real.pi ^ 2 * ((n : ℝ) + 1) ^ 2) := by
    have h := (summable_nat_add_iff 1).2 (Real.summable_one_div_nat_pow.2 one_lt_two)
    refine (h.mul_left (x ^ 2 / (4 * Real.pi ^ 2))).congr fun n => ?_
    have := Real.pi_pos
    push_cast
    field_simp
  have h1 := part1 _ (fun n => by positivity) hs 1 zero_le_one
  simp only [one_mul] at h1
  have hne : Real.sinh (x / 2) ≠ 0 := by
    rw [Ne, Real.sinh_eq_zero]; simpa using hx
  have h2 := ((euler x).inv₀ hne).const_mul (x / 2)
  refine tendsto_nhds_unique h1 ((h2.congr fun N => ?_))
  rw [Finset.prod_inv_distrib, mul_inv, ← mul_assoc, mul_inv_cancel₀ (by simpa using hx), one_mul]
