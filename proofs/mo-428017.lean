import OMAStatements.S_mo_428017
import Mathlib

open MeasureTheory ProbabilityTheory Filter

namespace OMA_Helpers

lemma poly_top (c a5 a4 a3 a2 a1 a0 : ℝ) (hc : 0 < c) :
    Tendsto (fun x : ℝ => c * x ^ 6 + a5 * x ^ 5 + a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2
      + a1 * x + a0) atTop atTop := by
  refine tendsto_atTop_mono' _ ?_ tendsto_id
  set K := |a5| + |a4| + |a3| + |a2| + |a1| + |a0| with hK
  filter_upwards [eventually_ge_atTop 1, eventually_ge_atTop ((K + 1) / c)] with x hx hx2
  have h2 : K + 1 ≤ c * x := by
    rw [div_le_iff₀ hc] at hx2; linarith
  have key : ∀ (a : ℝ) (i : ℕ), i ≤ 5 → -(|a| * x ^ 5) ≤ a * x ^ i := by
    intro a i hi
    have h1 : x ^ i ≤ x ^ 5 := pow_le_pow_right₀ hx hi
    have h0 : 0 ≤ x ^ i := by positivity
    have h3 := mul_le_mul_of_nonneg_left h1 (abs_nonneg a)
    have h4 := mul_le_mul_of_nonneg_right (neg_abs_le a) h0
    linarith
  have k5 := key a5 5 (by norm_num)
  have k4 := key a4 4 (by norm_num)
  have k3 := key a3 3 (by norm_num)
  have k2 := key a2 2 (by norm_num)
  have k1 := key a1 1 (by norm_num)
  have k0 := key a0 0 (by norm_num)
  have h5 : x ≤ x ^ 5 := le_self_pow₀ hx (by norm_num)
  have h6 : 0 ≤ (c * x - (K + 1)) * x ^ 5 := mul_nonneg (by linarith) (by positivity)
  have h7 : (c * x - (K + 1)) * x ^ 5 = c * x ^ 6 - (|a5| * x ^ 5 + |a4| * x ^ 5 + |a3| * x ^ 5
    + |a2| * x ^ 5 + |a1| * x ^ 5 + |a0| * x ^ 5) - x ^ 5 := by rw [hK]; ring
  simp only [id, pow_one, pow_zero, mul_one] at *
  linarith

lemma int_pow (v : NNReal) (k : ℕ) : Integrable (fun z : ℝ => z ^ k) (gaussianReal 0 v) := by
  have h := (IsGaussian.memLp_id (gaussianReal 0 v) k (by simp)).integrable_norm_pow'
  rw [← integrable_norm_iff (by fun_prop)]
  simpa using h

lemma moment (v : NNReal) (n : ℕ) (x : ℝ) : ∫ z, (x + z) ^ n ∂(gaussianReal 0 v) =
    ∑ m ∈ Finset.range (n + 1),
      x ^ m * (∫ z, z ^ (n - m) ∂(gaussianReal 0 v)) * (n.choose m : ℝ) := by
  simp_rw [add_pow]
  rw [integral_finset_sum]
  · refine Finset.sum_congr rfl fun m _ => ?_
    rw [integral_mul_const, integral_const_mul]
  · intro m _
    exact ((int_pow v _).const_mul _).mul_const _

lemma m2 (v : NNReal) : ∫ z, z ^ 2 ∂(gaussianReal 0 v) = v := by
  have h := variance_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral (by fun_prop)] at h
  simpa [integral_id_gaussianReal] using h

lemma S2_form (lam : ℝ) (v : NNReal) : ∃ a5 a4 a3 a2 a1 a0 : ℝ, ∀ x : ℝ,
    -(lam * (∫ z, (x + z) ^ 4 ∂(gaussianReal 0 v)) - lam ^ 2 / 2 *
      ((∫ z, (x + z) ^ 8 ∂(gaussianReal 0 v)) - (∫ z, (x + z) ^ 4 ∂(gaussianReal 0 v)) ^ 2))
    = (8 * lam ^ 2 * v) * x ^ 6 + a5 * x ^ 5 + a4 * x ^ 4 + a3 * x ^ 3 + a2 * x ^ 2
      + a1 * x + a0 := by
  have h1 : ∫ z, z ∂(gaussianReal 0 v) = 0 := integral_id_gaussianReal
  have e8 : ∀ x : ℝ, _ := moment v 8
  have e4 : ∀ x : ℝ, _ := moment v 4
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at e8 e4
  norm_num [Nat.choose, h1, m2] at e8 e4
  generalize (∫ z, z ^ 3 ∂(gaussianReal 0 v)) = m3 at *
  generalize (∫ z, z ^ 4 ∂(gaussianReal 0 v)) = m4 at *
  generalize (∫ z, z ^ 5 ∂(gaussianReal 0 v)) = m5 at *
  generalize (∫ z, z ^ 6 ∂(gaussianReal 0 v)) = m6 at *
  generalize (∫ z, z ^ 7 ∂(gaussianReal 0 v)) = m7 at *
  generalize (∫ z, z ^ 8 ∂(gaussianReal 0 v)) = m8 at *
  refine ⟨lam ^ 2 / 2 * (56 * m3 - 8 * m3),
    lam ^ 2 / 2 * (70 * m4 - 2 * m4 - 36 * v ^ 2) - lam,
    lam ^ 2 / 2 * (56 * m5 - 48 * v * m3),
    lam ^ 2 / 2 * (28 * m6 - 12 * v * m4 - 16 * m3 ^ 2) - 6 * lam * v,
    lam ^ 2 / 2 * (8 * m7 - 8 * m3 * m4) - 4 * lam * m3,
    lam ^ 2 / 2 * (m8 - m4 ^ 2) - lam * m4, fun x => ?_⟩
  rw [e8, e4]
  ring

lemma not_int (w : NNReal) (hw : w ≠ 0) (f : ℝ → ℝ)
    (h : Tendsto (fun x => f x - x ^ 2 / (2 * w)) atTop atTop) :
    ¬ Integrable (fun x => Real.exp (f x)) (gaussianReal 0 w) := by
  intro hi
  rw [gaussianReal_of_var_ne_zero _ hw, integrable_withDensity_iff_integrable_smul'
    (measurable_gaussianPDF 0 w) (ae_of_all _ fun x => gaussianPDF_lt_top)] at hi
  obtain ⟨X, hX⟩ := (h.eventually_ge_atTop 0).exists_forall_of_atTop
  have hw' : (0 : ℝ) < w := by positivity
  set C : ℝ := (√(2 * Real.pi * w))⁻¹ with hC
  have hC0 : 0 < C := by positivity
  have hc : IntegrableOn (fun _ : ℝ => C) (Set.Ioi X) := by
    refine Integrable.mono' hi.integrableOn (by fun_prop) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with x hx
    have h1 := hX x (le_of_lt hx)
    rw [toReal_gaussianPDF, gaussianPDFReal, smul_eq_mul, mul_assoc, ← Real.exp_add,
      Real.norm_of_nonneg hC0.le]
    refine le_mul_of_one_le_right hC0.le (Real.one_le_exp ?_)
    rw [sub_zero, neg_div]
    linarith
  rw [integrableOn_const_iff] at hc
  simp [hC0.ne'] at hc

end OMA_Helpers

open OMA_Helpers in
theorem OMA.solution : type_of% @OMA.S_mo_428017.main := by
  intro lam v w hl hv hw Z M S2
  obtain ⟨a5, a4, a3, a2, a1, a0, hS⟩ := S2_form lam v
  have hS' : ∀ x, -(S2 x) = _ := hS
  have hv' : (0 : ℝ) < v := by positivity
  have hc : 0 < 8 * lam ^ 2 * (v : ℝ) := by positivity
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · refine Integrable.mono' ((integrable_exp_neg_mul_sq (b := 2 * lam) (by positivity)).const_mul
      (Real.exp lam)) (by fun_prop) (ae_of_all _ fun x => ?_)
    rw [Real.norm_of_nonneg (Real.exp_pos _).le, ← Real.exp_add]
    apply Real.exp_le_exp.2
    nlinarith [mul_nonneg hl.le (sq_nonneg (x ^ 2 - 1))]
  · intro x
    have hb : ∀ z : ℝ, Real.exp (-lam * (x + z) ^ 4) ≤ 1 := fun z => by
      apply Real.exp_le_one_iff.2
      have : 0 ≤ lam * (x + z) ^ 4 := by positivity
      linarith
    have hi : Integrable (fun z => Real.exp (-lam * (x + z) ^ 4)) (gaussianReal 0 v) :=
      Integrable.of_bound (by fun_prop) 1 (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (Real.exp_pos _).le]; exact hb z)
    have h0 : 0 < Z x := integral_exp_pos hi
    have h1 : Z x ≤ 1 :=
      (integral_mono hi (integrable_const (1 : ℝ)) hb).trans (by simp)
    exact ⟨h0, h1, neg_nonneg.2 (Real.log_nonpos h0.le h1)⟩
  · rw [← tendsto_neg_atTop_iff]
    exact (poly_top _ a5 a4 a3 a2 a1 a0 hc).congr fun x => (hS' x).symm
  · rw [← tendsto_neg_atTop_iff]
    refine ((poly_top _ (-a5) a4 (-a3) a2 (-a1) a0 hc).comp tendsto_neg_atBot_atTop).congr
      fun x => ?_
    rw [hS' x]
    simp only [Function.comp]
    ring
  · refine not_int w hw _ ?_
    refine (poly_top _ a5 a4 a3 (a2 - 1 / (2 * w)) a1 a0 hc).congr fun x => ?_
    rw [hS' x]
    ring
