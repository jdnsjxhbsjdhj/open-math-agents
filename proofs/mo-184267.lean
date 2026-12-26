import OMAStatements.S_mo_184267
import Mathlib

open MeasureTheory ProbabilityTheory

namespace OMA_Helpers

lemma integ (v : NNReal) (s : ℝ) (n : ℕ) :
    Integrable (fun x : ℝ => x ^ n * Real.exp (s * x)) (gaussianReal 0 v) :=
  integrable_pow_mul_exp_of_mem_interior_integrableExpSet (X := fun x : ℝ => x)
    (by simp) n

lemma int0 (v : NNReal) (s : ℝ) :
    ∫ x, Real.exp (s * x) ∂(gaussianReal 0 v) = Real.exp (v * s ^ 2 / 2) := by
  have h := congrFun (mgf_fun_id_gaussianReal (μ := 0) (v := v)) s
  simpa [mgf] using h

lemma int1 (v : NNReal) (s : ℝ) :
    ∫ x, x * Real.exp (s * x) ∂(gaussianReal 0 v) = v * s * Real.exp (v * s ^ 2 / 2) := by
  have h := hasDerivAt_mgf (X := fun x : ℝ => x) (μ := gaussianReal 0 v) (t := s) (by simp)
  rw [mgf_fun_id_gaussianReal] at h
  have h2 : HasDerivAt (fun t : ℝ => Real.exp (0 * t + v * t ^ 2 / 2))
      (v * s * Real.exp (v * s ^ 2 / 2)) s := by
    have h3 := ((((hasDerivAt_id s).pow 2).const_mul (v : ℝ)).div_const 2).exp
    convert h3 using 1
    · ext t; simp
    · simp; ring
  exact h.unique h2

lemma int2 (v : NNReal) : ∫ x, x ^ 2 ∂(gaussianReal 0 v) = (v : ℝ) := by
  have h := variance_fun_id_gaussianReal (μ := 0) (v := v)
  rw [variance_eq_integral measurable_id'.aemeasurable] at h
  simpa using h

lemma ff (v : NNReal) (σ : ℝ) :
    Integrable (fun x : ℝ => (1 + σ * x) ^ 2) (gaussianReal 0 v) ∧
    ∫ x, (1 + σ * x) ^ 2 ∂(gaussianReal 0 v) = 1 + σ ^ 2 * v := by
  have h1 : Integrable (fun x : ℝ => x) (gaussianReal 0 v) := by simpa using integ v 0 1
  have h2 : Integrable (fun x : ℝ => x ^ 2) (gaussianReal 0 v) := by simpa using integ v 0 2
  have e : (fun x : ℝ => (1 + σ * x) ^ 2) = fun x => (1 + 2 * σ * x) + σ ^ 2 * x ^ 2 := by
    ext x; ring
  have h3 : Integrable (fun x : ℝ => 1 + 2 * σ * x) (gaussianReal 0 v) :=
    (integrable_const _).add (h1.const_mul _)
  rw [e]
  refine ⟨h3.add (h2.const_mul _), ?_⟩
  rw [integral_add h3 (h2.const_mul _), integral_add (integrable_const _) (h1.const_mul _),
    integral_const_mul, integral_const_mul, int2, integral_id_gaussianReal]
  simp

lemma fg (v : NNReal) (σ : ℝ) :
    Integrable (fun x : ℝ => (1 + σ * x) * Real.exp (σ * x - σ ^ 2 * v / 2)) (gaussianReal 0 v) ∧
    ∫ x, (1 + σ * x) * Real.exp (σ * x - σ ^ 2 * v / 2) ∂(gaussianReal 0 v) = 1 + σ ^ 2 * v := by
  have h0 : Integrable (fun x : ℝ => Real.exp (σ * x)) (gaussianReal 0 v) := by
    simpa using integ v σ 0
  have h1 : Integrable (fun x : ℝ => x * Real.exp (σ * x)) (gaussianReal 0 v) := by
    simpa using integ v σ 1
  have e : (fun x : ℝ => (1 + σ * x) * Real.exp (σ * x - σ ^ 2 * v / 2)) =
      fun x => Real.exp (-(σ ^ 2 * v / 2)) * (Real.exp (σ * x) + σ * (x * Real.exp (σ * x))) := by
    ext x; rw [sub_eq_add_neg, Real.exp_add]; ring
  rw [e]
  refine ⟨(h0.add (h1.const_mul _)).const_mul _, ?_⟩
  rw [integral_const_mul, integral_add h0 (h1.const_mul _), integral_const_mul, int0, int1]
  have : Real.exp (-(σ ^ 2 * v / 2)) * Real.exp (v * σ ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, ← Real.exp_zero]; congr 1; ring
  linear_combination (1 + σ ^ 2 * v) * this

lemma gg (v : NNReal) (σ : ℝ) :
    Integrable (fun x : ℝ => Real.exp (σ * x - σ ^ 2 * v / 2) ^ 2) (gaussianReal 0 v) ∧
    ∫ x, Real.exp (σ * x - σ ^ 2 * v / 2) ^ 2 ∂(gaussianReal 0 v) = Real.exp (σ ^ 2 * v) := by
  have h0 : Integrable (fun x : ℝ => Real.exp ((2 * σ) * x)) (gaussianReal 0 v) := by
    simpa using integ v (2 * σ) 0
  have e : (fun x : ℝ => Real.exp (σ * x - σ ^ 2 * v / 2) ^ 2) =
      fun x => Real.exp (-(σ ^ 2 * v)) * Real.exp ((2 * σ) * x) := by
    ext x; rw [← Real.exp_add, ← Real.exp_nat_mul]; congr 1; push_cast; ring
  rw [e]
  refine ⟨h0.const_mul _, ?_⟩
  rw [integral_const_mul, int0, ← Real.exp_add]; congr 1; ring

lemma bound (a : ℝ) (ha : 0 ≤ a) (N : ℕ) :
    Real.exp (N * a) - (1 + a) ^ N ≤ N * a ^ 2 * Real.exp (N * a) := by
  have h1 : 1 + a ≤ Real.exp a := by linarith [Real.add_one_le_exp a]
  have hp := Real.exp_pos a
  have h2 : Real.exp a - (1 + a) ≤ a ^ 2 * Real.exp a := by
    have h3 := Real.add_one_le_exp (-a)
    have h4 : Real.exp (-a) * Real.exp a = 1 := by rw [← Real.exp_add]; simp
    have h5 : Real.exp a - 1 ≤ a * Real.exp a := by nlinarith
    nlinarith
  induction N with
  | zero => simp
  | succ n ih =>
    have e : Real.exp ((n + 1 : ℕ) * a) = Real.exp (n * a) * Real.exp a := by
      rw [← Real.exp_add]; congr 1; push_cast; ring
    have h6 : (1 + a) ^ n ≤ Real.exp (n * a) := by
      rw [Real.exp_nat_mul]; exact pow_le_pow_left₀ (by linarith) h1 n
    have h7 : 0 ≤ (1 + a) ^ n := by positivity
    rw [e, pow_succ]
    push_cast
    have h8 := mul_le_mul_of_nonneg_right ih hp.le
    have h9 := mul_le_mul_of_nonneg_left h2 h7
    have h10 := mul_le_mul_of_nonneg_right h6 (by positivity : 0 ≤ a ^ 2 * Real.exp a)
    nlinarith

lemma mse (σ : ℝ) (N : ℕ) (v : NNReal) :
    (∫ ω, (OMA.S_mo_184267.eulerM σ N ω - OMA.S_mo_184267.exactGBM σ v N ω) ^ 2
        ∂(Measure.pi fun _ : Fin N => gaussianReal 0 v)) =
      Real.exp (σ ^ 2 * (N * (v : ℝ))) - (1 + σ ^ 2 * (v : ℝ)) ^ N := by
  have e : (fun ω : Fin N → ℝ =>
      (OMA.S_mo_184267.eulerM σ N ω - OMA.S_mo_184267.exactGBM σ v N ω) ^ 2) =
      fun ω => (∏ i, (1 + σ * ω i) ^ 2 -
        2 * ∏ i, ((1 + σ * ω i) * Real.exp (σ * ω i - σ ^ 2 * v / 2))) +
        ∏ i, Real.exp (σ * ω i - σ ^ 2 * v / 2) ^ 2 := by
    ext ω
    have h : OMA.S_mo_184267.exactGBM σ v N ω = ∏ i, Real.exp (σ * ω i - σ ^ 2 * v / 2) := by
      rw [← Real.exp_sum, OMA.S_mo_184267.exactGBM, Finset.sum_sub_distrib, ← Finset.mul_sum]
      congr 1
      simp
      ring
    rw [h, OMA.S_mo_184267.eulerM, Finset.prod_mul_distrib, Finset.prod_pow, Finset.prod_pow]
    ring
  have i1 := Integrable.fintype_prod (ι := Fin N) (μ := fun _ => gaussianReal 0 v)
    (f := fun _ x => (1 + σ * x) ^ 2) (fun _ => (ff v σ).1)
  have i2 := Integrable.fintype_prod (ι := Fin N) (μ := fun _ => gaussianReal 0 v)
    (f := fun _ x => (1 + σ * x) * Real.exp (σ * x - σ ^ 2 * v / 2)) (fun _ => (fg v σ).1)
  have i3 := Integrable.fintype_prod (ι := Fin N) (μ := fun _ => gaussianReal 0 v)
    (f := fun _ x => Real.exp (σ * x - σ ^ 2 * v / 2) ^ 2) (fun _ => (gg v σ).1)
  have i4 : Integrable (fun ω : Fin N → ℝ => ∏ i, (1 + σ * ω i) ^ 2 -
      2 * ∏ i, ((1 + σ * ω i) * Real.exp (σ * ω i - σ ^ 2 * v / 2)))
      (Measure.pi fun _ : Fin N => gaussianReal 0 v) := i1.sub (i2.const_mul 2)
  rw [e, integral_add i4 i3, integral_sub i1 (i2.const_mul 2),
    integral_const_mul,
    integral_fintype_prod_eq_pow (fun x : ℝ => (1 + σ * x) ^ 2),
    integral_fintype_prod_eq_pow (fun x : ℝ => (1 + σ * x) * Real.exp (σ * x - σ ^ 2 * v / 2)),
    integral_fintype_prod_eq_pow (fun x : ℝ => Real.exp (σ * x - σ ^ 2 * v / 2) ^ 2),
    (ff v σ).2, (fg v σ).2, (gg v σ).2, Fintype.card_fin, ← Real.exp_nat_mul,
    show σ ^ 2 * (N * (v : ℝ)) = N * (σ ^ 2 * v) by ring]
  ring

end OMA_Helpers

theorem OMA.solution : type_of% @OMA.S_mo_184267.main := by
  intro σ N v
  have h := OMA_Helpers.mse σ N v
  refine ⟨h, ?_⟩
  rw [h, show σ ^ 2 * (N * (v : ℝ)) = N * (σ ^ 2 * v) by ring]
  exact OMA_Helpers.bound _ (by positivity) N
