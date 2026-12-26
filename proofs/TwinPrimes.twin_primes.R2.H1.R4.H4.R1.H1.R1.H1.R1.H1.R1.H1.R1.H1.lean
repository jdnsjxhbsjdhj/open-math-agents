import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1
import Mathlib
/-!
The long free factor in the first-mark prefix.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
section H2RotatedEuler

/-! Mertens' second and third estimates with quantitative remainders. -/
-- Credit: @ZJU-LAPUTA
-- The Euler--Maclaurin and Mertens proofs were adapted from PrimeNumberTheoremAnd,
-- version 0f15a38c619298b5cd786d39a84dd4bb8997324c (Apache License 2.0).

section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
noncomputable def B1 (x : ℝ) : ℝ := x - ⌊x⌋₊ - 1 / 2
lemma aestronglyMeasurable_B1 : AEStronglyMeasurable B1 := by
  unfold B1
  fun_prop
lemma abs_B1_le_half {x : ℝ} (hx : 0 ≤ x) : |B1 x| ≤ 1 / 2 := by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]
lemma integral_deriv_mul_add_const (c : 𝕜) (hab : a ≤ b) (h_int : IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) :
    ∫ t in a..b, (t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b, f t := by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a, b]], HasDerivAt (fun (t : ℝ) ↦ t + c) 1 t := by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K := 𝕜)) using 1
    simp
  replace hf_diff := fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp
lemma intervalIntegrable_deriv_mul_B1 (ha : 0 ≤ a) (hab : a ≤ b) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b := by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by unfold B1; fun_prop) (M := 1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab, Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)
lemma integral_deriv_mul_floor_add_one (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t) (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∫ t in a..b, deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b, f t) - ∫ t in a..b, deriv f t * B1 t := by
  calc
  _ = ∫ t in a..b, (deriv f t * (t + 1 / 2) -deriv f t * B1 t) := by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b, deriv f t * (t + 1 / 2)) - ∫ t in a..b, deriv f t * B1 t := by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]
theorem sum_eq_integral_add_integral_deriv (ha : 0 ≤ a) (hab : a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b, DifferentiableAt ℝ f t)
    (h_cont : ContinuousOn (deriv f) [[a, b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b, f t) + ∫ t in a..b, deriv f t * B1 t  := by
  have := sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one, sum_const, Nat.card_Icc, tsub_zero, nsmul_eq_mul, Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end

theorem Filter.EventuallyEq.iff_eventually {α : Type _} {β : Type _} {l : Filter α} {f g : α → β} : f =ᶠ[l] g ↔ ∀ᶠ (x : α) in l, f x = g x := by rfl
namespace Real
open Filter Asymptotics
theorem inv_log_eq_o_one : (fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)) := by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp
theorem one_eq_o_log_log : (fun _ ↦ (1:ℝ)) =o[atTop] (fun x ↦ log (log x)) := by
    simp only [isLittleO_one_left_iff, norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp (tendsto_log_atTop.comp tendsto_log_atTop)
end Real
section Issue1584
open MeasureTheory Set Filter Topology
private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v : ℝ => Real.log v * Real.exp (-v)) (Ioi 0) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ), integrableOn_union]
  constructor
  ·
    have hlog : IntegrableOn (fun v : ℝ => Real.log v) (Ioc 0 1) volume := by
      have := (intervalIntegral.intervalIntegrable_log' (a := 0) (b := 1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      have h2 : Real.exp (-v) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v), Real.exp_pos (-v)]
  ·
    have hexp : IntegrableOn (fun v : ℝ => (2 : ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume := by
      exact (integrableOn_exp_mul_Ioi (by norm_num : (-1/2 : ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1 : (1 : ℝ) ≤ v := le_of_lt hv
      have hvpos : (0 : ℝ) < v := by linarith
      rw [norm_mul, Real.norm_eq_abs, Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v) := abs_of_pos (Real.exp_pos _)
      rw [hlogabs, hexpabs]
      have hlogv : Real.log v ≤ v := (Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      have hvexp : v ≤ 2 * Real.exp (v/2) := by
        have := Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      have hstep : Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v) := by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq : 2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v) := by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep
private lemma integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) = deriv Real.Gamma 1 := by
  set I : ℝ := ∫ t in Ioi (0:ℝ), Real.log t * Real.exp (-t) with hI
  have h1 := Complex.hasDerivAt_GammaIntegral (s := (1 : ℂ)) (by norm_num)
  have hval : (∫ t : ℝ in Ioi 0, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I : ℂ) := by
    have key : ∀ t : ℝ, (↑t : ℂ) ^ ((1 : ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t) : ℝ) : ℂ) := by
      intro t
      rw [sub_self, Complex.cpow_zero, one_mul, Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal, hI]
  rw [hval] at h1
  have h2 : HasDerivAt Complex.Gamma (I : ℂ) 1 := by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  have h3 := h2.real_of_complex
  have h4 : HasDerivAt Real.Gamma I 1 := by
    have hcongr : (fun x : ℝ => (Complex.Gamma ↑x).re) = Real.Gamma := by
      funext x
      rw [Complex.Gamma_ofReal, Complex.ofReal_re]
    rw [hcongr, Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]
private theorem mul_integ_log_log_eq_aux (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1 := by
  have hs0 : 0 < s - 1 := by linarith
  set f : ℝ → ℝ := fun x => (s - 1) * Real.log x with hf_def
  set f' : ℝ → ℝ := fun x => (s - 1) / x with hf'_def
  set g : ℝ → ℝ := fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def
  have hf1 : f 1 = 0 := by simp [hf_def]
  have hf_cont : ContinuousOn f (Ici 1) := by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
    linarith
  have hft : Tendsto f atTop atTop := by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop
  have hff' : ∀ x ∈ Ioi (1:ℝ), HasDerivWithinAt f (f' x) (Ioi x) x := by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne : x ≠ 0 := by linarith
    have := (Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2 : HasDerivAt f ((s - 1) * x⁻¹) x := this
    have : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  have hmono : StrictMonoOn f (Ici 1) := by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi : f '' Ioi 1 = Ioi 0 := by
    ext y
    simp only [Set.mem_image, mem_Ioi]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 < Real.log x := Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici : f '' Ici 1 = Ici 0 := by
    ext y
    simp only [Set.mem_image, mem_Ici]
    constructor
    · rintro ⟨x, hx, rfl⟩
      have : 0 ≤ Real.log x := Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have hg_cont : ContinuousOn g (f '' Ioi 1) := by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff, Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  have hg1 : IntegrableOn g (f '' Ici 1) := by
    rw [himg_Ici, integrableOn_Ici_iff_integrableOn_Ioi]
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have : g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  have hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1) := by
    have hff'_Ici : ∀ x ∈ Ici (1:ℝ), HasDerivWithinAt f (f' x) (Ici 1) x := by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne : x ≠ 0 := by linarith
      have hd : HasDerivAt f ((s - 1) * x⁻¹) x := (Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq : (s - 1) * x⁻¹ = f' x := by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    have hinj : InjOn f (Ici 1) := hmono.injOn
    have hiff := integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s := Ici (1:ℝ)) (f := f) (f' := f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos : (0:ℝ) < x := by linarith
    have hf'pos : 0 < f' x := by rw [hf'_def]; positivity
    simp only [smul_eq_mul, Function.comp, abs_of_pos hf'pos]
    ring
  have hcov := integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  have hrhs : ∫ u in Ioi (0:ℝ), g u = deriv Real.Gamma 1 - Real.log (s - 1) := by
    have e1 : IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2 : IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit : (fun u => g u)
        = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u) := by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ), g u)
        = ∫ u in Ioi (0:ℝ), (Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u))
        from by rw [hsplit] ]
    rw [integral_sub e1 e2, integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul, integral_exp_neg_Ioi_zero, mul_one]
  have hlhs : ∫ x in Ioi (1:ℝ), (g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ), Real.log (Real.log x) * x ^ (-s) := by
    have hpt : ∀ x ∈ Ioi (1:ℝ), (g ∘ f) x * f' x
        = (s - 1) * (Real.log (Real.log x) * x ^ (-s)) := by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos : (0:ℝ) < x := by linarith
      have hlogpos : 0 < Real.log x := Real.log_pos hx
      have hlogne : Real.log x ≠ 0 := ne_of_gt hlogpos
      have hs1ne : s - 1 ≠ 0 := ne_of_gt hs0
      simp only [Function.comp, hf_def, hg_def, hf'_def]
      rw [Real.log_mul hs1ne hlogne]
      have hexp : Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)) := by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]
      have hx1 : x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s) := by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1 : ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1 : ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1) + Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt, integral_const_mul]
  rw [hlhs, hrhs] at hcov
  rw [hcov]
  ring
end Issue1584
namespace Mertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
lemma sum_Ioc_one_eq_sum_Ioc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf : f 1 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Ioc 0 x, f n := by
  rw [(by rfl : Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_eq {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n =
      x * log x - (x - ⌊x⌋₊ - 1 / 2) * log x - x + 1 + ∫ t in 1..x, (t - ⌊t⌋₊ - 1 / 2) / t := by
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  have : 1 = ⌊(1 : ℝ)⌋₊ := by simp
  nth_rw 1 [this]
  rw [sum_eq_integral_add_integral_deriv (by norm_num) hx (fun _ _ ↦ (by fun_prop (disch := grind)))]
  · simp only [log_one, B1, Nat.floor_one, Nat.cast_one, sub_self, zero_sub,
    RCLike.ofReal_real_eq_id, id_eq, mul_neg, zero_mul, neg_zero, integral_log, mul_zero, sub_zero,
    deriv_log']
    ring_nf
    congr
    ext
    ring
  · simp only [deriv_log', Set.uIcc_of_le hx]
    fun_prop (disch := grind)
theorem sum_log_le {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x := by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x := by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x := by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b : ℝ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∫ t in a..b, log t ≤ log b * (b - a) := by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b := by
    intro t ht
    rw [Set.uIoc_of_le hab, Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs, intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x : ℝ} (hx : 1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x := by
  have one_le_floor : 1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n := by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1), log n := by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1 : ℕ)) := by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t := by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x, log t) - ∫ t in ⌊x⌋₊..x, log t := by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add, intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x, log t) - log x := by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x := by simp only [integral_log, log_one, mul_zero, sub_zero, ge_iff_le,
    tsub_le_iff_right, sub_add_cancel, le_add_iff_nonneg_right, zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith : 0 ≤ x)]
theorem sum_log_eq_log_factorial (x : ℝ) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n = log (Nat.floor x).factorial := by
    rw [←prod_Ico_id_eq_factorial, ←log_prod, prod_natCast]
    · congr
    intro x hx
    simp at hx ⊢; grind
theorem sum_log_eq_sum_mangoldt {x : ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n : ℕ, log n = (Λ * zeta) n := by simp [vonMangoldt_mul_zeta]
  simp_rw [this, sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
theorem sum_mangoldt_div_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x := by
    grind
theorem E₁Λ.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x  ≥ -2 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ log 4 + 4 := by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d) := by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1) := by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d := by
    simp_rw [mul_add, mul_one]
    rw [Finset.sum_add_distrib, sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x := by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
theorem sum_mangoldt_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4 := by
  grind [E₁Λ.le hx, E₁Λ.ge hx, log_nonneg]
theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun x hx ↦ sum_mangoldt_div_eq_log hx⟩
theorem E₁Λ.bounded : E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)) := by
  simp only [isBigO_iff, norm_eq_abs, norm_one, mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4, 1, fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩
theorem one_eq_o_log : (fun _ ↦ (1:ℝ)) =o[atTop] (fun x ↦ log x) := by
    simp only [isLittleO_one_left_iff, norm_eq_abs]
    exact tendsto_abs_atTop_atTop.comp tendsto_log_atTop
theorem sum_mangoldt_div_eq_log' :
    (fun x ↦ ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d) ~[atTop] (fun x ↦ log x) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log)
    convert! E₁Λ.bounded using 1
noncomputable abbrev E₁p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x
theorem sum_log_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p = log x + E₁p x := by
    grind
theorem E₁p.le_E₁Λ (x : ℝ) :
    E₁p x ≤ E₁Λ x := by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have : 0 ≤ Λ p := vonMangoldt_nonneg
    positivity
theorem E₁p.le {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≤ log 4 + 4 := by
    linarith [E₁Λ.le hx, E₁p.le_E₁Λ x]
noncomputable abbrev E₁ : ℝ := ∑' p : ℕ, if p.Prime then (log p) / (p*(p-1)) else 0
lemma E₁.summand_nonneg (p : ℕ) : 0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0 := by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p : ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable : Summable (fun p : ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0) := by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num: 1 < (3 : ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num : 0 < (1 : ℝ) / 2)]
    · have denom : (n : ℝ) * ((n : ℝ) - 1) ≥ n ^ 2/ 2 := by
        rw [sq, mul_div_assoc]
        gcongr
        suffices (n : ℝ) ≥ 2 by linarith
        exact_mod_cast h.two_le
      grw [denom]
      · apply le_of_eq
        rw [← Real.rpow_natCast]
        field_simp
        rw [mul_div_assoc, ← Real.rpow_sub (mod_cast h.pos)]
        norm_num
        rw [Real.rpow_neg (Nat.cast_nonneg _)]
        field
      · exact div_pos (pow_pos (mod_cast h.pos) _) (by norm_num)
    · apply mul_nonneg (Nat.cast_nonneg _)
      suffices 1 ≤ (n : ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0) := by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have : (t + 2) ≠ 0 := by simp; linarith
    fun_prop (disch := grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have : (t + 2) ^ 2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch := grind)) (by fun_prop) (by simp; grind), deriv_comp_add_const, deriv_log]
    simp
    field_simp
    simp only [mul_zero, tsub_le_iff_right, zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1, rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0, 0 ≤ log (t + 2) / (t + 2) ^ 2 := by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x := by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f := (fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d' := (1 : ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith : t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0) := by
  have : Tendsto (fun (t : ℝ) ↦ t + 2) atTop atTop := by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g := (fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f := (fun t ↦ -log t / t)) (a := 0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0) := by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq
private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0, log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2 := by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf
private lemma summable_log_div_sq :
    Summable (fun (n : ℕ)↦ log (n + 3) / (n + 3) ^ 2) := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n : ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg
private lemma sum_log_div_sq_le :
    ∑' (n : ℕ), log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2 := by
  let g : ℝ → ℝ := (fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n : ℕ), g (n + 1 : ℕ):= by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0, g x := by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq
theorem E₁.le : E₁ ≤ (5 * log 2 + 3) / 4 := by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n : ℕ), if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0 := by
    rw [← E₁.summable.sum_add_tsum_nat_add 3, (by rfl : range 3 = {0, 1, 2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n : ℕ), (3 / 2) * (log (n + 3) / (n + 3) ^ 2) := by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith : (n + 2 : ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n : ℕ), log (n + 3) / (n + 3) ^ 2 := by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl
theorem E₁.nonneg : E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg
theorem E₁Λ.le_E₁p_add_E₁ {x : ℝ} (hx : 1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁ := by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply, ite_div, zero_div, ← sum_filter, Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k : ℝ))⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, (log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p ^ k : ℕ) := by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div, Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p, log p / (p * (p - 1)) := by
      gcongr with p hp
      simp only [mem_filter, mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl : Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have : (p : ℝ) ≠ 0 := by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
theorem E₁p.ge {x : ℝ} (hx : 1 ≤ x) :
    E₁p x ≥ -2 - E₁ := by
    linarith [E₁Λ.le_E₁p_add_E₁ hx, E₁Λ.ge hx]
theorem sum_log_prime_div_eq_log {x : ℝ} (hx : 1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p - log x| ≤ log 4 + 4 := by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have : log 2 > 0 := by apply log_pos; norm_num
    have : log 4 = 2 * log 2 := by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx, E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c := by
  exact ⟨log 4 + 4, (by positivity), fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩
theorem sum_log_prime_div_eq_log' : E₁p =O[atTop] (fun _ ↦ (1:ℝ)) := by
    simp only [isBigO_iff, norm_eq_abs, one_mem, CStarRing.norm_of_mem_unitary, mul_one,
      eventually_atTop, E₁p]
    exact ⟨ log 4 + 4, 1, fun _ ↦ sum_log_prime_div_eq_log ⟩
theorem sum_log_prime_div_eq_log'' : (fun x ↦ ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (log p) / p) ~[atTop] (fun x ↦ log x) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log)
    convert! sum_log_prime_div_eq_log' using 1
noncomputable abbrev γ : ℝ := (∫ t in Set.Ioi 2, E₁Λ t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂Λ (x : ℝ) : ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ
lemma sum_Ioc_one_eq_sum_Icc_zero {f : ℕ → ℝ} {x : ℕ} (hx : 1 ≤ x) (hf1 : f 1 = 0) (hf0 : f 0 = 0) :
    ∑ n ∈ Ioc 1 x, f n = ∑ n ∈ Icc 0 x, f n := by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x : ℝ} (hx : 2 ≤ x) (f : ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2) := by
  let g : ℕ → ℝ := (fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1) := by simp_all
    simp [g, this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f := (fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx, mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1) := by linarith
      simp [g, this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have : log t ^2 ≠ 0 := by simp; grind
    fun_prop (disch := grind)
private theorem integrable_const_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have : log t ≠ 0 := by simp; grind
    have : DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t := by
      fun_prop (disch := grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
private theorem integrable_E₁Λ_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop (disch := apply measurable_from_top))
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
private theorem integrable_E₁p_div_mul_log_sq {x : ℝ} (hx : 2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume := by
  obtain ⟨c, hc1, hc2⟩ := E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop (disch := apply measurable_from_top))
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div, norm_eq_abs, norm_mul, norm_pow, sq_abs, abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x : ℝ} (hx : 1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x) := by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind), deriv_log]
  field
lemma integral_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    ∫ t in 2..x, 1 / (t * log t) = log (log x) - log (log 2) := by
  rw [← intervalIntegral.integral_deriv_eq_sub (f := fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    have : log t ≠ 0 := by simp; grind
    fun_prop (disch := grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f := (fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      have : log t ≠ 0 := by simp; grind
      fun_prop (disch := grind)
    · intro t ht
      rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma intervalIntegrable_one_div_mul_log {x : ℝ} (hx : 2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x := by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
  have : log t ≠ 0 := by simp; grind
  fun_prop (disch := grind)
theorem E₂Λ.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) := by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field : Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁Λ t / (t * log t ^ 2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), sum_mangoldt_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x : ℝ) in 2..x, E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁Λ t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)
private theorem integ_div_mul_log_sq {x : ℝ} (c : ℝ) (hx : 2 ≤ x) :
    ∫ t in Set.Ioi x, c / (t * log t^2) = c / log x := by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m := 0) (f := fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
theorem E₂Λ.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂Λ.eq hx, abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≥ - 2 / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
theorem E₂Λ.bound : E₂Λ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6, 2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂Λ.bound' : E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)) := E₂Λ.bound.trans_isLittleO inv_log_eq_o_one
theorem log_zeta_eq_sum (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n, Λ n / (n^s * log n) := by
  have hsc : (1 : ℝ) < ((s : ℂ)).re := by simpa using hs
  have hep := riemannZeta_eulerProduct_exp_log (s := (s : ℂ)) hsc
  set S : ℂ := ∑' p : Nat.Primes, -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) with hS
  have hcpow : ∀ p : Nat.Primes, (p : ℂ) ^ (-(s : ℂ)) = (((p : ℝ) ^ (-s) : ℝ) : ℂ) := by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  set z : Nat.Primes → ℝ := fun p => (p : ℝ) ^ (-s) with hz
  have hz_pos : ∀ p : Nat.Primes, 0 < z p := fun p => by
    have : (0 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p : Nat.Primes, z p < 1 := by
    intro p
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    change (p : ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity), inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1, by linarith⟩)
  have hterm : ∀ p : Nat.Primes,
      -Complex.log (1 - (p : ℂ) ^ (-(s : ℂ))) = ((-Real.log (1 - z p) : ℝ) : ℂ) := by
    intro p
    rw [hcpow p]
    have h1z : (0 : ℝ) < 1 - z p := by have := hz_lt_one p; linarith
    rw [show (1 : ℂ) - ((z p : ℝ) : ℂ) = (((1 - z p : ℝ)) : ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring
  set Sr : ℝ := ∑' p : Nat.Primes, -Real.log (1 - z p) with hSr
  have hSeq : S = (Sr : ℂ) := by
    rw [hS, hSr, Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim : S.im = 0 := by rw [hSeq]; exact Complex.ofReal_im _
  have hSre : S.re = Sr := by rw [hSeq]; exact Complex.ofReal_re _
  have hlog_zeta : Complex.log (riemannZeta (s : ℂ)) = S := by
    rw [← hep, Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]
  have hkey : Real.log (riemannZeta (s : ℂ)).re = Sr := by
    have hζim : (riemannZeta (s : ℂ)).im = 0 := riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq : riemannZeta (s : ℂ) = ((riemannZeta (s : ℂ)).re : ℂ) := by
      apply Complex.ext <;> simp [hζim]
    have : Real.log (riemannZeta (s : ℂ)).re
        = (Complex.log (riemannZeta (s : ℂ))).re := by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this, hlog_zeta, hSre]
  rw [hkey]
  have habs : ∀ p : Nat.Primes, |z p| < 1 := by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p : Nat.Primes,
      HasSum (fun n : ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double : Sr = ∑' (p : Nat.Primes) (n : ℕ), (z p) ^ (n + 1) / (n + 1) := by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
  have hsummable_z : Summable z := Nat.Primes.summable_rpow.mpr (by linarith)
  have hsummable_prime : Summable (fun p : Nat.Primes => -Real.log (1 - z p)) := by
    have := Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1
  have hg_nonneg : ∀ pk : Nat.Primes × ℕ, 0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1) := by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g : Summable (fun pk : Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)) := by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm
  have hpoint : ∀ (p : Nat.Primes) (n : ℕ),
      Λ ((p : ℕ) ^ (n + 1)) /
        ((((p : ℕ) ^ (n + 1) : ℕ) : ℝ) ^ s * Real.log (((p : ℕ) ^ (n + 1) : ℕ) : ℝ))
      = (z p) ^ (n + 1) / (n + 1) := by
    intro p n
    have hp1 : (1 : ℝ) < (p : ℝ) := by exact_mod_cast p.prop.one_lt
    have hlogp : 0 < Real.log (p : ℝ) := Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n), vonMangoldt_apply_prime p.prop]
    have hcast : (((p : ℕ) ^ (n + 1) : ℕ) : ℝ) = (p : ℝ) ^ (n + 1) := by push_cast; ring
    rw [hcast, Real.log_pow]
    rw [show (z p) ^ (n + 1) = ((p : ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p : ℝ) ^ (-s)) (n + 1),
        ← Real.rpow_natCast ((p : ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring
  set F : ℕ → ℝ := fun n => Λ n / ((n : ℝ) ^ s * Real.log n) with hF
  have hsupp : Function.support F ⊆ {n : ℕ | IsPrimePow n} := by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_ofPred_eq]
    by_contra hpp
    apply hn
    simp only [hF, vonMangoldt_eq_zero_iff.mpr hpp, zero_div]
  have hprod_eq : (∑' pk : Nat.Primes × ℕ, (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m : {n : ℕ // IsPrimePow n}, F m.val := by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m : {n : ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply, hF]
    exact (hpoint pk.1 pk.2).symm
  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable), hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp
section
open MeasureTheory Set
namespace LogZetaInteg
private noncomputable def c (d : ℕ) : ℝ := Λ d / (d * Real.log d)
private noncomputable def f (s : ℝ) (d : ℕ) (x : ℝ) : ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x
@[simp] private lemma c_zero : c 0 = 0 := by simp [c]
@[simp] private lemma c_one : c 1 = 0 := by simp [c, vonMangoldt_apply_one]
private lemma c_nonneg (d : ℕ) : 0 ≤ c d := by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have : (0:ℝ) ≤ (d:ℝ) := Nat.cast_nonneg d
    have hlog : 0 ≤ Real.log d := Real.log_natCast_nonneg d
    positivity
private lemma summable_log_rpow_div_rpow (a : ℝ) {s : ℝ} (hs : 1 < s) :
    Summable (fun n : ℕ => (Real.log n) ^ a / (n:ℝ) ^ s) := by
  have hε : (0:ℝ) < (s - 1) / 2 := by linarith
  refine summable_of_isBigO_nat (g := fun n : ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho : (fun x : ℝ => (Real.log x) ^ a) =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul : (fun x : ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s) := by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x : ℝ => (x ^ s)⁻¹) atTop)
    have heq : (fun x : ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x : ℝ => x ^ ((s - 1) / 2 - s)) := by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop
private lemma summable_vonMangoldt_div_rpow (s : ℝ) (hs : 1 < s) :
    Summable (fun n : ℕ => (Λ n : ℝ) / (n:ℝ) ^ s) := by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log
private lemma summable_c_term (s : ℝ) (hs : 1 < s) :
    Summable (fun d : ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))) := by
  have hs1 : (0:ℝ) < s - 1 := by linarith
  have hlog2 : (0:ℝ) < Real.log 2 := Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  ·
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd, Real.zero_rpow (by linarith : (1 - s) ≠ 0)]
    · positivity
  ·
    rcases lt_or_ge d 2 with hd | hd
    · have hc : c d = 0 := by interval_cases d <;> simp
      rw [hc, zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2 : (2:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd
      have hd0 : (0:ℝ) < (d:ℝ) := by linarith
      have hlogge : Real.log 2 ≤ Real.log d := Real.log_le_log (by norm_num) hd2
      have hds : (0:ℝ) < (d:ℝ) ^ s := Real.rpow_pos_of_pos hd0 s
      have hkey : c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)) := by
        unfold c
        rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hd0, Real.rpow_one, Real.rpow_neg hd0.le]
        field_simp
      have hcb : (d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey, show (1 / (Real.log 2 * (s - 1))) * ((Λ d : ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb
theorem log_zeta_eq_integ_aux (s : ℝ) (hs : 1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1, (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) := by
  rw [Mertens.log_zeta_eq_sum s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s) := by
    intro x hx
    simp only [Mertens.E₂Λ, c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d : ℕ, f s d x := by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0 : (0:ℝ) ≤ x := by have := hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s := Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx : (d:ℝ) ≤ x := by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc, not_and, not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor : ⌊x⌋₊ < d := hd hd0
        have hdx : x < (d:ℝ) := by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul, MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR : (1:ℝ) ≤ (d:ℝ) := by exact_mod_cast hd0
    have hdR0 : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    set A : Set ℝ := Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae : A =ᵐ[volume] Set.Ioi (d:ℝ) := by
      have h1 : A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ) : Set ℝ) :=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici, max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) hdR0,
      show (-s + 1 : ℝ) = 1 - s by ring]
    have hs1 : (1 - s) ≠ 0 := by linarith
    have hs2 : (s - 1) ≠ 0 := by linarith
    field_simp
    ring
  have hint : ∀ d : ℕ, MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)) := by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith : (-s:ℝ) < -1) (by norm_num : (0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff, Set.mem_Ici, Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d : ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)) := by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn : 0 ≤ f s d x := by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd : (d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs, abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d : ℕ, f s d x
      = ∑' d : ℕ, ∫ x in Set.Ioi (1:ℝ), f s d x := by
    refine (MeasureTheory.integral_tsum_of_summable_integral_norm hint ?_).symm
    apply (summable_c_term s hs).congr
    intro d
    exact (hnorm_int d).symm
  rw [hinterchange]
  simp_rw [hperterm]
  rw [← tsum_mul_left]
  apply tsum_congr
  intro d
  rcases Nat.eq_zero_or_pos d with hd0 | hd0
  · subst hd0; simp
  · have hdR : (0:ℝ) < (d:ℝ) := by exact_mod_cast hd0
    have hsub : (d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ) := by
      rw [show (1 - s : ℝ) = -s + 1 by ring, Real.rpow_add hdR, Real.rpow_one]
    have hs1 : s - 1 ≠ 0 := by linarith
    have hneg : (d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹ := by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub, hneg]
    field_simp
end LogZetaInteg
end
private theorem log_zeta_eq_integ (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1, (log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.log_zeta_eq_integ_aux s hs
private theorem mul_integ_log_log_eq (s : ℝ) (hs : 1 < s) :
    (s - 1) * ∫ x in .Ioi 1, log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  mul_integ_log_log_eq_aux s hs
private theorem mul_integ_gamma_eq (s) (hs : 1 < s) : (s - 1) * ∫ x in .Ioi 1, γ * x^(-s) = γ := by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s), one_rpow] <;>
    grind
private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s : ℝ} (hc : 0 < c) (has : a + 1 < s) {f : ℝ → ℝ} (hf : Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c) := by
  have hg : MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos : (0:ℝ) < x := hc.trans hx
  have hxs : (0:ℝ) < x ^ (-s) := Real.rpow_pos_of_pos hxpos _
  rw [norm_mul, norm_eq_abs, norm_eq_abs, abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s) := by rw [mul_assoc, ← Real.rpow_add hxpos, sub_eq_add_neg]
private theorem integrableOn_log_log_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num : (1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hll : MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2) := by
      have h : IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2 := by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num : (1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1] : 0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul : MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2) := by
      apply hll.bdd_mul (c := 1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs, abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1] : (0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1 := Real.one_rpow _
    simpa [mul_comm] using hmul
  ·
    set ε := (s - 1) / 2 with hε
    have hεpos : 0 < ε := by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := ε) (B := 1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1 : (1:ℝ) ≤ x ^ ε := Real.one_le_rpow (by linarith) hεpos.le
    have hlogx : 0 < log x := Real.log_pos (by linarith)
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hmono : log 2 ≤ log x := Real.log_le_log (by norm_num) (by linarith)
    have hub : log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x := (Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε := Real.log_le_rpow_div (by linarith) hεpos
    have hlb : log (log 2) ≤ log (log x) := Real.log_le_log hlog2 hmono
    have hxε : 0 ≤ x ^ ε / ε := by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε := by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε := le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1 : x ^ ε / ε = 1 / ε * x ^ ε := by ring
          rw [add_mul]; linarith
private theorem integrableOn_γ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1) := by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ
private theorem integrableOn_E₂Λ_mul_rpow (s : ℝ) (hs : 1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1) := by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num : (1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hsub : Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1 := fun x hx => hx.1
    have h1 := (integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2 := (integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb : MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor : ⌊ x ⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1], by push_cast; linarith [hx.2]⟩
    have hsum : (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0 := by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  ·
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a := 0) (B := (log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2 : 0 < log 2 := Real.log_pos (by norm_num)
    have hc : 0 ≤ log 4 + 6 := by positivity
    rw [Real.rpow_zero, mul_one]
    have hb2 : (log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2
private theorem log_zeta_eq (s : ℝ) (hs : 1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x^(-s) := by
  rw [log_zeta_eq_integ s hs]
  have key : (∫ x in Set.Ioi 1, (log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1, log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1, γ * x ^ (-s))
        + (∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)) := by
    rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← MeasureTheory.integral_add (f := fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g := fun x => E₂Λ x * x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  rw [key, mul_add, mul_add, mul_integ_log_log_eq s hs, mul_integ_gamma_eq s hs]
private lemma zeta_pole_mul_re_tendsto_one :
    Filter.Tendsto (fun s : ℝ => (s - 1) * (riemannZeta (s : ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) := by
  have hofReal :
      Filter.Tendsto (fun s : ℝ => (s : ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1 : ℂ) ({1} : Set ℂ)ᶜ) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s : ℝ => ((s : ℂ) - 1) * riemannZeta (s : ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s : ℝ => (((s : ℂ) - 1) * riemannZeta (s : ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1 : ℝ)) :=
    (Complex.continuous_re.tendsto (1 : ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub, Complex.ofReal_mul] using hreal
private theorem log_zeta_limit :
    Filter.Tendsto
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  have hlog :
      Filter.Tendsto
        (fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num : (1 : ℝ) ≠ 0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq :
      (fun s : ℝ => Real.log (riemannZeta (s : ℂ)).re + Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s : ℝ => Real.log ((s - 1) * (riemannZeta (s : ℂ)).re) := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos : 0 < s - 1 := sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos : 0 < (riemannZeta (s : ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)
section
open MeasureTheory Set
private lemma measurable_E₂Λ : Measurable E₂Λ := by fun_prop
private lemma E₂Λ_eq_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    E₂Λ x = - log (log x) - γ := by
  obtain ⟨h1, h2⟩ := hx
  have hf : ⌊x⌋₊ = 1 := by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le, by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp
private lemma abs_E₂Λ_le_on_Ioo {x : ℝ} (hx : x ∈ Set.Ioo (1 : ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1, hx2⟩ := hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2 := by
    have hxpos : (0:ℝ) < x := by linarith
    have hlogx_pos : 0 < log x := Real.log_pos hx1
    have hxm1 : 0 < x - 1 := by linarith
    have hub : log x ≤ x - 1 := by have := Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2 : (x - 1) / 2 ≤ log x := by
      have h := Real.log_le_sub_one_of_pos (x := 1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity), Real.log_one] at h
      simp only [zero_sub] at h
      have h12 : (x - 1) / 2 ≤ 1 - 1 / x := by
        rw [← sub_nonneg]
        have e : (1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x) := by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1, hx2]) (by positivity)
      linarith
    have hupper : log (log x) ≤ log (x - 1) := Real.log_le_log hlogx_pos hub
    have hlower : log (x - 1) - log 2 ≤ log (log x) := by
      have := Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2 : (0:ℝ) ≤ log 2 := Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have := neg_abs_le (log (x - 1)); linarith,
          by have := le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1, hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h := abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith
private lemma abs_E₂Λ_le_const {x : ℝ} (hx : 2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
private lemma integrableOn_log_sub_one_bound :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume := by
  have hlog : IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume := by
    have h0 : IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1 : IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc : IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1 : ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum : IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo
private lemma integrableOn_E₂Λ_Ioo {X : ℝ} (_hX : 2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume := by
  have hsub : Set.Ioo (1 : ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X := by
    intro x hx; simp only [Set.mem_Ioo, Set.mem_union, Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1, h⟩
    · exact Or.inr ⟨h, hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg := integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g := fun _ => (log 4 + 6) / log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_const hx.1
private lemma sub_one_mul_integral_E₂Λ_tendsto :
    Filter.Tendsto (fun s : ℝ => (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨X₀, hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := by
    have := E₂Λ.bound'.def (by positivity : (0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs, abs_one, mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X := max X₀ 2 with hXdef
  have hX2 : 2 ≤ X := le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2 := fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0 : 0 ≤ B := setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)), by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1 : s - 1 < min 1 (ε / 2 / (B + 1)) := by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1 : 0 < s - 1 := by linarith
  have hintAbs : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume := by
    have h2 : IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX : IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) := by
    have hu : Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu, setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B := by
    rw [hBdef]
    have ha : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume := (integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc : IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1 : (1:ℝ) ≤ x := by have := hx.1; linarith
    have hle1 : x ^ (-s) ≤ 1 := Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1 := by gcongr
      _ = |E₂Λ x| := mul_one _
  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)) := by
    have hrpow_int : IntegrableOn (fun x : ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X, x ^ (-s) = X ^ (1 - s) / (s - 1) := by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith : (0:ℝ) < X),
        show -s + 1 = 1 - s by ring, show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg, neg_div, neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos : (0:ℝ) < x := by simp only [Set.mem_Ioi] at hx; linarith
    have hnn : 0 ≤ x ^ (-s) := Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2 := hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow : X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hbound : (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2 := by
    rw [hsplit, mul_add]
    have ht2 : (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2 := by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s) := by
              have hne : s - 1 ≠ 0 := by linarith
              field_simp
        _ ≤ (ε / 2) * 1 := by gcongr
        _ = ε / 2 := mul_one _
    have ht1 : (s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := by
    rw [abs_mul, abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq, sub_zero]
  have hfin : (s - 1) * B + ε / 2 < ε := by
    have hlt : s - 1 < ε / 2 / (B + 1) := lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp : 0 < B + 1 := by linarith
    have h1 : (s - 1) * B ≤ (s - 1) * (B + 1) := by nlinarith
    have h2 : (s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1) := mul_lt_mul_of_pos_right hlt hBp
    have h3 : (ε / 2 / (B + 1)) * (B + 1) = ε / 2 := by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) := habs_le
    _ ≤ (s - 1) * B + ε / 2 := hbound
    _ < ε := hfin
end
theorem deriv_gamma_add_γ_eq_zero : deriv Gamma 1 + γ = 0 := by
  have key : ∀ s : ℝ, 1 < s →
      (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ := by
    intro s hs
    have h := log_zeta_eq s hs
    linarith
  have hconst : Filter.Tendsto
      (fun s : ℝ => (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1, E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)) := by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  have hlim := log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim
theorem γ.eq_eulerMascheroni : γ = eulerMascheroniConstant := by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv, deriv_gamma_add_γ_eq_zero]
theorem sum_mangoldt_div_log_eq (x : ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) = log (log x) + eulerMascheroniConstant + E₂Λ x := by
    grind [γ.eq_eulerMascheroni]
theorem sum_mangoldt_div_log_eq_log_log : ∃ C, ∀ x, 2 ≤ x →
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x)| ≤ C := by
    use (log 4 + 6)/log 2 + |eulerMascheroniConstant|
    intro x hx
    rw [sum_mangoldt_div_log_eq]
    calc
      _ = |E₂Λ x + eulerMascheroniConstant| := by ring_nf
      _ ≤ (log 4 + 6)/log x + |eulerMascheroniConstant| := by grw [abs_add_le, E₂Λ.abs_le hx]
      _ ≤ _ := by gcongr
theorem sum_mangoldt_div_log_eq_log_log' : (fun x ↦ ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x)) =O[atTop] (fun _ ↦ (1:ℝ)) := by
    simp only [isBigO_iff, norm_eq_abs, one_mem, CStarRing.norm_of_mem_unitary, mul_one,
      eventually_atTop]
    obtain ⟨ C, _ ⟩ := sum_mangoldt_div_log_eq_log_log
    use C, 2
theorem sum_mangoldt_div_log_eq_log_log'' : (fun x ↦ ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d)) ~[atTop] (fun x ↦ log (log x)) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log_log)
    convert! sum_mangoldt_div_log_eq_log_log' using 1
noncomputable def M : ℝ := (∫ t in Set.Ioi 2, E₁p t / (t * log t^2)) + 1 - log (log 2)
theorem M.le : M ≤ (log 4 + 4) / log 2 + 1 - log (log 2) := calc
    _ ≤ (∫ t in Set.Ioi 2, (log 4 + 4) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]
theorem M.ge : M ≥ (-2 - E₁) / log 2 + 1 - log (log 2) := calc
    _ ≥ (∫ t in Set.Ioi 2, (-2 - E₁) / (t * log t^2)) + 1 - log (log 2) := by
      unfold M; gcongr with x hx
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]
noncomputable abbrev E₂p (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p - log (log x) - M
theorem sum_prime_div_eq (x : ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, (1:ℝ) / p = log (log x) + M + E₂p x := by
    ring
theorem E₂p.eq {x : ℝ} (hx : 2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x, E₁p t / (t * log t^2) := by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n : ℕ) : (if Nat.Prime n then (1 : ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n := by
    split_ifs with h
    · have : log n ≠ 0 := by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx, sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x, (∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x, (1 / (t * log t) + E₁p t / (t * log t ^2)) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx, Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter, sum_log_prime_div_eq]
    field
  rw [this, intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx, add_div, div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x : ℝ) in 2..x, E₁p x / (x * log x ^ 2)) -
      ((∫ (t : ℝ) in Set.Ioi 2, E₁p t / (t * log t ^ 2))) := by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff, Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x := 2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x : ℝ} (hx : 2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x := by
    have : 0 < log x := by apply log_pos; linarith
    rw [E₂p.eq hx, abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x := calc
        _ ≥ ∫ t in Set.Ioi x, (-2 - E₁) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x, E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x := calc
        _ ≤ ∫ t in Set.Ioi x, (log 4 + 4) / (t * log t^2) := by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have : 1 < y := by linarith
          have : 0 < log y := log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
theorem E₂p.bound : E₂p =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [one_div, isBigO_iff, norm_eq_abs, norm_inv, eventually_atTop]
    use log 4 + 6 + E₁, 2
    intro x hx
    convert E₂p.abs_le hx using 1
    have : 0 < log x := by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂p.bound' : E₂p =o[atTop] (fun _ ↦ (1:ℝ)) := E₂p.bound.trans_isLittleO inv_log_eq_o_one
theorem sum_prime_div_eq_log_log : ∃ C, ∀ x, 2 ≤ x →
    |∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)| ≤ C := by
    use |M| + (log 4 + 6 + E₁) / log 2
    intro x hx
    rw [sum_prime_div_eq]
    calc
      _ = |M + E₂p x| := by ring_nf
      _ ≤ |M| + (log 4 + 6 + E₁) / log x := by grw [abs_add_le, E₂p.abs_le hx]
      _ ≤ _ := by
        gcongr
        have : 0 < log 4 := by apply log_pos; norm_num
        linarith [E₁.nonneg]
theorem sum_prime_div_eq_log_log' : (fun x ↦ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p - log (log x)) =O[atTop] (fun _ ↦ (1:ℝ)) := by
    simp only [isBigO_iff, norm_eq_abs, one_mem, CStarRing.norm_of_mem_unitary, mul_one,
      eventually_atTop]
    obtain ⟨ C, hC ⟩ := sum_prime_div_eq_log_log
    use C, 2
theorem sum_prime_div_eq_log_log'' : (fun x ↦ ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1:ℝ) / p) ~[atTop] (fun x ↦ log (log x)) := by
    apply IsLittleO.isEquivalent (IsBigO.trans_isLittleO _ one_eq_o_log_log)
    convert! sum_prime_div_eq_log_log' using 1
lemma HasSum_log_one_sub_one_div_prime {p : ℕ} (hp : p.Prime) :
    HasSum (fun n : ℕ ↦ (-1 : ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)) := by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x := 1 / p) _|>.neg using 1
  · ext
    rw [div_pow, one_pow, div_div]
    ring
  · ring
  · simp only [one_div, abs_inv, Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)
lemma E₂Λ_sub_E₂p_tendsto :
    Tendsto (E₂Λ - E₂p) atTop (nhds 0) := by
  exact isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub E₂p.bound'
noncomputable abbrev M_eq_f (n : ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0
lemma E₂Λ_sub_E₂p_eq (x : ℝ) :
    E₂Λ x - E₂p x = ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n - (γ - M) := by
  calc
  _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n * log n) - ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 : ℝ) / p - (γ - M) := by ring
  _ = _ := by
    rw [sum_filter, ← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · ring
lemma M_eq_f.sum_tendsto :
    Tendsto (fun (x : ℝ) ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n) atTop (nhds (γ - M)) := by
  apply tendsto_sub_nhds_zero_iff.mp
  convert E₂Λ_sub_E₂p_tendsto using 1
  ext
  rw [← E₂Λ_sub_E₂p_eq]
  simp
lemma M_eq_f.sum_tendsto' :
    Tendsto (fun (N : ℕ) ↦ ∑ n ∈ range N, M_eq_f n) atTop (nhds (γ - M)) := by
  have : Tendsto (fun (N : ℕ) ↦ (∑ n ∈ Ioc 0 ⌊(N : ℝ)⌋₊, M_eq_f n)) atTop (nhds (γ - M)) := M_eq_f.sum_tendsto.comp tendsto_natCast_atTop_atTop
  simp_rw [Nat.floor_natCast] at this
  apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [Nat.range_eq_Icc_zero_sub_one, ← add_sum_Ioc_eq_sum_Icc] <;> grind
lemma M_eq_f.HasSum :
    HasSum M_eq_f (γ - M) := by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _|>.mpr M_eq_f.sum_tendsto'
  unfold M_eq_f
  split_ifs with hn
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)
lemma M_eq_f.sum_primes :
    ∑' (p : Nat.Primes), M_eq_f p = 0 := by
  convert! tsum_zero with p
  grind
lemma tsum_primes_eq_tsum_ite (f : ℕ → ℝ) :
    ∑' (n : Nat.Primes), f n = ∑' (n : ℕ), if n.Prime then f n else 0 := by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr
lemma tsum_M_eq_f_eq_tsum :
    -∑' (n : ℕ), M_eq_f n = ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])), M_eq_f.sum_primes, zero_add,
    tsum_primes_eq_tsum_ite (fun p ↦ ∑' (k : ℕ), M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq, HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not, Nat.cast_pow, log_pow, Nat.cast_add, Nat.cast_ofNat, CharP.cast_eq_zero,
      zero_add, pow_one, one_mul, Nat.cast_one, one_div]
    trans -∑' (k : ℕ), (1 : ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬(Nat.Prime (n ^ (k + 2))) := by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this, ↓reduceIte, one_div, mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind), vonMangoldt_apply_prime hn]
      have : log n ≠ 0 := by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring
theorem M.eq : M = γ + ∑' p : ℕ, if p.Prime then log (1 - 1 / p) + 1 / p else 0 := by
  rw [← tsum_M_eq_f_eq_tsum, M_eq_f.HasSum.tsum_eq]
  ring
noncomputable def E₃ (x : ℝ) : ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime, log (1 - (1:ℝ) / p) + log (log x) + eulerMascheroniConstant
theorem prod_one_minus_div_prime_eq {x : ℝ} (hx : 1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime, (1 - (1 : ℝ) / p) =
      exp (-eulerMascheroniConstant) * exp (E₃ x) / log x := by
  have hlog : 0 < log x := log_pos hx
  have hpos : ∀ {p : ℕ}, p.Prime → (0 : ℝ) < 1 - 1 / p := fun {p} hp ↦ by
    have : (2 : ℝ) ≤ p := mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃, exp_add, exp_add, exp_sum, exp_log hlog, exp_neg,
    prod_congr rfl fun p hp ↦ exp_log (hpos (mem_filter.mp hp).2)]
  field_simp
noncomputable abbrev M_eq_summand (p : ℕ) := if p.Prime then log (1 - 1 / p) + 1 / p else 0
lemma M_eq_summand_bound (n : ℕ) :
    |M_eq_summand n| ≤ 2 / n ^ 2 := by
  unfold M_eq_summand
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x := 1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring : (2 : ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1 : ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity
lemma M_eq_summable : Summable M_eq_summand := by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)
lemma tsum_M_eq_summand_eq :
    ∑' (n : ℕ), M_eq_summand n = M - γ := by
  rw [M.eq]
  grind
lemma sum_one_div_sq_le {N : ℝ} (hN : 1 ≤ N) :
    ∑' (n : ℕ), (1 : ℝ) / (n + N) ^ 2 ≤ 2 / N := by
  grw [AntitoneOn.tsum_le_integral (f := (fun t ↦ 1 / (t + N) ^ 2))]
  · have hd : ∀ x ∈ Set.Ici 0, HasDerivAt (fun t ↦ -1 / (t + N)) (1 / (x + N) ^ 2) x := by
      intro t ht
      convert! HasDerivAt.fun_div (d' := (1 : ℝ)) (hasDerivAt_const ..) _ _ using 1
      · ring
      · simpa using hasDerivAt_id' t
      · simp at ht
        linarith
    have lim : Tendsto (fun t ↦ -1 / (t + N)) atTop (nhds 0) := by
      exact (tendsto_atTop_add_const_right atTop N tendsto_id).const_div_atTop _
    rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun _ _ ↦ (by positivity)) lim]
    ring_nf
    rw [mul_two]
    gcongr
    field_simp
    exact hN
  · unfold AntitoneOn
    intro a ha b hb h
    beta_reduce
    simp at ha hb
    gcongr
  · convert! integrableOn_add_rpow_Ioi_of_lt (by norm_num : (-2 : ℝ) < -1) (by linarith : -N < 0) using 2
    simp
  · exact fun _ _ ↦ (by positivity)
lemma sum_M_eq_summand_le {N : ℕ} (hN : 0 < N) :
    |∑ n ∈ range N, M_eq_summand n - (M - γ)| ≤ 4 / N := by
  rw [← tsum_M_eq_summand_eq, ← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left, abs_neg]
  rw [← norm_eq_abs]
  have summable := summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ M_eq_summand_bound _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [sum_one_div_sq_le (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _
lemma sum_M_eq_summand_le' {x : ℝ} (hx : 2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)| ≤ 4 / x := by
  have := sum_M_eq_summand_le (by grind : 0 < ⌊x⌋₊ + 1)
  rw [Nat.range_eq_Icc_zero_sub_one _ (by grind), ← add_sum_Ioc_eq_sum_Icc (by grind),
    (by simp : M_eq_summand 0 = 0), zero_add] at this
  simp only [add_tsub_cancel_right, Nat.cast_add, Nat.cast_one] at this
  grw [this]
  gcongr
  exact Nat.lt_floor_add_one _|>.le
theorem E₃.abs_le : ∃ C, ∀ x, 2 ≤ x → |E₃ x| ≤ C / log x := by
  unfold E₃
  refine ⟨4 + (log 4 + 6 + E₁), fun x hx ↦ ?_⟩
  calc
  _ = |(∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)) - E₂p x| := by
    unfold E₂p
    have (n : ℕ) : M_eq_summand n = (if n.Prime then log (1 - 1 / n) else 0) + (if n.Prime then (1 : ℝ) / n else 0) := by
      unfold M_eq_summand
      split_ifs
      · rfl
      · ring
    simp_rw [this]
    rw [sum_filter, sum_filter, sum_add_distrib, γ.eq_eulerMascheroni]
    ring_nf
  _ ≤ _ := by
    grw [abs_sub, E₂p.abs_le hx, sum_M_eq_summand_le' hx]
    have : 4 / x ≤ 4 / log x := by
      gcongr
      · exact log_pos (by linarith)
      · exact log_le_self (by linarith)
    grw [this]
    rw [← add_div]
theorem E₃.bound : E₃ =O[atTop] (fun x ↦ 1 / log x) := by
    simp only [isBigO_iff, norm_eq_abs, eventually_atTop]
    obtain ⟨ C, hC ⟩ := E₃.abs_le
    use C, 2
    convert hC using 3 with x hx
    have : 0 < log x := by apply log_pos; linarith
    have : 0 < 1 / log x := by positivity
    grind [abs_of_pos this]
theorem E₃.bound' : E₃ =o[atTop] (fun _ ↦ (1:ℝ)) := E₃.bound.trans_isLittleO inv_log_eq_o_one
end Mertens
end H2RotatedEuler
section
open Filter Finset Real
open scoped Classical Topology Interval BigOperators

namespace RoughInput
def ProductData : Prop :=
  ∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n
private theorem same_primes (n : ℕ) :
    (Ioc 0 n).filter Nat.Prime = (range (n+1)).filter Nat.Prime := by
  ext p
  simp only [mem_filter,mem_Ioc,mem_range]
  constructor
  · rintro ⟨⟨_,hp⟩,hprime⟩
    exact ⟨Nat.lt_succ_of_le hp,hprime⟩
  · rintro ⟨hp,hprime⟩
    exact ⟨⟨hprime.pos,Nat.le_of_lt_succ hp⟩,hprime⟩

theorem second (h : ProductData) :
    ∃ B C : ℝ, ∀ n : ℕ, 2 ≤ n →
      |(∑ p ∈ (range (n+1)).filter Nat.Prime, (1:ℝ)/p) - (log (log n)+B)| ≤ C / log n := by
  obtain ⟨B,C,_,hb⟩ := h
  refine ⟨B,C,fun n hn => ?_⟩
  rw [← same_primes n]
  exact (hb n hn).1

theorem product_limit (h : ProductData) :
    Tendsto (fun n : ℕ => (∏ p ∈ (range (n+1)).filter Nat.Prime, (1-(1:ℝ)/p))*log n)
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
  obtain ⟨_,C,_,hb⟩ := h
  have hex (n : ℕ) : ∃ v : ℝ, 2 ≤ n → |v| ≤ C/log n ∧
      (∏ p ∈ (range (n+1)).filter Nat.Prime, (1-(1:ℝ)/p)) =
        exp (-eulerMascheroniConstant)*exp v/log n := by
    by_cases hn : 2 ≤ n
    · obtain ⟨v,hv,he⟩ := (hb n hn).2
      rw [same_primes n] at he
      exact ⟨v,fun _ => ⟨hv,he⟩⟩
    · exact ⟨0,fun h' => (hn h').elim⟩
  choose v hv using hex
  have hl : Tendsto (fun n : ℕ => log (n : ℝ)) atTop atTop :=
    Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
  have hzero : Tendsto v atTop (𝓝 0) := by
    apply squeeze_zero_norm' ?_ (tendsto_const_nhds.div_atTop hl :
      Tendsto (fun n : ℕ => C/log (n:ℝ)) atTop (𝓝 0))
    filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
    rw [Real.norm_eq_abs]
    exact (hv n hn).1
  have hlim : Tendsto (fun n : ℕ => exp (-eulerMascheroniConstant)*exp (v n))
      atTop (𝓝 (exp (-eulerMascheroniConstant))) := by
    simpa only [Function.comp_apply, Real.exp_zero, mul_one] using
      (((Real.continuous_exp.tendsto 0).comp hzero).const_mul (exp (-eulerMascheroniConstant)))
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop (2:ℕ)] with n hn
  have hm : 0 < log (n:ℝ) := log_pos (by exact_mod_cast (show 1 < n by omega))
  rw [(hv n hn).2,div_mul_cancel₀ _ hm.ne']

end RoughInput

set_option maxHeartbeats 1800000 in
private theorem tail_product : RoughInput.ProductData := by
  obtain ⟨C,hC⟩ := Mertens.E₃.abs_le
  let K := max 1 (max (log 4 + 6 + Mertens.E₁) C)
  have hK : 1 ≤ K := le_max_left _ _
  refine ⟨Mertens.M,K,zero_lt_one.trans_le hK,?_⟩
  intro n hn
  have hn' : 2 ≤ (n:ℝ) := by exact_mod_cast hn
  have hl : 0 < log (n:ℝ) := log_pos (by linarith)
  constructor
  · have h := (Mertens.E₂p.abs_le hn').trans
      (div_le_div_of_nonneg_right ((le_max_left _ C).trans (le_max_right 1 _)) hl.le)
    simpa only [Mertens.E₂p,Nat.floor_natCast,sub_add_eq_sub_sub] using h
  · refine ⟨Mertens.E₃ n,(hC _ hn').trans
      (div_le_div_of_nonneg_right ((le_max_right _ C).trans (le_max_right 1 _)) hl.le),?_⟩
    simpa only [Nat.floor_natCast] using Mertens.prod_one_minus_div_prime_eq (x := (n:ℝ)) (by linarith)

end
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace BombieriVinogradov.PrimeCountingConversion
end BombieriVinogradov.PrimeCountingConversion
namespace BombieriVinogradov.VaughanIdentity
end BombieriVinogradov.VaughanIdentity
namespace BombieriVinogradov.WeightedBombieriVinogradov
end BombieriVinogradov.WeightedBombieriVinogradov
namespace H1AWu
end H1AWu
namespace H1Head.Pascadi
end H1Head.Pascadi
namespace H1ShellCounts
end H1ShellCounts
namespace H1Tail.TypeIII
end H1Tail.TypeIII
namespace H1Tail.WuGrid.Fixed
end H1Tail.WuGrid.Fixed
namespace H1Transfer
end H1Transfer
namespace H1Transfer.TwoDivisor
end H1Transfer.TwoDivisor
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
end MathlibNt.SieveTheory.LiLiuPrereqWF
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
namespace MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
end MathlibNt.SieveTheory.LiLiuPrereqWFAdmissibility
namespace MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
end MathlibNt.SieveTheory.LiLiuPrereqWFBoxAllocation
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryDivisorMean -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
def fouvryTau (k : ℕ) : ArithmeticFunction ℕ := ArithmeticFunction.zeta ^ k
theorem fouvryTau_multiplicative (k : ℕ) : (fouvryTau k).IsMultiplicative :=
  ArithmeticFunction.isMultiplicative_zeta.pow
@[simp]
theorem fouvryTau_one (k : ℕ) : fouvryTau k 1 = 1 :=
  (fouvryTau_multiplicative k).map_one
theorem fouvryTau_order_one {n : ℕ} (hn : n ≠ 0) : fouvryTau 1 n = 1 := by
  simp [fouvryTau, ArithmeticFunction.zeta_apply, hn]
theorem fouvryTau_succ (k n : ℕ) :
    fouvryTau (k + 1) n = ∑ d ∈ n.divisors, fouvryTau k d := by
  exact ArithmeticFunction.coe_mul_zeta_apply (f := fouvryTau k)
theorem fouvryTau_two (n : ℕ) : fouvryTau 2 n = n.divisors.card := by
  rw [show 2 = 1 + 1 from rfl, fouvryTau_succ]
  trans ∑ _d ∈ n.divisors, 1
  · exact sum_congr rfl (fun d hd => fouvryTau_order_one (Nat.pos_of_mem_divisors hd).ne')
  · simp
theorem fouvryTau_prime_pow {p : ℕ} (hp : p.Prime) (k a : ℕ) :
    fouvryTau k (p ^ a) = k.multichoose a := by
  induction k generalizing a with
  | zero =>
    cases a with
    | zero => simp
    | succ a =>
      simp [fouvryTau, hp.ne_one]
  | succ k ih =>
    rw [fouvryTau_succ, Nat.sum_divisors_prime_pow hp]
    simp_rw [ih]
    rw [Nat.sum_range_multichoose, Nat.multichoose_eq]
    rw [show k + 1 + a - 1 = a + k by omega]
    exact Nat.choose_symm_of_eq_add (by omega)
private theorem multichoose_step (k a : ℕ) :
    k.multichoose (a + 1) * (a + 1) = k.multichoose a * (k + a) := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    simp only [Nat.multichoose_eq]
    rw [show k + 1 + (a + 1) - 1 = k + a + 1 by omega,
      show k + 1 + a - 1 = k + a by omega,
      show k + 1 + a = k + a + 1 by omega]
    exact (Nat.add_one_mul_choose_eq (k + a) a).symm.trans (Nat.mul_comm _ _)
private theorem multichoose_mul_le (k l a : ℕ) :
    k.multichoose a * l.multichoose a ≤ (k * l).multichoose a := by
  cases k with
  | zero => cases a <;> simp
  | succ k =>
    cases l with
    | zero => cases a <;> simp
    | succ l =>
    induction a with
    | zero => simp
    | succ a ih =>
      have hstep := multichoose_step (k + 1) a
      have hstep' := multichoose_step (l + 1) a
      have hstep'' := multichoose_step ((k + 1) * (l + 1)) a
      have hratio : (k + 1 + a) * (l + 1 + a) ≤
          ((k + 1) * (l + 1) + a) * (a + 1) := by
        nlinarith [Nat.zero_le (a * k * l)]
      apply le_of_mul_le_mul_right (a := (a + 1) ^ 2) _ (by positivity)
      calc
        (k + 1).multichoose (a + 1) * (l + 1).multichoose (a + 1) * (a + 1) ^ 2 =
            ((k + 1).multichoose a * (l + 1).multichoose a) *
              ((k + 1 + a) * (l + 1 + a)) := by
              calc
                _ = ((k + 1).multichoose (a + 1) * (a + 1)) *
                    ((l + 1).multichoose (a + 1) * (a + 1)) := by ring
                _ = _ := by rw [hstep, hstep']; ring
        _ ≤ ((k + 1) * (l + 1)).multichoose a *
            (((k + 1) * (l + 1) + a) * (a + 1)) := Nat.mul_le_mul ih hratio
        _ = ((k + 1) * (l + 1)).multichoose (a + 1) * (a + 1) ^ 2 := by
              rw [← mul_assoc, ← hstep'']
              ring
        _ ≤ _ := le_rfl
theorem fouvryTau_mul_le (k l n : ℕ) :
    fouvryTau k n * fouvryTau l n ≤ fouvryTau (k * l) n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  rw [(fouvryTau_multiplicative k).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative l).multiplicative_factorization _ hn,
    (fouvryTau_multiplicative (k * l)).multiplicative_factorization _ hn]
  simp only [Finsupp.prod, Nat.support_factorization]
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_le_prod'
  intro p hp
  simp only [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp)]
  exact multichoose_mul_le _ _ _
theorem fouvryTau_pow_le (k r : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau k n ^ r ≤ fouvryTau (k ^ r) n := by
  induction r with
  | zero => simp [fouvryTau_order_one hn]
  | succ r ih =>
    calc
      _ = fouvryTau k n ^ r * fouvryTau k n := pow_succ _ _
      _ ≤ fouvryTau (k ^ r) n * fouvryTau k n := Nat.mul_le_mul_right _ ih
      _ ≤ fouvryTau (k ^ r * k) n := fouvryTau_mul_le _ _ _
      _ = _ := by rw [pow_succ]
theorem le_totient_mul_fouvryTau_two (n : ℕ) :
    n ≤ n.totient * fouvryTau 2 n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  calc
    n = ∑ d ∈ n.divisors, d.totient := (Nat.sum_totient n).symm
    _ ≤ ∑ _d ∈ n.divisors, n.totient := by
      apply sum_le_sum
      intro d hd
      exact Nat.le_of_dvd (Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn))
        (Nat.totient_dvd_of_dvd (Nat.dvd_of_mem_divisors hd))
    _ = n.totient * fouvryTau 2 n := by simp [fouvryTau_two, Nat.mul_comm]
theorem fouvryTau_div_totient_le (k n : ℕ) :
    (fouvryTau k n : ℝ) / n.totient ≤ (fouvryTau (2 * k) n : ℝ) / n := by
  obtain rfl | hn := eq_or_ne n 0
  · simp
  have hnpos : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero hn
  have hφpos : (0 : ℝ) < n.totient := by
    exact_mod_cast Nat.totient_pos.mpr (Nat.pos_of_ne_zero hn)
  have hbound : (n : ℝ) ≤ (n.totient : ℝ) * fouvryTau 2 n := by
    exact_mod_cast le_totient_mul_fouvryTau_two n
  have hprod : (fouvryTau 2 n : ℝ) * fouvryTau k n ≤ fouvryTau (2 * k) n := by
    exact_mod_cast fouvryTau_mul_le 2 k n
  apply (div_le_div_iff₀ hφpos hnpos).mpr
  calc
    (fouvryTau k n : ℝ) * n ≤
        (fouvryTau k n : ℝ) * (n.totient * (fouvryTau 2 n : ℝ)) :=
      mul_le_mul_of_nonneg_left hbound (by positivity)
    _ = ((fouvryTau 2 n : ℝ) * fouvryTau k n) * n.totient := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right hprod hφpos.le
private noncomputable def reciprocalSum (N : ℕ) : ℝ :=
  ∑ d ∈ Ioc 0 N, (d : ℝ)⁻¹
private theorem reciprocalSum_nonneg (N : ℕ) : 0 ≤ reciprocalSum N :=
  Finset.sum_nonneg (fun _ _ => by positivity)
private theorem reciprocalSum_mono {M N : ℕ} (h : M ≤ N) :
    reciprocalSum M ≤ reciprocalSum N :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.Ioc_subset_Ioc_right h)
    (fun _ _ _ => by positivity)
private theorem reciprocalSum_le_log (N : ℕ) :
    reciprocalSum N ≤ 1 + Real.log N := by
  convert harmonic_le_one_add_log N using 1
  have heq : Ioc 0 N = Icc 1 N := by ext; simp only [mem_Ioc, mem_Icc]; omega
  simp [reciprocalSum, harmonic_eq_sum_Icc, heq]
private noncomputable def reciprocalTau (k : ℕ) : ArithmeticFunction ℝ where
  toFun n := (fouvryTau k n : ℝ) / n
  map_zero' := by simp
private theorem reciprocalTau_succ (k : ℕ) :
    reciprocalTau (k + 1) = reciprocalTau k * reciprocalTau 1 := by
  ext n
  change (fouvryTau (k + 1) n : ℝ) / n = _
  rw [show fouvryTau (k + 1) = fouvryTau k * fouvryTau 1 by
    change ArithmeticFunction.zeta ^ (k + 1) =
      ArithmeticFunction.zeta ^ k * ArithmeticFunction.zeta ^ 1
    rw [pow_one, pow_succ]]
  rw [ArithmeticFunction.mul_apply, Nat.cast_sum, sum_div, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro d hd
  have heq : (n : ℝ) = (d.1 : ℝ) * d.2 := by
    exact_mod_cast (Nat.mem_divisorsAntidiagonal.mp hd).1.symm
  change ((fouvryTau k d.1 * fouvryTau 1 d.2 : ℕ) : ℝ) / n =
    ((fouvryTau k d.1 : ℝ) / d.1) * ((fouvryTau 1 d.2 : ℝ) / d.2)
  rw [heq, Nat.cast_mul, div_mul_div_comm]
private theorem sum_reciprocalTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, reciprocalTau k n) ≤ reciprocalSum N ^ k := by
  induction k with
  | zero =>
    simp only [reciprocalTau, fouvryTau, pow_zero, ArithmeticFunction.one_apply]
    simp [ite_div]
    split_ifs <;> norm_num
  | succ k ih =>
    rw [reciprocalTau_succ, ArithmeticFunction.sum_Ioc_mul_eq_sum_prod_filter]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N ×ˢ Ioc 0 N, reciprocalTau k d.1 * reciprocalTau 1 d.2 :=
        sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          (fun d _ _ => by
            change 0 ≤ ((fouvryTau k d.1 : ℝ) / d.1) *
              ((fouvryTau 1 d.2 : ℝ) / d.2)
            positivity)
      _ = (∑ d ∈ Ioc 0 N, reciprocalTau k d) * reciprocalSum N := by
        rw [sum_product, reciprocalSum, sum_mul_sum]
        apply sum_congr rfl
        intro d _
        apply sum_congr rfl
        intro e he
        change _ * ((fouvryTau 1 e : ℝ) / e) = _ * (e : ℝ)⁻¹
        rw [fouvryTau_order_one (mem_Ioc.mp he).1.ne', Nat.cast_one, one_div]
      _ ≤ reciprocalSum N ^ (k + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_right ih (reciprocalSum_nonneg _)
theorem sum_fouvryTau_div_le_real (k : ℕ) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) / n) ≤ (1 + Real.log x) ^ k := by
  have heq : reciprocalSum ⌊x⌋₊ = (harmonic ⌊x⌋₊ : ℝ) := by
    have hI : Ioc 0 ⌊x⌋₊ = Icc 1 ⌊x⌋₊ := by
      ext; simp only [mem_Ioc, mem_Icc]; omega
    simp [reciprocalSum, harmonic_eq_sum_Icc, hI]
  exact (sum_reciprocalTau_le k ⌊x⌋₊).trans
    (pow_le_pow_left₀ (reciprocalSum_nonneg _)
      (heq ▸ harmonic_floor_le_one_add_log x hx) _)
private theorem sum_fouvryTau_le_harmonic (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * reciprocalSum N ^ k := by
  induction k generalizing N with
  | zero =>
    simp only [zero_add, pow_zero, mul_one]
    have : ∑ n ∈ Ioc 0 N, fouvryTau 1 n = N := by
      simpa [fouvryTau] using ArithmeticFunction.sum_Ioc_zeta N
    exact_mod_cast this.le
  | succ k ih =>
    have hrec : ∑ n ∈ Ioc 0 N, fouvryTau (k + 1 + 1) n =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), fouvryTau (k + 1) n := by
      change (∑ n ∈ Ioc 0 N,
        (ArithmeticFunction.zeta ^ (k + 1 + 1)) n) = _
      rw [pow_succ', ArithmeticFunction.sum_Ioc_mul_eq_sum_sum]
      apply sum_congr rfl
      intro d hd
      rw [ArithmeticFunction.zeta_apply_ne (mem_Ioc.mp hd).1.ne', one_mul]
      rfl
    rw [show (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1 + 1) n : ℝ)) =
        ∑ d ∈ Ioc 0 N, ∑ n ∈ Ioc 0 (N / d), (fouvryTau (k + 1) n : ℝ) by
          exact_mod_cast hrec]
    calc
      _ ≤ ∑ d ∈ Ioc 0 N, (N / d : ℕ) * reciprocalSum (N / d) ^ k :=
        sum_le_sum (fun d _ => ih (N / d))
      _ ≤ ∑ d ∈ Ioc 0 N, ((N : ℝ) / d) * reciprocalSum N ^ k := by
        apply sum_le_sum
        intro d hd
        apply mul_le_mul
        · exact Nat.cast_div_le
        · exact pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_mono (Nat.div_le_self _ _)) _
        · exact pow_nonneg (reciprocalSum_nonneg _) _
        · positivity
      _ = N * reciprocalSum N ^ (k + 1) := by
        simp only [div_eq_mul_inv, ← sum_mul, ← mul_sum, reciprocalSum, pow_succ]
        ring
theorem sum_fouvryTau_le (k N : ℕ) :
    (∑ n ∈ Ioc 0 N, (fouvryTau (k + 1) n : ℝ)) ≤
      N * (1 + Real.log N) ^ k := by
  refine (sum_fouvryTau_le_harmonic k N).trans ?_
  exact mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (reciprocalSum_nonneg _) (reciprocalSum_le_log _) _) (by positivity)
theorem sum_fouvryTau_le_real {k : ℕ} (hk : 1 ≤ k) {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ)) ≤
      x * (1 + Real.log x) ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : k ≠ 0)
  have hfloor : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by simpa using hx)
  have hlog : 1 + Real.log (⌊x⌋₊ : ℝ) ≤ 1 + Real.log x := by
    have := Real.log_le_log (by exact_mod_cast (show 0 < ⌊x⌋₊ by omega))
      (Nat.floor_le (by linarith : 0 ≤ x))
    linarith
  have hnonneg : 0 ≤ 1 + Real.log (⌊x⌋₊ : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ ⌊x⌋₊ by exact_mod_cast hfloor)
    linarith
  simpa only [Nat.succ_sub_one] using
    (sum_fouvryTau_le j ⌊x⌋₊).trans
      (mul_le_mul (Nat.floor_le (by linarith)) (pow_le_pow_left₀ hnonneg hlog j)
        (pow_nonneg hnonneg j) (by linarith : 0 ≤ x))
theorem sum_fouvryTau_pow_le_real {k : ℕ} (hk : 1 ≤ k) (r : ℕ)
    {x : ℝ} (hx : 1 ≤ x) :
    (∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau k n : ℝ) ^ r) ≤
      x * (1 + Real.log x) ^ (k ^ r - 1) := by
  calc
    _ ≤ ∑ n ∈ Ioc 0 ⌊x⌋₊, (fouvryTau (k ^ r) n : ℝ) := by
      apply sum_le_sum
      intro n hn
      exact_mod_cast fouvryTau_pow_le k r (mem_Ioc.mp hn).1.ne'
    _ ≤ _ := sum_fouvryTau_le_real (Nat.one_le_pow r k hk) hx
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- H1BTypeIIIAbelBoxes -/
section
noncomputable section
open Finset
namespace H1Tail.TypeIII
theorem complex_box_abel {R Q : ℕ} (hRQ : R ≤ Q) (F W : ℕ → ℂ) :
    (∑ n ∈ Ioc R Q, F n*W n) =
      (∑ n ∈ Ioc R Q, F n)*W Q +
        ∑ k ∈ Ico R Q, (∑ n ∈ Ioc R k, F n)*(W k-W (k+1)) := by
  induction Q, hRQ using Nat.le_induction with
  | base => simp
  | succ Q hRQ ih =>
    rw [sum_Ioc_succ_top hRQ, sum_Ico_succ_top hRQ, sum_Ioc_succ_top hRQ, ih]
    ring
theorem complex_box_abel_norm_le {R Q : ℕ} (hRQ : R ≤ Q) (F W : ℕ → ℂ)
    (B : ℝ) (hB : 0 ≤ B)
    (h : ∀ k ∈ Icc R Q, ‖∑ n ∈ Ioc R k, F n‖ ≤ B) :
    ‖∑ n ∈ Ioc R Q, F n*W n‖ ≤
      B*(‖W Q‖ + ∑ k ∈ Ico R Q, ‖W k-W (k+1)‖) := by
  rw [complex_box_abel hRQ]
  calc
    _ ≤ ‖(∑ n ∈ Ioc R Q, F n)*W Q‖ +
        ‖∑ k ∈ Ico R Q, (∑ n ∈ Ioc R k, F n)*(W k-W (k+1))‖ := norm_add_le _ _
    _ ≤ B*‖W Q‖ + ∑ k ∈ Ico R Q, B*‖W k-W (k+1)‖ := by
      simp only [norm_mul]
      apply add_le_add
      · exact mul_le_mul_of_nonneg_right (h Q (mem_Icc.mpr ⟨hRQ, le_rfl⟩)) (norm_nonneg _)
      · refine (norm_sum_le _ _).trans (sum_le_sum fun k hk => ?_)
        rw [norm_mul]
        obtain ⟨hkR,hkQ⟩ := mem_Ico.mp hk
        exact mul_le_mul_of_nonneg_right (h k (mem_Icc.mpr ⟨hkR,hkQ.le⟩)) (norm_nonneg _)
    _ = _ := by rw [mul_add, mul_sum]
end H1Tail.TypeIII
end
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryMainTerm -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
theorem sum_moebius_divisors (n : ℕ) :
    (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℝ)) =
      if n = 1 then 1 else 0 := by
  have h := congrArg (fun f : ArithmeticFunction ℝ => f n)
    (ArithmeticFunction.coe_zeta_mul_coe_moebius (R := ℝ))
  simpa only [ArithmeticFunction.coe_zeta_mul_apply,
    ArithmeticFunction.intCoe_apply, ArithmeticFunction.one_apply] using h
theorem coprime_indicator_eq_moebius {q : ℕ} (hq : q ≠ 0) (m : ℕ) :
    (if m.Coprime q then (1 : ℝ) else 0) =
      ∑ d ∈ q.divisors, if d ∣ m then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  have hg : m.gcd q ≠ 0 :=
    (Nat.gcd_pos_of_pos_right m (Nat.pos_of_ne_zero hq)).ne'
  have hd : q.divisors.filter (fun d => d ∣ m) = (m.gcd q).divisors := by
    ext d
    simp [Nat.mem_divisors, hq, hg, Nat.dvd_gcd_iff, and_comm]
  rw [← Finset.sum_filter, hd, sum_moebius_divisors]
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvryCoprimeCount -/
section
namespace MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open Finset
noncomputable section
def coprimePrefix (H q : ℕ) : ℝ :=
  ∑ m ∈ Ioc 0 H, if m.Coprime q then 1 else 0
theorem coprimePrefix_period (q : ℕ) :
    coprimePrefix q q = (q.totient : ℝ) := by
  have hI : Ioc 0 q = Ico 1 (1 + q) := by
    ext m
    simp only [Finset.mem_Ioc, Finset.mem_Ico]
    omega
  unfold coprimePrefix
  simp_rw [Nat.coprime_comm]
  rw [← Finset.sum_filter, hI]
  simp [Nat.filter_coprime_Ico_eq_totient]
end
end MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
def primesUpTo (x : ℕ) : Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x : ℕ} : p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x := by
  simp [primesUpTo, and_comm]
noncomputable def primeProduct (x : ℕ) : ℝ :=
  (primesUpTo x).prod fun p => 1 - 1 / (p : ℝ)
end AnalyticNumberTheory.Mertens
end
/- TwinH2IwaniecProduct -/
section
open Filter Finset Real
open scoped BigOperators Topology
namespace TwinH2.Iwaniec
open AnalyticNumberTheory.Mertens
section
theorem mertens_product_log_tendsto :
    Tendsto (fun n : ℕ => primeProduct n * log (n : ℝ)) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) :=
  RoughInput.product_limit tail_product
end
theorem tendsto_log_floor_half_div_log :
    Tendsto (fun z : ℝ => log (⌊z / 2⌋₊ : ℝ) / log z) atTop (𝓝 1) := by
  have hlower : Tendsto (fun z : ℝ => 1 - log 4 / log z) atTop (𝓝 1) := by
    simpa using (tendsto_const_nhds.sub
      (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop : Tendsto
        (fun z : ℝ => log 4 / log z) atTop (𝓝 0)))
  have hb : ∀ᶠ z : ℝ in atTop,
      1 - log 4 / log z ≤ log (⌊z / 2⌋₊ : ℝ) / log z ∧
        log (⌊z / 2⌋₊ : ℝ) / log z ≤ 1 := by
    filter_upwards [eventually_ge_atTop (8 : ℝ)] with z hz
    have hz0 : 0 < z := by linarith
    have hL : 0 < log z := Real.log_pos (by linarith)
    have hnlo : z / 4 ≤ (⌊z / 2⌋₊ : ℝ) := by
      have hh := Nat.sub_one_lt_floor (z / 2)
      linarith
    have hn0 : 0 < (⌊z / 2⌋₊ : ℝ) :=
      (by positivity : 0 < z / 4).trans_le hnlo
    have hnhi : (⌊z / 2⌋₊ : ℝ) ≤ z :=
      (Nat.floor_le (by positivity : 0 ≤ z / 2)).trans (by linarith)
    have hlo := Real.log_le_log (by positivity : 0 < z / 4) hnlo
    rw [Real.log_div hz0.ne' (by norm_num)] at hlo
    have hhi := Real.log_le_log hn0 hnhi
    constructor
    · apply (le_div_iff₀ hL).mpr
      calc
        _ = log z - log 4 := by field_simp
        _ ≤ _ := hlo
    · exact (div_le_one hL).mpr hhi
  exact hlower.squeeze' tendsto_const_nhds
    (hb.mono fun _ h => h.1) (hb.mono fun _ h => h.2)
section
theorem mertens_floor_half_log_tendsto :
    Tendsto (fun z : ℝ => primeProduct ⌊z / 2⌋₊ * log z) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) := by
  have hhalf : Tendsto (fun z : ℝ => z / 2) atTop atTop := by
    simpa [div_eq_mul_inv, mul_comm] using
      (tendsto_id : Tendsto (fun z : ℝ => z) atTop atTop).const_mul_atTop
        (by norm_num : (0 : ℝ) < (2 : ℝ)⁻¹)
  have hfloor : Tendsto (fun z : ℝ => ⌊z / 2⌋₊) atTop atTop :=
    tendsto_nat_floor_atTop.comp hhalf
  have hratio : Tendsto (fun z : ℝ => log z / log (⌊z / 2⌋₊ : ℝ))
      atTop (𝓝 1) := by
    simpa only [inv_div, inv_one] using
      tendsto_log_floor_half_div_log.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  have h := (mertens_product_log_tendsto.comp hfloor).mul hratio
  simp only [mul_one] at h
  apply h.congr'
  filter_upwards [hfloor.eventually_ge_atTop 2] with z hz
  have hlog : log (⌊z / 2⌋₊ : ℝ) ≠ 0 :=
    (Real.log_pos (by exact_mod_cast (show 1 < ⌊z / 2⌋₊ by omega))).ne'
  dsimp only [Function.comp_def]
  field_simp
end
end TwinH2.Iwaniec
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFCommon -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF
open ArithmeticFunction Finset
open LiLiuPrereqWFBoxAllocation
def BoundedOne (f : ArithmeticFunction ℝ) : Prop :=
  ∀ n : ℕ, |f n| ≤ 1
end MathlibNt.SieveTheory.LiLiuPrereqWF
end
/- MathlibNt.SieveTheory.LinearSieve.FiniteWeights -/
section
namespace MathlibNt.SieveTheory.LinearSieve
open Real BoundingSieve
open scoped Classical
theorem Internal.sum_divisors_eq_sum_primeFactors_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d =
      ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  simpa only [Nat.divisors_filter_squarefree_of_squarefree hn, Nat.factors_eq,
    List.toFinset_coe, Nat.toFinset_factors, Finset.prod_val] using
    (Nat.sum_divisors_filter_squarefree (f := f) hn.ne_zero)
end MathlibNt.SieveTheory.LinearSieve
end
/- MathlibNt.SieveTheory.LiLiuPrereqWFSmallRosser -/
section
namespace MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
open ArithmeticFunction Finset LiLiuPrereqWFAdmissibility
open scoped Classical
theorem sum_divisors_eq_sum_powerset {n : ℕ}
    (hn : Squarefree n) (f : ℕ → ℝ) :
    ∑ d ∈ n.divisors, f d = ∑ s ∈ n.primeFactors.powerset, f (s.prod id) := by
  exact LinearSieve.Internal.sum_divisors_eq_sum_primeFactors_powerset hn f
end MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
end
/- BombieriVinogradov.Definitions.VaughanIdentity -/
section
noncomputable section
open Finset
open scoped BigOperators
namespace BombieriVinogradov.VaughanIdentity
open ArithmeticFunction
def truncateLE {R : Type*} [Zero R] (a : ArithmeticFunction R)
    (cutoff : Nat) : ArithmeticFunction R :=
  ⟨fun n => if n <= cutoff then a n else 0, by simp⟩
@[simp]
theorem truncateLE_apply {R : Type*} [Zero R]
    (a : ArithmeticFunction R) (cutoff n : Nat) :
    truncateLE a cutoff n = if n <= cutoff then a n else 0 := rfl
def moebiusHead (v : Nat) : ArithmeticFunction Real :=
  truncateLE (ArithmeticFunction.moebius : ArithmeticFunction Real) v
end BombieriVinogradov.VaughanIdentity
end
end
/- H1AWuPrimeAngularMass -/
section
open Finset Filter Real Set H1Transfer
open scoped Interval Topology
namespace H1AWu
noncomputable section
def chenAngle (x u : ℝ) (p : ℕ) : ℝ := log (p : ℝ)/(u*log x)
end
end H1AWu
end
/- H1EulerDensity -/
section
open Filter Finset Real AnalyticNumberTheory.Mertens
open scoped BigOperators Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
theorem tendsto_log_div_log_double :
    Tendsto (fun z : ℝ => log z / log (2*z)) atTop (𝓝 1) := by
  have hzero : Tendsto (fun z : ℝ => log 2 / log z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_log_atTop
  have h := (tendsto_const_nhds (x := (1 : ℝ))).div
    ((tendsto_const_nhds (x := (1 : ℝ))).add hzero) (by norm_num)
  change Tendsto (fun z : ℝ => 1 / (1 + log 2 / log z)) atTop (𝓝 (1 / (1+0))) at h
  simp only [add_zero, div_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hlog := log_pos hz
  have hlogs : 0 < log 2 + log z := add_pos (log_pos (by norm_num)) hlog
  rw [log_mul (by norm_num) (by linarith : z ≠ 0)]
  field_simp
  ring
section
theorem mertens_floor_log_tendsto :
    Tendsto (fun z : ℝ => primeProduct ⌊z⌋₊ * log z) atTop
      (𝓝 (exp (-Real.eulerMascheroniConstant))) := by
  have hd : Tendsto (fun z : ℝ => 2*z) atTop atTop :=
    tendsto_id.const_mul_atTop (by norm_num)
  have h := (mertens_floor_half_log_tendsto.comp hd).mul tendsto_log_div_log_double
  simp only [mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with z hz
  have hlog := log_pos (show 1 < 2*z by linarith)
  change primeProduct ⌊2*z/2⌋₊ * log (2*z) * (log z / log (2*z)) = _
  rw [show 2*z/2 = z by ring]
  field_simp
end
end
end TwinH2.Iwaniec
end
/- H1BFIPrimePowers -/
section
open ArithmeticFunction Finset Real
open MathlibNt.SieveTheory.LiLiuPrereqWF
open BombieriVinogradov.WeightedBombieriVinogradov
open BombieriVinogradov.PrimeCountingConversion
namespace H1Transfer
noncomputable section
theorem bfiResidue_iff_dvd (d n : ℕ) : (-2 : ZMod d) = (n : ZMod d) ↔ d ∣ n+2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [← h]
    ring
  · intro h
    calc
      (-2 : ZMod d) = ((n : ZMod d)+2)-2 := by rw [h]; ring
      _ = _ := by ring
end
end H1Transfer
end
/- H1TailEndpoints -/
section
open Finset Filter Real H1ShellCounts H1Transfer
open scoped Topology
namespace H1Tail
noncomputable section
def tailPrimeBand (x : ℝ) : Finset ℕ :=
  (Icc 0 ⌊2*x+2⌋₊).filter fun q =>
    q.Prime ∧ x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ (2*x)^2
end
end H1Tail
end
/- H1TailRevisedInterior -/
section
noncomputable section
open Filter Finset Real H1ShellCounts H1Transfer TwinH2
open scoped Topology
namespace H1Tail
def tailInteriorPrimeBand (x : ℝ) : Finset ℕ :=
  (tailPrimeBand x).filter (fun q : ℕ => 2*x < (q : ℝ)^3 ∧ (q : ℝ)^5 ≤ x^2)
end H1Tail
end
end
/- H1WuUniformTail -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology Interval
namespace H1Tail.Uniform
def level (t : ℝ) : ℝ := (2-4*t)/3-1/1000000
def markTime (x : ℝ) (q : ℕ) : ℝ := chenAngle x 1 q
end H1Tail.Uniform
end
end
/- H1WuRootTransfer -/
section
noncomputable section
open Finset Filter Real H1ShellCounts H1Transfer TwinH2 H1AWu
open scoped Topology
namespace H1Tail.Uniform
def box (x a b : ℝ) : Finset ℕ :=
  (tailInteriorPrimeBand x).filter fun q => a < markTime x q ∧ markTime x q ≤ b
end H1Tail.Uniform
end
end
/- H1WuPaths -/
section
noncomputable section
open Filter Finset Real H1AWu H1Transfer H1Head.Pascadi H1Tail.WuGrid.Fixed
open scoped Topology
namespace H1Tail.Flow
structure Band where
  a : ℝ
  b : ℝ
  lo : 1/3 ≤ a
  lt : a < b
  hi : b ≤ 2/5
  narrow : b-a ≤ 1/100000000
end H1Tail.Flow
end
end
/- H1BTypeIIILogAbsorption -/
section
noncomputable section
namespace H1Tail.TypeIII
theorem powerSaving_absorbs_logLoss {σ : ℝ} (hσ : 0 < σ) (A C : ℕ) :
    ∃ K : ℝ, 0 < K ∧ ∀ {x : ℝ}, 1 ≤ x →
      x^(1-σ)*(1+Real.log x)^C ≤ K*x/(1+Real.log x)^A := by
  let n := A+C
  let d : ℝ := σ/((n : ℝ)+1)
  let K : ℝ := (1+d⁻¹)^n
  have hd : 0 < d := by dsimp only [d]; positivity
  have hK : 0 < K := by dsimp only [K]; positivity
  refine ⟨K, hK, ?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hx₁ : (1 : ℝ) ≤ x^d := Real.one_le_rpow hx hd.le
  have hl := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hx₀ d)
  rw [Real.log_rpow hx₀] at hl
  have hlog : Real.log x ≤ x^d/d := (le_div_iff₀ hd).mpr (by linarith)
  have hL : 0 < 1+Real.log x := by linarith [Real.log_nonneg hx]
  have hbase : 1+Real.log x ≤ (1+d⁻¹)*x^d := by
    simpa only [add_mul, one_mul, div_eq_mul_inv, mul_comm (d⁻¹)] using add_le_add hx₁ hlog
  have hdeg : d*(n : ℝ) ≤ σ := by
    change (σ/((n : ℝ)+1))*(n : ℝ) ≤ σ
    rw [div_mul_eq_mul_div]
    apply (div_le_iff₀ (show 0 < (n : ℝ)+1 by positivity)).mpr
    nlinarith
  have hmon : (x^d)^n ≤ x^σ := by
    have he : (x^d)^n = x^(d*(n : ℝ)) := by
      rw [Real.rpow_mul hx₀.le, Real.rpow_natCast]
    rw [he]
    exact Real.rpow_le_rpow_of_exponent_le hx hdeg
  have hpow : (1+Real.log x)^n ≤ K*x^σ := by
    calc
      _ ≤ ((1+d⁻¹)*x^d)^n := pow_le_pow_left₀ hL.le hbase n
      _ = K*(x^d)^n := by rw [mul_pow]
      _ ≤ _ := mul_le_mul_of_nonneg_left hmon hK.le
  apply (le_div_iff₀ (pow_pos hL A)).mpr
  calc
    _ = x^(1-σ)*(1+Real.log x)^n := by
      simp only [n, pow_add]; ring
    _ ≤ x^(1-σ)*(K*x^σ) := mul_le_mul_of_nonneg_left hpow (Real.rpow_nonneg hx₀.le _)
    _ = K*x := by
      have hp : x^(1-σ)*x^σ = x := by
        rw [← Real.rpow_add hx₀, sub_add_cancel, Real.rpow_one]
      rw [mul_left_comm (x^(1-σ)), hp]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIDivisorSubpower -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
noncomputable section
namespace H1Tail.TypeIII
private theorem valuation_succ_le_two_pow (e : ℕ) : e+1 ≤ (2 : ℕ)^e := by
  induction e with
  | zero => norm_num
  | succ e ih =>
    rw [pow_succ]
    omega
private theorem divisor_small_prime_factor {δ : ℝ} (hδ : 0 < δ)
    {L : ℕ} (hL : 0 < L) (hLinv : δ⁻¹ ≤ (L : ℝ))
    {p : ℕ} (hp : 2 ≤ p) (e : ℕ) :
    (e : ℝ)+1 ≤ (L : ℝ)*((p^e : ℕ) : ℝ)^δ := by
  have hL₀ : 0 ≤ (L : ℝ) := Nat.cast_nonneg _
  have he : ((e/L : ℕ) : ℝ) ≤ δ*(e : ℝ) := by
    have hq : δ⁻¹*((e/L : ℕ) : ℝ) ≤ (e : ℝ) := calc
      _ ≤ (L : ℝ)*((e/L : ℕ) : ℝ) :=
        mul_le_mul_of_nonneg_right hLinv (Nat.cast_nonneg _)
      _ ≤ _ := by exact_mod_cast
        (show L*(e/L) ≤ e by rw [Nat.mul_comm]; exact Nat.div_mul_le_self e L)
    calc
      _ = δ*(δ⁻¹*((e/L : ℕ) : ℝ)) := by
        rw [← mul_assoc, mul_inv_cancel₀ hδ.ne', one_mul]
      _ ≤ _ := mul_le_mul_of_nonneg_left hq hδ.le
  have hh : e+1 ≤ L*(e/L+1) := Nat.succ_le_iff.mpr (Nat.lt_mul_div_succ e hL)
  have h2 : ((e/L : ℕ) : ℝ)+1 ≤ (2 : ℝ)^(e/L) := by
    exact_mod_cast valuation_succ_le_two_pow (e/L)
  have hp' : (2 : ℝ) ≤ p := by exact_mod_cast hp
  calc
    _ ≤ (L : ℝ)*(((e/L : ℕ) : ℝ)+1) := by exact_mod_cast hh
    _ ≤ (L : ℝ)*(2 : ℝ)^(e/L) := mul_le_mul_of_nonneg_left h2 hL₀
    _ = (L : ℝ)*(2 : ℝ)^((e/L : ℕ) : ℝ) := by rw [Real.rpow_natCast]
    _ ≤ (L : ℝ)*(2 : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by simpa only [mul_comm δ] using he)) hL₀
    _ ≤ (L : ℝ)*(p : ℝ)^((e : ℝ)*δ) := mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow (by norm_num) hp' (mul_nonneg (Nat.cast_nonneg _) hδ.le)) hL₀
    _ = _ := by rw [Real.rpow_mul (Nat.cast_nonneg p), Real.rpow_natCast, Nat.cast_pow]
private theorem divisor_large_prime_factor {δ : ℝ} {p : ℕ}
    (hp : (2 : ℝ) ≤ (p : ℝ)^δ) (e : ℕ) :
    (e : ℝ)+1 ≤ ((p^e : ℕ) : ℝ)^δ := by
  calc
    _ ≤ (2 : ℝ)^e := by exact_mod_cast valuation_succ_le_two_pow e
    _ ≤ ((p : ℝ)^δ)^e := pow_le_pow_left₀ (by norm_num) hp e
    _ = _ := by rw [Real.rpow_pow_comm (Nat.cast_nonneg p), Nat.cast_pow]
private theorem divisor_prod_rpow_natCast (S : Finset ℕ) (f : ℕ → ℕ) (δ : ℝ) :
    (∏ p ∈ S, (f p : ℝ)^δ) = ((∏ p ∈ S, f p : ℕ) : ℝ)^δ := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    rw [prod_insert hp, prod_insert hp, Nat.cast_mul,
      Real.mul_rpow (Nat.cast_nonneg _) (Nat.cast_nonneg _), ih]
theorem fouvryTau_two_subpower {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau 2 n : ℝ) ≤ C*(n : ℝ)^δ := by
  classical
  let L : ℕ := ⌈δ⁻¹⌉₊
  let T : ℕ := ⌈(2 : ℝ)^δ⁻¹⌉₊
  have hLinv : δ⁻¹ ≤ (L : ℝ) := Nat.le_ceil _
  have hL : 0 < L := Nat.cast_pos.mp ((inv_pos.mpr hδ).trans_le hLinv)
  have hL₁ : (1 : ℝ) ≤ (L : ℝ) := by exact_mod_cast (show 1 ≤ L from hL)
  have hT : (2 : ℝ) ≤ (T : ℝ)^δ := by
    have hceil : (2 : ℝ)^δ⁻¹ ≤ (T : ℝ) := Nat.le_ceil _
    calc
      (2 : ℝ) = ((2 : ℝ)^δ⁻¹)^δ := by
        rw [← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
          inv_mul_cancel₀ hδ.ne', Real.rpow_one]
      _ ≤ _ := Real.rpow_le_rpow (Real.rpow_nonneg (by norm_num) _) hceil hδ.le
  refine ⟨(L : ℝ)^T, pow_pos (Nat.cast_pos.mpr hL) _, ?_⟩
  intro n hn
  let e (p : ℕ) := n.factorization p
  let w (p : ℕ) : ℝ := if p < T then (L : ℝ) else 1
  have hTau : (fouvryTau 2 n : ℝ) = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := by
    rw [(fouvryTau_multiplicative 2).multiplicative_factorization _ hn.ne']
    simp only [Finsupp.prod, Nat.support_factorization, Nat.cast_prod]
    refine prod_congr rfl ?_
    intro p hp
    rw [fouvryTau_prime_pow (Nat.prime_of_mem_primeFactors hp), Nat.multichoose_eq]
    rw [show 2+n.factorization p-1 = n.factorization p+1 by omega,
      Nat.choose_succ_self_right, Nat.cast_add, Nat.cast_one]
  have hsmallCard : (n.primeFactors.filter fun p => p < T).card ≤ T := by
    have hsub : (n.primeFactors.filter fun p => p < T) ⊆ range T :=
      fun p hp => mem_range.mpr (mem_filter.mp hp).2
    simpa only [card_range] using card_le_card hsub
  have hsmall : (∏ p ∈ n.primeFactors, w p) ≤ (L : ℝ)^T := by
    dsimp only [w]
    rw [← prod_filter, prod_const]
    exact pow_le_pow_right₀ hL₁ hsmallCard
  have hpoint (p : ℕ) (hp : p ∈ n.primeFactors) :
      (e p : ℝ)+1 ≤ w p*((p^e p : ℕ) : ℝ)^δ := by
    by_cases hpT : p < T
    · simp only [w, if_pos hpT]
      exact divisor_small_prime_factor hδ hL hLinv (Nat.prime_of_mem_primeFactors hp).two_le _
    · simp only [w, if_neg hpT, one_mul]
      have hTp : (T : ℝ) ≤ (p : ℝ) := by exact_mod_cast (le_of_not_gt hpT : T ≤ p)
      exact divisor_large_prime_factor
        (hT.trans (Real.rpow_le_rpow (Nat.cast_nonneg _) hTp hδ.le)) _
  have hprod : (∏ p ∈ n.primeFactors, p^e p) = n := by
    simpa only [e, Finsupp.prod, Nat.support_factorization] using Nat.prod_factorization_pow_eq_self hn.ne'
  calc
    _ = ∏ p ∈ n.primeFactors, ((e p : ℝ)+1) := hTau
    _ ≤ ∏ p ∈ n.primeFactors, w p*((p^e p : ℕ) : ℝ)^δ :=
      prod_le_prod (fun _ _ => by positivity) hpoint
    _ = (∏ p ∈ n.primeFactors, w p)*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) := by
      rw [prod_mul_distrib]
    _ ≤ (L : ℝ)^T*(∏ p ∈ n.primeFactors, ((p^e p : ℕ) : ℝ)^δ) :=
      mul_le_mul_of_nonneg_right hsmall (prod_nonneg fun _ _ => by positivity)
    _ = _ := by rw [divisor_prod_rpow_natCast n.primeFactors (fun p => p^e p) δ, hprod]
private theorem fouvryTau_order_succ_le_two_pow (k : ℕ) {n : ℕ} (hn : n ≠ 0) :
    fouvryTau (k+1) n ≤ (fouvryTau 2 n)^k := by
  induction k generalizing n with
  | zero => simp [fouvryTau_order_one hn]
  | succ k ih =>
    have hmono (d : ℕ) (hd : d ∈ n.divisors) : fouvryTau 2 d ≤ fouvryTau 2 n := by
      rw [fouvryTau_two, fouvryTau_two]
      apply card_le_card
      intro u hu
      exact Nat.mem_divisors.mpr
        ⟨(Nat.dvd_of_mem_divisors hu).trans (Nat.dvd_of_mem_divisors hd), hn⟩
    rw [fouvryTau_succ]
    calc
      _ ≤ ∑ _d ∈ n.divisors, (fouvryTau 2 n)^k := by
        refine sum_le_sum fun d hd => ?_
        exact (ih (Nat.pos_of_mem_divisors hd).ne').trans
          (pow_le_pow_left₀ (Nat.zero_le _) (hmono d hd) k)
      _ = n.divisors.card*(fouvryTau 2 n)^k := by simp [nsmul_eq_mul]
      _ = _ := by rw [← fouvryTau_two, pow_succ, mul_comm]
theorem fouvryTau_subpower (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ) ≤ C*(n : ℝ)^δ := by
  cases k with
  | zero =>
    refine ⟨1, zero_lt_one, ?_⟩
    intro n hn
    have hτ : fouvryTau 0 n ≤ 1 := by
      rw [fouvryTau, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    simpa only [one_mul] using
      (show (fouvryTau 0 n : ℝ) ≤ 1 by exact_mod_cast hτ).trans (Real.one_le_rpow hn₁ hδ.le)
  | succ k =>
    let ρ : ℝ := δ/((k : ℝ)+1)
    have hρ : 0 < ρ := by dsimp only [ρ]; positivity
    obtain ⟨C,hC,hτ⟩ := fouvryTau_two_subpower hρ
    refine ⟨C^k,pow_pos hC _,?_⟩
    intro n hn
    have hn₁ : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show 1 ≤ n from hn)
    have hn₀ : 0 ≤ (n : ℝ) := Nat.cast_nonneg _
    have hρk : ρ*(k : ℝ) ≤ δ := by
      change (δ/((k : ℝ)+1))*(k : ℝ) ≤ δ
      rw [div_mul_eq_mul_div]
      apply (div_le_iff₀ (show 0 < (k : ℝ)+1 by positivity)).mpr
      nlinarith
    calc
      _ ≤ (fouvryTau 2 n : ℝ)^k := by exact_mod_cast fouvryTau_order_succ_le_two_pow k hn.ne'
      _ ≤ (C*(n : ℝ)^ρ)^k := pow_le_pow_left₀ (Nat.cast_nonneg _) (hτ n hn) k
      _ = C^k*(n : ℝ)^(ρ*(k : ℝ)) := by
        rw [mul_pow, Real.rpow_mul hn₀, Real.rpow_natCast]
      _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le hn₁ hρk)
        (pow_nonneg hC.le _)
theorem fouvryTau_rpow_subpower (k : ℕ) {A ε : ℝ} (hA : 0 < A) (hε : 0 < ε) :
    ∃ C : ℝ, 0 < C ∧ ∀ n : ℕ, 0 < n →
      (fouvryTau k n : ℝ)^A ≤ C*(n : ℝ)^ε := by
  obtain ⟨C,hC,hτ⟩ := fouvryTau_subpower k (div_pos hε hA)
  refine ⟨C^A, Real.rpow_pos_of_pos hC _, ?_⟩
  intro n hn
  calc
    _ ≤ (C*(n : ℝ)^(ε/A))^A :=
      Real.rpow_le_rpow (Nat.cast_nonneg _) (hτ n hn) hA.le
    _ = _ := by
      rw [Real.mul_rpow hC.le (Real.rpow_nonneg (Nat.cast_nonneg n) _),
        ← Real.rpow_mul (Nat.cast_nonneg n), div_mul_cancel₀ ε hA.ne']
private theorem fixed_log_power_subpower (B : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ}, 1 ≤ x → (1+Real.log x)^B ≤ C*x^δ := by
  obtain ⟨C,hC,hbound⟩ := powerSaving_absorbs_logLoss hδ 0 B
  refine ⟨C,hC,?_⟩
  intro x hx
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hpow : x^(1-δ)*(C*x^δ) = C*x := calc
    _ = C*(x^(1-δ)*x^δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx₀, show 1-δ+δ = 1 by ring, Real.rpow_one]
  have hb : x^(1-δ)*(1+Real.log x)^B ≤ C*x := by
    simpa only [pow_zero, div_one] using hbound hx
  exact (mul_le_mul_iff_right₀ (Real.rpow_pos_of_pos hx₀ (1-δ))).mp (hb.trans_eq hpow.symm)
theorem fouvryTau_log_rpow_of_cap (k B : ℕ) {A ε K d : ℝ}
    (hA : 0 < A) (hε : 0 < ε) (hK : 0 < K) (hd : 0 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ {x : ℝ} (hx : 1 ≤ x) {n : ℕ} (hn : 0 < n)
      (hcap : (n : ℝ) ≤ K*x^d),
      (fouvryTau k n : ℝ)^A*(1+Real.log x)^B ≤ C*x^ε := by
  let δ := ε/(d+1)
  have hδ : 0 < δ := div_pos hε (by linarith)
  obtain ⟨C,hC,hτ⟩ := fouvryTau_rpow_subpower k hA hδ
  obtain ⟨L,hL,hlog⟩ := fixed_log_power_subpower B hδ
  refine ⟨(C*K^δ)*L, by positivity, ?_⟩
  intro x hx n hn hcap
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  have hbound : (fouvryTau k n : ℝ)^A ≤ (C*K^δ)*x^(d*δ) := calc
    _ ≤ C*(n : ℝ)^δ := hτ n hn
    _ ≤ C*(K*x^d)^δ :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (Nat.cast_nonneg _) hcap hδ.le) hC.le
    _ = _ := by rw [Real.mul_rpow hK.le (Real.rpow_nonneg hx₀.le _), ← Real.rpow_mul hx₀.le, mul_assoc]
  have htotal : d*δ+δ = ε := calc
    _ = δ*(d+1) := by ring
    _ = ε := div_mul_cancel₀ _ (show d+1 ≠ 0 by linarith)
  have hln : 0 ≤ (1+Real.log x)^B := pow_nonneg (by linarith [Real.log_nonneg hx]) _
  calc
    _ ≤ ((C*K^δ)*x^(d*δ))*(L*x^δ) := mul_le_mul hbound (hlog hx) hln (by positivity)
    _ = ((C*K^δ)*L)*(x^(d*δ)*x^δ) := by ring
    _ = _ := by rw [← Real.rpow_add hx₀, htotal]
end H1Tail.TypeIII
end
end
/- H1SmoothTruncation -/
section
noncomputable section
open Finset Real
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open MathlibNt.SieveTheory.LiLiuPrereqWF.SmallRosser
namespace H1Transfer.TwoDivisor
def truncationExceptions (P D N : ℕ) : Finset ℕ :=
  (P.divisors.filter (fun d => D < d)).biUnion
    (fun d => (Ioc 0 N).filter (fun n => d ∣ n))
theorem coprime_indicator_eq_truncated_of_not_exception {P D N n : ℕ}
    (hP : P ≠ 0) (hn : n ∈ Ioc 0 N) (hex : n ∉ truncationExceptions P D N) :
    (if n.Coprime P then (1 : ℝ) else 0) =
      ∑ d ∈ P.divisors.filter (fun d => d ≤ D),
        if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0 := by
  rw [coprime_indicator_eq_moebius hP]
  symm
  apply sum_subset (filter_subset _ _)
  intro d hd hcut
  have hdD : D < d := lt_of_not_ge fun h => hcut (mem_filter.mpr ⟨hd, h⟩)
  have hdn : ¬ d ∣ n := fun h => hex (mem_biUnion.mpr
    ⟨d, mem_filter.mpr ⟨hd, hdD⟩, mem_filter.mpr ⟨hn, h⟩⟩)
  rw [if_neg hdn]
private theorem divisor_rpow_euler_product {P : ℕ} (hP : Squarefree P) (s : ℝ) :
    ∑ d ∈ P.divisors, (d : ℝ)^s = ∏ p ∈ P.primeFactors, (1+(p : ℝ)^s) := by
  have hprod (T : Finset ℕ) : ((T.prod id : ℕ) : ℝ)^s = ∏ p ∈ T, (p : ℝ)^s := by
    rw [Nat.cast_prod]
    induction T using Finset.induction_on with
    | empty => simp
    | insert p T hp ih =>
      rw [prod_insert hp, prod_insert hp,
        Real.mul_rpow (by simp) (by positivity : 0 ≤ ∏ i ∈ T, ((id i : ℕ) : ℝ)), ih]
      rfl
  rw [sum_divisors_eq_sum_powerset hP, prod_one_add]
  exact sum_congr rfl (fun t _ => hprod t)
theorem sum_truncated_divisor_tail_le {P D : ℕ} (hP : Squarefree P) (hD : 0 < D)
    {s : ℝ} (hs : 0 ≤ s) :
    (∑ d ∈ P.divisors.filter (fun d => D < d), 1/(d : ℝ)) ≤
      (D : ℝ)^(-s) * ∏ p ∈ P.primeFactors, (1+(p : ℝ)^(s-1)) := by
  have hDR : 0 < (D : ℝ) := by exact_mod_cast hD
  calc
    _ ≤ ∑ d ∈ P.divisors.filter (fun d => D < d), (D : ℝ)^(-s)*(d : ℝ)^(s-1) := by
      apply sum_le_sum
      intro d hd
      have hle : (D : ℝ) ≤ (d : ℝ) := by exact_mod_cast (mem_filter.mp hd).2.le
      have hdR : 0 < (d : ℝ) := hDR.trans_le hle
      calc
        _ = (d : ℝ)^(-s)*(d : ℝ)^(s-1) := by
          rw [← Real.rpow_add hdR, show -s+(s-1) = -1 by ring, Real.rpow_neg_one, one_div]
        _ ≤ _ := mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_nonpos hDR hle (neg_nonpos.mpr hs)) (by positivity)
    _ ≤ ∑ d ∈ P.divisors, (D : ℝ)^(-s)*(d : ℝ)^(s-1) :=
      sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => by positivity)
    _ = _ := by rw [← mul_sum, divisor_rpow_euler_product hP]
end H1Transfer.TwoDivisor
end
end
/- H1BTypeIIIExceptionalWeights -/
section
noncomputable section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Tail.TypeIII
private theorem shifted_divisor_power_moment_le
    (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Ioc 0 N) (d k : ℕ) (hN : 1 ≤ N+d) :
    (∑ n ∈ S, (fouvryTau 2 (n+d) : ℝ)^k) ≤
      (N+d : ℝ)*(1+Real.log (N+d))^(2^k-1) := by
  let e : ℕ ↪ ℕ := ⟨fun n => n+d, fun _ _ h => Nat.add_right_cancel h⟩
  have hmap : S.map e ⊆ Ioc 0 (N+d) := by
    intro n hn
    obtain ⟨m, hm, rfl⟩ := mem_map.mp hn
    obtain ⟨hm0, hmN⟩ := mem_Ioc.mp (hS hm)
    exact mem_Ioc.mpr ⟨hm0.trans_le (Nat.le_add_right m d),
      Nat.add_le_add_right hmN d⟩
  have hR : (1 : ℝ) ≤ ((N+d : ℕ) : ℝ) := by exact_mod_cast hN
  calc
    _ = ∑ n ∈ S.map e, (fouvryTau 2 n : ℝ)^k := (sum_map S e _).symm
    _ ≤ ∑ n ∈ Ioc 0 (N+d), (fouvryTau 2 n : ℝ)^k :=
      sum_le_sum_of_subset_of_nonneg hmap (fun _ _ _ => by positivity)
    _ ≤ _ := by
      have hb := sum_fouvryTau_pow_le_real (by norm_num : 1 ≤ (2 : ℕ)) k hR
      rw [Nat.floor_natCast] at hb
      simpa only [Nat.cast_pow, Nat.cast_add] using hb
theorem markedDivisorWeights_exceptional_set_sq_le
    (S : Finset ℕ) {N : ℕ} (hS : S ⊆ Ioc 0 N) (a b : ℕ) :
    let K := max (2^(4*a)-1) (2^(4*b)-1)
    (∑ n ∈ S, (n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b)^2 ≤
      (S.card : ℝ) * ((N : ℝ)+2) * (1+Real.log ((N : ℝ)+2))^K := by
  let K := max (2^(4*a)-1) (2^(4*b)-1)
  let F (n : ℕ) := (fouvryTau 2 n : ℝ)^a*(fouvryTau 2 (n+2) : ℝ)^b
  let L := 1+Real.log ((N : ℝ)+2)
  have hN : 1 ≤ N+2 := by omega
  have hnR : (1 : ℝ) ≤ (N : ℝ)+2 := by linarith [Nat.cast_nonneg (α := ℝ) N]
  have hL : 1 ≤ L := by
    change 1 ≤ 1+Real.log ((N : ℝ)+2)
    linarith [Real.log_nonneg hnR]
  have hS' : S ⊆ Ioc 0 (N+2) := by
    intro n hn
    exact mem_Ioc.mpr ⟨(mem_Ioc.mp (hS hn)).1,
      (mem_Ioc.mp (hS hn)).2.trans (Nat.le_add_right _ _)⟩
  have hL₁ : (∑ n ∈ S, (fouvryTau 2 n : ℝ)^(4*a)) ≤ ((N : ℝ)+2)*L^K := by
    have ha := shifted_divisor_power_moment_le S hS' 0 (4*a) (by simpa only [add_zero] using hN)
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (le_max_left (2^(4*a)-1) (2^(4*b)-1))) (by positivity : 0 ≤ (N : ℝ)+2)
    exact (by simpa only [Nat.cast_add, Nat.cast_zero, Nat.cast_ofNat, add_zero, L] using ha :
      (∑ n ∈ S, (fouvryTau 2 n : ℝ)^(4*a)) ≤ ((N : ℝ)+2)*L^(2^(4*a)-1)).trans hb
  have hL₂ : (∑ n ∈ S, (fouvryTau 2 (n+2) : ℝ)^(4*b)) ≤ ((N : ℝ)+2)*L^K := by
    have ha := shifted_divisor_power_moment_le S hS 2 (4*b) hN
    have hb := mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hL (le_max_right (2^(4*a)-1) (2^(4*b)-1))) (by positivity : 0 ≤ (N : ℝ)+2)
    exact (by simpa only [Nat.cast_add, Nat.cast_ofNat] using ha :
      (∑ n ∈ S, (fouvryTau 2 (n+2) : ℝ)^(4*b)) ≤ ((N : ℝ)+2)*L^(2^(4*b)-1)).trans hb
  have hFn (n : ℕ) : F n^2 ≤
      ((fouvryTau 2 n : ℝ)^(4*a)+(fouvryTau 2 (n+2) : ℝ)^(4*b))/2 := by
    have hpow (x : ℝ) (c : ℕ) : x^(4*c) = ((x^c)^2)^2 := by
      simp only [← pow_mul]
      congr 1
      omega
    rw [hpow, hpow]
    dsimp only [F]
    nlinarith [sq_nonneg (((fouvryTau 2 n : ℝ)^a)^2 - ((fouvryTau 2 (n+2) : ℝ)^b)^2)]
  have hMass : (∑ n ∈ S, F n^2) ≤ ((N : ℝ)+2)*L^K := by
    refine (sum_le_sum (fun n _ => hFn n)).trans ?_
    simp only [div_eq_mul_inv, ← sum_mul, sum_add_distrib]
    linarith only [hL₁, hL₂]
  have hCS := sum_mul_sq_le_sq_mul_sq S (fun _ => (1 : ℝ)) F
  change _ ≤ (S.card : ℝ)*((N : ℝ)+2)*L^K
  simp only [← fouvryTau_two]
  change (∑ n ∈ S, F n)^2 ≤ _
  simp only [one_mul, one_pow, sum_const, nsmul_eq_mul, mul_one] at hCS
  calc
    _ ≤ (S.card : ℝ) * ∑ n ∈ S, F n^2 := hCS
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hMass (Nat.cast_nonneg _)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIRoughHardTransfer -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open scoped Topology
namespace H1Tail.TypeIII
def roughCoprimeWeight (P n : ℕ) : ℝ :=
  if n.Coprime P then 1 else 0
def roughTruncatedWeight (P D n : ℕ) : ℝ :=
  ∑ d ∈ P.divisors.filter (fun d => d ≤ D),
    if d ∣ n then (ArithmeticFunction.moebius d : ℝ) else 0
private theorem prime_log_div_sum_le {S : Finset ℕ} {N : ℕ} (hN : 0 < N)
    (hS : ∀ p ∈ S, p.Prime ∧ p ≤ N) :
    (∑ p ∈ S, Real.log (p : ℝ) / (p : ℝ)) ≤ 2 * Real.log (N : ℝ) := by
  have hdiv (p : ℕ) (hp : p ∈ S) : 1 ≤ N / p :=
    (Nat.le_div_iff_mul_le (hS p hp).1.pos).2 (by simpa using (hS p hp).2)
  have hfac (p : ℕ) (hp : p ∈ S) : N / p ≤ N.factorial.factorization p := by
    let b := Nat.log p N + 2
    rw [Nat.factorization_factorial (hS p hp).1 (show Nat.log p N < b by dsimp [b]; omega)]
    have hmem : 1 ∈ Ico 1 b := mem_Ico.mpr ⟨le_rfl, by dsimp [b]; omega⟩
    simpa only [pow_one] using
      (single_le_sum (fun i _ => Nat.zero_le (N / p^i)) hmem)
  have hS' : S ⊆ N.factorial.factorization.support := by
    intro p hp
    rw [Finsupp.mem_support_iff]
    exact ne_of_gt ((Nat.succ_le_iff.mp (hdiv p hp)).trans_le (hfac p hp))
  have hN0 : 0 < (N : ℝ) := by exact_mod_cast hN
  have hterm (p : ℕ) (hp : p ∈ S) :
      (N : ℝ) / 2 * (Real.log (p : ℝ) / (p : ℝ)) ≤
        (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (hS p hp).1.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (hS p hp).1.pos
    have hlog := Real.log_nonneg hp1
    have hmod := Nat.mod_add_div N p
    have hrest := Nat.mod_lt N (hS p hp).1.pos
    have hmul : p ≤ p * (N / p) := by simpa using Nat.mul_le_mul_left p (hdiv p hp)
    have hn : N ≤ 2 * p * (N / p) := by
      rw [Nat.mul_assoc]
      omega
    have hnR : (N : ℝ) ≤ 2 * (p : ℝ) * ((N / p : ℕ) : ℝ) := by exact_mod_cast hn
    calc
      _ ≤ ((N / p : ℕ) : ℝ) * Real.log (p : ℝ) := by
        rw [← mul_div_assoc]
        apply (div_le_iff₀ hp0).2
        nlinarith only [mul_le_mul_of_nonneg_right hnR hlog]
      _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hfac p hp) hlog
  have hlogfac : Real.log (N.factorial : ℝ) ≤ (N : ℝ) * Real.log (N : ℝ) := by
    have h := Real.log_le_log (show 0 < (N.factorial : ℝ) by exact_mod_cast Nat.factorial_pos N)
      (show (N.factorial : ℝ) ≤ (N : ℝ)^N by exact_mod_cast Nat.factorial_le_pow N)
    simpa only [Real.log_pow] using h
  apply (mul_le_mul_iff_right₀ (show 0 < (N : ℝ) / 2 by positivity)).1
  calc
    _ ≤ ∑ p ∈ S, (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) := by
      rw [mul_sum]
      exact sum_le_sum hterm
    _ ≤ ∑ p ∈ N.factorial.factorization.support,
          (N.factorial.factorization p : ℝ) * Real.log (p : ℝ) :=
      sum_le_sum_of_subset_of_nonneg hS' (fun p _ _ =>
        mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg p))
    _ = Real.log (N.factorial : ℝ) := (Real.log_nat_eq_sum_factorization N.factorial).symm
    _ ≤ _ := hlogfac.trans_eq (by ring)
private theorem rankinEulerFactor_le {K z : ℝ} (hK : 0 ≤ K) (hz : 1 < z)
    {p : ℕ} (hp : p.Prime) (hpz : (p : ℝ) ≤ z) :
    1 + (p : ℝ)^(K / Real.log z - 1) ≤
      (1 - 1 / (p : ℝ))⁻¹ *
        Real.exp ((K * Real.exp K / Real.log z) * (Real.log (p : ℝ) / (p : ℝ))) := by
  let t := K / Real.log z * Real.log (p : ℝ)
  let δ := (K * Real.exp K / Real.log z) * (Real.log (p : ℝ) / (p : ℝ))
  let b := 1 / (p : ℝ)
  have hlogz := Real.log_pos hz
  have hp0 : 0 < (p : ℝ) := by exact_mod_cast hp.pos
  have hp1 : 1 < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hlogp := Real.log_nonneg hp1.le
  have hb0 : 0 ≤ b := by dsimp [b]; positivity
  have hb1 : 0 < 1 - b := sub_pos.mpr ((div_lt_one hp0).2 hp1)
  have hδ0 : 0 ≤ δ := by dsimp [δ]; positivity
  have ht0 : 0 ≤ t := by dsimp [t]; positivity
  have htK : t ≤ K := by
    calc
      _ ≤ K / Real.log z * Real.log z :=
        mul_le_mul_of_nonneg_left (Real.log_le_log hp0 hpz) (div_nonneg hK hlogz.le)
      _ = _ := div_mul_cancel₀ _ hlogz.ne'
  have hline : Real.exp t - 1 ≤ t * Real.exp K := by
    have h₁ := mul_le_mul_of_nonneg_right (Real.add_one_le_exp (-t)) (Real.exp_pos t).le
    rw [← Real.exp_add, neg_add_cancel, Real.exp_zero] at h₁
    have h₂ := mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr htK) ht0
    nlinarith only [h₁, h₂]
  have hr : (p : ℝ)^(K / Real.log z - 1) = Real.exp t / (p : ℝ) := by
    rw [Real.rpow_sub hp0, Real.rpow_one, Real.rpow_def_of_pos hp0]
    simp only [t, mul_comm]
  have hd : (Real.exp t - 1) / (p : ℝ) ≤ δ := by
    apply (div_le_iff₀ hp0).2
    calc
      _ ≤ t * Real.exp K := hline
      _ = _ := by dsimp [t, δ]; field_simp <;> ring
  have hinv : 1 + b ≤ (1 - b)⁻¹ := by
    rw [← one_div]
    apply (le_div_iff₀ hb1).2
    nlinarith only [sq_nonneg b]
  calc
    _ ≤ (1 + b) + δ := by
      rw [hr]
      dsimp [b]
      rw [sub_div] at hd
      linarith
    _ ≤ (1 + b) * (1 + δ) := by nlinarith only [mul_nonneg hb0 hδ0]
    _ ≤ (1 + b) * Real.exp δ := by
      apply mul_le_mul_of_nonneg_left _ (by linarith)
      simpa [add_comm] using Real.add_one_le_exp δ
    _ ≤ _ := mul_le_mul_of_nonneg_right hinv (Real.exp_pos _).le
theorem roughDivisorTail_rankin_le {P D : ℕ} (hP : Squarefree P) (hD : 0 < D)
    {z K : ℝ} (hz : 2 ≤ z) (hK : 0 ≤ K)
    (hsmall : ∀ p ∈ P.primeFactors, (p : ℝ) ≤ z) :
    (∑ d ∈ P.divisors.filter (fun d => D < d), 1/(d : ℝ)) ≤
      (D : ℝ)^(-(K / Real.log z)) * (primeProduct ⌊z⌋₊)⁻¹ *
        Real.exp (2 * K * Real.exp K) := by
  have hz0 : 0 ≤ z := by linarith
  have hz1 : 1 < z := by linarith
  have hlogz := Real.log_pos hz1
  let B (p : ℕ) := (1 - 1 / (p : ℝ))⁻¹
  let c := K * Real.exp K / Real.log z
  have hc : 0 ≤ c := by dsimp [c]; positivity
  have hPsub : P.primeFactors ⊆ primesUpTo ⌊z⌋₊ := fun p hp =>
    mem_primesUpTo.mpr ⟨Nat.prime_of_mem_primeFactors hp,
      (Nat.le_floor_iff hz0).2 (hsmall p hp)⟩
  have hN : 0 < ⌊z⌋₊ := by
    exact Nat.succ_le_iff.mp ((Nat.le_floor_iff hz0).2 (by push_cast; linarith))
  have hsum := prime_log_div_sum_le hN (fun p hp => mem_primesUpTo.mp (hPsub hp))
  have hsum' : (∑ p ∈ P.primeFactors, c * (Real.log (p : ℝ) / (p : ℝ))) ≤
      2 * K * Real.exp K := by
    rw [← mul_sum]
    calc
      _ ≤ c * (2 * Real.log (⌊z⌋₊ : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum hc
      _ ≤ c * (2 * Real.log z) := by
        have hfloor : 0 < (⌊z⌋₊ : ℝ) := by exact_mod_cast hN
        exact mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_left (Real.log_le_log hfloor (Nat.floor_le hz0)) (by norm_num))
          hc
      _ = _ := by dsimp [c]; field_simp <;> ring
  have hB1 (p : ℕ) (hp : p ∈ primesUpTo ⌊z⌋₊) : 1 ≤ B p := by
    have hpp : 1 < (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1.one_lt
    have hp0 : 0 < (p : ℝ) := by linarith
    have hden := sub_pos.mpr ((div_lt_one hp0).2 hpp)
    dsimp [B]
    rw [← one_div]
    exact (le_div_iff₀ hden).2 (by simp)
  have hB :
      (∏ p ∈ P.primeFactors, B p) ≤ (primeProduct ⌊z⌋₊)⁻¹ := by
    rw [show (primeProduct ⌊z⌋₊)⁻¹ = ∏ p ∈ primesUpTo ⌊z⌋₊, B p by
      simp only [primeProduct, Finset.prod_inv_distrib, B]]
    first
    | exact prod_le_prod_of_subset_of_one_le hPsub
        (fun p hp => zero_le_one.trans (hB1 p (hPsub hp))) (fun p hp _ => hB1 p hp)
    | exact prod_le_prod_of_subset_of_one_le hPsub (fun p hp _ => hB1 p hp)
  have hEuler : (∏ p ∈ P.primeFactors, (1 + (p : ℝ)^(K / Real.log z - 1))) ≤
      (primeProduct ⌊z⌋₊)⁻¹ * Real.exp (2 * K * Real.exp K) := by
    calc
      _ ≤ ∏ p ∈ P.primeFactors, B p * Real.exp (c * (Real.log (p : ℝ) / (p : ℝ))) := by
        apply Finset.prod_le_prod
        · intro p hp
          positivity
        · intro p hp
          exact rankinEulerFactor_le hK hz1 (Nat.prime_of_mem_primeFactors hp) (hsmall p hp)
      _ = (∏ p ∈ P.primeFactors, B p) *
          Real.exp (∑ p ∈ P.primeFactors, c * (Real.log (p : ℝ) / (p : ℝ))) := by
        rw [prod_mul_distrib, Real.exp_sum]
      _ ≤ _ := mul_le_mul hB (Real.exp_le_exp.mpr hsum')
        (Real.exp_pos _).le
        ((prod_nonneg fun p hp => zero_le_one.trans (hB1 p (hPsub hp))).trans hB)
  calc
    _ ≤ (D : ℝ)^(-(K / Real.log z)) *
        ∏ p ∈ P.primeFactors, (1 + (p : ℝ)^(K / Real.log z - 1)) :=
      sum_truncated_divisor_tail_le hP hD (div_nonneg hK hlogz.le)
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hEuler (by positivity)
def roughSiftingThreshold (x : ℝ) : ℝ :=
  x ^ (1 / Real.log (Real.log x))
private theorem log_roughSiftingThreshold {x : ℝ} (hx : 0 < x) :
    Real.log (roughSiftingThreshold x) = Real.log x / Real.log (Real.log x) := by
  rw [roughSiftingThreshold, Real.log_rpow hx]
  ring
private theorem tendsto_roughSiftingThreshold : Tendsto roughSiftingThreshold atTop atTop := by
  have hhalf : Tendsto (fun x : ℝ => (Real.log x)^(1/2 : ℝ) / 2) atTop atTop :=
    ((tendsto_rpow_atTop (by norm_num : (0 : ℝ) < 1/2)).comp
      Real.tendsto_log_atTop).atTop_div_const (by norm_num)
  have hlower : ∀ᶠ x : ℝ in atTop,
      (Real.log x)^(1/2 : ℝ) / 2 ≤ Real.log (roughSiftingThreshold x) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ),
      Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ)] with x hx hL
    let L := Real.log x
    have hL0 : 0 < L := by dsimp [L]; linarith
    have hLlog : 0 < Real.log L := Real.log_pos hL
    have hr : 0 < L^(1/2 : ℝ) := Real.rpow_pos_of_pos hL0 _
    have hlog := Real.log_le_sub_one_of_pos hr
    rw [Real.log_rpow hL0] at hlog
    have hlog' : Real.log L ≤ 2 * L^(1/2 : ℝ) := by linarith
    have hsq : L^(1/2 : ℝ) * L^(1/2 : ℝ) = L := by
      rw [← Real.rpow_add hL0, show (1/2 : ℝ) + 1/2 = 1 by norm_num, Real.rpow_one]
    rw [log_roughSiftingThreshold (by linarith : 0 < x)]
    change L^(1/2 : ℝ) / 2 ≤ L / Real.log L
    exact (le_div_iff₀ hLlog).2 (by
      have h := mul_le_mul_of_nonneg_left hlog' hr.le
      nlinarith only [h, hsq])
  have hlog : Tendsto (fun x : ℝ => Real.log (roughSiftingThreshold x)) atTop atTop := by
    apply tendsto_atTop.2
    intro B
    filter_upwards [(tendsto_atTop.1 hhalf) B, hlower] with x hx hy
    exact hx.trans hy
  refine (Real.tendsto_exp_atTop.comp hlog).congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with x hx
  exact Real.exp_log (Real.rpow_pos_of_pos (by linarith : 0 < x) _)
section
private theorem eventually_inv_primeProduct_le :
    ∀ᶠ z : ℝ in atTop, (primeProduct ⌊z⌋₊)⁻¹ ≤
      (2 / Real.exp (-Real.eulerMascheroniConstant)) * Real.log z := by
  let c := Real.exp (-Real.eulerMascheroniConstant)
  have hc : 0 < c := Real.exp_pos _
  filter_upwards [eventually_gt_atTop (1 : ℝ),
    TwinH2.Iwaniec.mertens_floor_log_tendsto.eventually_const_lt
      (show c / 2 < c by linarith)] with z hz hM
  have hzlog := Real.log_pos hz
  have hproduct : 0 < primeProduct ⌊z⌋₊ := by
    by_contra! h
    have hle := mul_nonpos_of_nonpos_of_nonneg h hzlog.le
    change c / 2 < primeProduct ⌊z⌋₊ * Real.log z at hM
    linarith
  rw [← one_div (primeProduct ⌊z⌋₊)]
  apply (div_le_iff₀ hproduct).2
  change 1 ≤ (2 / c * Real.log z) * primeProduct ⌊z⌋₊
  have hbound : c / 2 ≤ primeProduct ⌊z⌋₊ * Real.log z := hM.le
  apply (mul_le_mul_iff_right₀ hc).1
  calc
    c * 1 = 2 * (c / 2) := by ring
    _ ≤ 2 * (primeProduct ⌊z⌋₊ * Real.log z) :=
      mul_le_mul_of_nonneg_left hbound (by norm_num)
    _ = c * ((2 / c * Real.log z) * primeProduct ⌊z⌋₊) := by
      field_simp [hc.ne'] <;> ring
end
section
theorem eventually_roughDivisorTail_logSaving (η A : ℝ) (hη : 0 < η) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ P : ℕ, Squarefree P →
      (∀ p ∈ P.primeFactors, (p : ℝ) < roughSiftingThreshold x) →
      (∑ d ∈ P.divisors.filter (fun d => ⌊x^η⌋₊ < d), 1/(d : ℝ)) ≤
        C * (Real.log x)^(-A) := by
  let K := (A+1)/η
  let C₀ := 2 / Real.exp (-Real.eulerMascheroniConstant)
  have hK : 0 < K := div_pos (by linarith) hη
  have hC₀ : 0 < C₀ := by dsimp [C₀]; positivity
  refine ⟨(2:ℝ)^K * C₀ * Real.exp (2*K*Real.exp K), by positivity, ?_⟩
  have hloglog : Tendsto (fun x : ℝ => Real.log (Real.log x)) atTop atTop :=
    Real.tendsto_log_atTop.comp Real.tendsto_log_atTop
  filter_upwards [eventually_gt_atTop (1 : ℝ), Real.tendsto_log_atTop.eventually_gt_atTop (1 : ℝ),
    hloglog.eventually_ge_atTop (1 : ℝ), (tendsto_rpow_atTop hη).eventually_ge_atTop (2 : ℝ),
    tendsto_roughSiftingThreshold.eventually_ge_atTop (max (2 : ℝ) (Real.exp 1)),
    tendsto_roughSiftingThreshold.eventually eventually_inv_primeProduct_le]
    with x hx hL hlogL hpowX hZ hM P hP hsmall
  let L := Real.log x
  let z := roughSiftingThreshold x
  let D := ⌊x^η⌋₊
  let s := K / Real.log z
  have hx0 : 0 < x := by linarith
  have hL0 : 0 < L := by dsimp [L]; linarith
  have hLL : 0 < Real.log L := by dsimp [L]; linarith
  have hlogz : Real.log z = L / Real.log L := log_roughSiftingThreshold hx0
  have hZ₂ : 2 ≤ z := (le_max_left _ _).trans hZ
  have hZ₀ : 0 < z := by linarith
  have hlogz₁ : 1 ≤ Real.log z := by
    have hh := Real.log_le_log (Real.exp_pos 1) ((le_max_right _ _).trans hZ)
    simpa only [Real.log_exp] using hh
  have hlogz₀ : 0 < Real.log z := by linarith
  have hlogzL : Real.log z ≤ L := by
    rw [hlogz]
    exact (div_le_iff₀ hLL).2 (by
      simpa using mul_le_mul_of_nonneg_left hlogL hL0.le)
  have hs₀ : 0 ≤ s := div_nonneg hK.le hlogz₀.le
  have hsK : s ≤ K := (div_le_iff₀ hlogz₀).2
    (by simpa using mul_le_mul_of_nonneg_left hlogz₁ hK.le)
  have hDhalf : x^η/2 ≤ (D : ℝ) := by
    have hf : x^η < (D : ℝ) + 1 := Nat.lt_floor_add_one (x^η)
    linarith
  have hD : 0 < D := by
    exact_mod_cast (show 0 < (D : ℝ) by linarith)
  have hpidentity : (x^η)^(-s) = L^(-(A+1)) := by
    rw [Real.rpow_def_of_pos (Real.rpow_pos_of_pos hx0 η), Real.log_rpow hx0,
      Real.rpow_def_of_pos hL0]
    have ht : η * Real.log x * -s = Real.log L * (-(A+1)) := by
      change η * L * -(K / Real.log z) = _
      rw [hlogz]
      dsimp [K]
      field_simp [hL0.ne', hLL.ne', hη.ne'] <;> ring
    rw [ht]
  have hDpow : (D : ℝ)^(-s) ≤ (2 : ℝ)^K * L^(-(A+1)) := by
    calc
      _ ≤ (x^η/2)^(-s) :=
        Real.rpow_le_rpow_of_nonpos (by positivity) hDhalf (neg_nonpos.mpr hs₀)
      _ = (2 : ℝ)^s * (x^η)^(-s) := by
        rw [Real.div_rpow (by positivity) (by norm_num : (0 : ℝ) ≤ 2),
          Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), div_inv_eq_mul, mul_comm]
      _ ≤ _ := by
        rw [hpidentity]
        exact mul_le_mul_of_nonneg_right
          (Real.rpow_le_rpow_of_exponent_le (by norm_num) hsK) (by positivity)
  have hMint : 0 ≤ (primeProduct ⌊z⌋₊)⁻¹ := by
    apply inv_nonneg.mpr
    unfold primeProduct
    apply prod_nonneg
    intro p hp
    have hp0 : 0 < (p : ℝ) := by exact_mod_cast (mem_primesUpTo.mp hp).1.pos
    have hp1 : (1 : ℝ) ≤ p := by exact_mod_cast (mem_primesUpTo.mp hp).1.pos
    exact sub_nonneg.mpr ((div_le_one hp0).2 hp1)
  have hM' : (primeProduct ⌊z⌋₊)⁻¹ ≤ C₀ * L :=
    hM.trans (mul_le_mul_of_nonneg_left hlogzL hC₀.le)
  have hLast : L^(-(A+1)) * L = L^(-A) := by
    calc
      _ = L^(-(A+1))*L^(1:ℝ) := by rw [Real.rpow_one]
      _ = _ := by rw [← Real.rpow_add hL0, show -(A+1)+1 = -A by ring]
  calc
    _ ≤ (D : ℝ)^(-s) * (primeProduct ⌊z⌋₊)⁻¹ * Real.exp (2*K*Real.exp K) :=
      roughDivisorTail_rankin_le hP hD hZ₂ hK.le (fun p hp => (hsmall p hp).le)
    _ ≤ ((2:ℝ)^K * L^(-(A+1))) * (C₀ * L) * Real.exp (2*K*Real.exp K) :=
      mul_le_mul_of_nonneg_right (mul_le_mul hDpow hM' hMint (by positivity)) (Real.exp_pos _).le
    _ = _ := by
      rw [show ((2:ℝ)^K * L^(-(A+1))) * (C₀*L) * Real.exp (2*K*Real.exp K) =
        ((2:ℝ)^K * C₀ * Real.exp (2*K*Real.exp K)) * (L^(-(A+1))*L) by ring, hLast]
end
theorem roughTruncatedWeight_abs_le {P D n : ℕ} (hn : n ≠ 0) :
    |roughTruncatedWeight P D n| ≤ (n.divisors.card : ℝ) := by
  let S := (P.divisors.filter (fun d => d ≤ D)).filter (fun d => d ∣ n)
  have hS : S ⊆ n.divisors := by
    intro d hd
    exact Nat.mem_divisors.mpr ⟨(mem_filter.mp hd).2, hn⟩
  rw [show roughTruncatedWeight P D n = ∑ d ∈ S, (ArithmeticFunction.moebius d : ℝ) by
    rw [roughTruncatedWeight]
    simp only [S, sum_filter]]
  calc
    _ ≤ ∑ d ∈ S, |(ArithmeticFunction.moebius d : ℝ)| := by
      simpa only [Real.norm_eq_abs] using
        (norm_sum_le S (fun d => (ArithmeticFunction.moebius d : ℝ)))
    _ ≤ ∑ _d ∈ S, (1 : ℝ) :=
      sum_le_sum (fun d _ => by
        exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d)))
    _ = (S.card : ℝ) := by simp
    _ ≤ _ := by exact_mod_cast card_le_card hS
def originalTypeIIIHardShell (x Y : ℝ) (n q : ℕ) : Prop :=
  x < (n : ℝ) ∧ (n : ℝ) ≤ Y ∧ q^5 ≤ n^2 ∧ n < q^3
def hardBandResidueWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if (n : ZMod (qr.1*qr.2)) = -2 then 1 else 0
def hardBandPrincipalWeight (qr : ℕ × ℕ) (n : ℕ) : ℝ :=
  if n.Coprime (qr.1*qr.2) then ((qr.1*qr.2).totient : ℝ)⁻¹ else 0
def roughShortTupleProduct (v : ℕ × ℕ × ℕ × ℕ) : ℕ :=
  v.1 * v.2.1 * v.2.2.1 * v.2.2.2
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardOriginalAsymptotic -/
section
noncomputable section
open Finset Filter
open AnalyticNumberTheory.Mertens
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Topology
namespace H1Tail.TypeIII
theorem truncationExceptions_card_le_roughDivisorTail {P D N : ℕ} (hD : 0 < D) :
    ((truncationExceptions P D N).card : ℝ) ≤
      (N : ℝ) * ∑ d ∈ P.divisors.filter (fun d => D < d), 1/(d : ℝ) := by
  let E := P.divisors.filter (fun d => D < d)
  have hcard : (truncationExceptions P D N).card ≤ ∑ d ∈ E, N/d := by
    simpa only [truncationExceptions, Nat.Ioc_filter_dvd_card_eq_div, E] using
      (card_biUnion_le (s := E) (t := fun d => (Ioc 0 N).filter (fun n => d ∣ n)))
  calc
    _ ≤ ∑ d ∈ E, ((N/d : ℕ) : ℝ) := by exact_mod_cast hcard
    _ ≤ ∑ d ∈ E, (N : ℝ)*(1/(d : ℝ)) := by
      apply sum_le_sum
      intro d hd
      have hdR : 0 < (d : ℝ) := by exact_mod_cast (hD.trans (mem_filter.mp hd).2)
      rw [mul_one_div]
      apply (le_div_iff₀ hdR).2
      exact_mod_cast Nat.div_mul_le_self N d
    _ = _ := by rw [← mul_sum]
def roughSiftingPrimeProduct (z : ℝ) : ℕ :=
  ∏ p ∈ (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z), p
theorem roughSiftingPrimeProduct_primeFactors (z : ℝ) :
    (roughSiftingPrimeProduct z).primeFactors =
      (primesUpTo ⌊z⌋₊).filter (fun p : ℕ => (p : ℝ) < z) := by
  exact Nat.primeFactors_prod fun p hp => (mem_primesUpTo.mp (mem_filter.mp hp).1).1
theorem roughSiftingPrimeProduct_squarefree (z : ℝ) :
    Squarefree (roughSiftingPrimeProduct z) := by
  have hsf (S : Finset ℕ) (hS : ∀ p ∈ S, p.Prime) : Squarefree (∏ p ∈ S, p) := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert p S hp ih =>
      have hpP := hS p (mem_insert_self _ _)
      have hSP : ∀ q ∈ S, q.Prime := fun q hq => hS q (mem_insert_of_mem hq)
      have hSq := ih hSP
      rw [prod_insert hp]
      refine Nat.squarefree_mul_iff.mpr ⟨hpP.coprime_iff_not_dvd.mpr ?_, hpP.squarefree, hSq⟩
      intro hd
      have hmem := Nat.mem_primeFactors.mpr ⟨hpP, hd, hSq.ne_zero⟩
      exact hp (Nat.primeFactors_prod hSP ▸ hmem)
  exact hsf _ (fun p hp => (mem_primesUpTo.mp (mem_filter.mp hp).1).1)
section
theorem eventually_roughSiftingPrimeProduct_exceptions_logSaving
    (η A : ℝ) (hη : 0 < η) (hA : 0 ≤ A) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ N : ℕ,
      ((truncationExceptions (roughSiftingPrimeProduct (roughSiftingThreshold x))
        ⌊x^η⌋₊ N).card : ℝ) ≤ C * (N : ℝ) * (Real.log x)^(-A) := by
  obtain ⟨C, hC, hTail⟩ := eventually_roughDivisorTail_logSaving η A hη hA
  refine ⟨C,hC,?_⟩
  filter_upwards [hTail, (tendsto_rpow_atTop hη).eventually_ge_atTop (1 : ℝ)]
    with x hx hxpow N
  let z := roughSiftingThreshold x
  let P := roughSiftingPrimeProduct z
  have hD : 0 < ⌊x^η⌋₊ := by
    exact Nat.succ_le_iff.mp (Nat.le_floor (by simpa using hxpow))
  have hTail' := hx P (roughSiftingPrimeProduct_squarefree z) (by
    intro p hp
    rw [roughSiftingPrimeProduct_primeFactors z] at hp
    exact (mem_filter.mp hp).2)
  calc
    _ ≤ (N : ℝ) * ∑ d ∈ P.divisors.filter (fun d => ⌊x^η⌋₊ < d), 1/(d : ℝ) :=
      truncationExceptions_card_le_roughDivisorTail hD
    _ ≤ (N : ℝ) * (C * (Real.log x)^(-A)) := mul_le_mul_of_nonneg_left hTail' (Nat.cast_nonneg _)
    _ = _ := by ring
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardRectanglePartition -/
section
noncomputable section
open Finset
open scoped Classical
namespace H1Tail.TypeIII
abbrev HardOriginalAtom := (ℕ × ℕ) × ((ℕ × ℕ × ℕ × ℕ) × (ℕ × ℕ × ℕ))
def hardOriginalProduct (v : ℕ × ℕ × ℕ × ℕ) (k : ℕ × ℕ × ℕ) : ℕ :=
  roughShortTupleProduct v * (k.1*k.2.1*k.2.2)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardAssembly -/
section
noncomputable section
open Finset Filter
open H1Transfer.TwoDivisor
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
def hardAssemblyAtomProduct (z : HardOriginalAtom) : ℕ :=
  hardOriginalProduct z.2.1 z.2.2
private theorem hardAssembly_product_pair_fiber_card_le
    (T : Finset HardOriginalAtom) (qr : ℕ × ℕ) {n : ℕ} (hn : n ≠ 0) :
    (T.filter (fun z => z.1 = qr ∧ hardAssemblyAtomProduct z = n)).card ≤
      n.divisors.card^7 := by
  let V := n.divisors
  let R := (V ×ˢ (V ×ˢ (V ×ˢ V))) ×ˢ (V ×ˢ (V ×ˢ V))
  let U := T.filter (fun z => z.1 = qr ∧ hardAssemblyAtomProduct z = n)
  have hMaps : Set.MapsTo Prod.snd (↑U : Set HardOriginalAtom) (↑R : Set _) := by
    intro z hz
    change z ∈ U at hz
    have hprod := (mem_filter.mp hz).2.2
    obtain ⟨w,⟨⟨m,d₀,d₁,d₂⟩,⟨k₀,k₁,k₂⟩⟩⟩ := z
    have he : m*d₀*d₁*d₂*(k₀*k₁*k₂) = n := hprod
    have hm : m ∣ n := ⟨d₀*d₁*d₂*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hd₀ : d₀ ∣ n := ⟨m*d₁*d₂*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hd₁ : d₁ ∣ n := ⟨m*d₀*d₂*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hd₂ : d₂ ∣ n := ⟨m*d₀*d₁*k₀*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hk₀ : k₀ ∣ n := ⟨m*d₀*d₁*d₂*k₁*k₂, by rw [← he]; ac_rfl⟩
    have hk₁ : k₁ ∣ n := ⟨m*d₀*d₁*d₂*k₀*k₂, by rw [← he]; ac_rfl⟩
    have hk₂ : k₂ ∣ n := ⟨m*d₀*d₁*d₂*k₀*k₁, by rw [← he]; ac_rfl⟩
    exact mem_product.mpr ⟨mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hm,hn⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₀,hn⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₁,hn⟩,Nat.mem_divisors.mpr ⟨hd₂,hn⟩⟩⟩⟩,
      mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hk₀,hn⟩,
        mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hk₁,hn⟩,Nat.mem_divisors.mpr ⟨hk₂,hn⟩⟩⟩⟩
  have hInjective : Set.InjOn Prod.snd (↑U : Set HardOriginalAtom) := by
    intro z hz z' hz' he
    change z ∈ U at hz
    change z' ∈ U at hz'
    exact Prod.ext ((mem_filter.mp hz).2.1.trans (mem_filter.mp hz').2.1.symm) he
  calc
    _ ≤ R.card := card_le_card_of_injOn Prod.snd hMaps hInjective
    _ = _ := by simp only [R,V,card_product]; ring
private theorem hardAssembly_residue_negTwo_iff (w n : ℕ) :
    (n : ZMod w) = -2 ↔ w ∣ n+2 := by
  rw [← ZMod.natCast_eq_zero_iff]
  push_cast
  constructor
  · intro h
    rw [h]
    ring
  · intro h
    calc
      (n : ZMod w) = ((n : ZMod w)+2)-2 := by ring
      _ = _ := by rw [h,zero_sub]
private theorem hardAssembly_divisorCard_le_of_dvd {d n : ℕ} (hn : n ≠ 0) (hd : d ∣ n) :
    d.divisors.card ≤ n.divisors.card :=
  card_le_card fun _ he => Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp he).1.trans hd,hn⟩
private theorem hardAssembly_residuePair_weight_le (W : Finset (ℕ × ℕ)) (n b : ℕ) :
    (∑ qr ∈ W, hardBandResidueWeight qr n * ((qr.1*qr.2).divisors.card : ℝ)^b) ≤
      ((n+2).divisors.card : ℝ)^(b+2) := by
  let U := W.filter (fun qr => qr.1*qr.2 ∣ n+2)
  let V := (n+2).divisors ×ˢ (n+2).divisors
  have hn : n+2 ≠ 0 := by omega
  have hU : U ⊆ V := by
    intro qr hqr
    have hd := (mem_filter.mp hqr).2
    have h₀ : qr.1 ∣ qr.1*qr.2 := ⟨qr.2,rfl⟩
    have h₁ : qr.2 ∣ qr.1*qr.2 := ⟨qr.1,Nat.mul_comm _ _⟩
    exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨h₀.trans hd,hn⟩,
      Nat.mem_divisors.mpr ⟨h₁.trans hd,hn⟩⟩
  have hCard : (U.card : ℝ) ≤ ((n+2).divisors.card : ℝ)^2 := by
    have h := card_le_card hU
    simp only [V,card_product,← pow_two] at h
    exact_mod_cast h
  calc
    _ = ∑ qr ∈ U, ((qr.1*qr.2).divisors.card : ℝ)^b := by
      simp only [U,sum_filter,hardBandResidueWeight,hardAssembly_residue_negTwo_iff]
      apply sum_congr rfl
      intro qr hqr
      split_ifs <;> simp
    _ ≤ ∑ _qr ∈ U, ((n+2).divisors.card : ℝ)^b := by
      apply sum_le_sum
      intro qr hqr
      apply pow_le_pow_left₀ (Nat.cast_nonneg _)
      exact_mod_cast hardAssembly_divisorCard_le_of_dvd hn (mem_filter.mp hqr).2
    _ = (U.card : ℝ)*((n+2).divisors.card : ℝ)^b := by simp
    _ ≤ ((n+2).divisors.card : ℝ)^2*((n+2).divisors.card : ℝ)^b :=
      mul_le_mul_of_nonneg_right hCard (by positivity)
    _ = _ := by rw [pow_add]; ring
private theorem hardAssembly_principalPair_weight_le (W : Finset (ℕ × ℕ)) (n b : ℕ) :
    (∑ qr ∈ W, hardBandPrincipalWeight qr n * ((qr.1*qr.2).divisors.card : ℝ)^b) ≤
      ∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹ := by
  apply sum_le_sum
  intro qr hqr
  unfold hardBandPrincipalWeight
  split_ifs
  · exact le_of_eq (mul_comm _ _)
  · simp only [zero_mul]
    positivity
theorem hardAssemblyOriginalProduct_fiber_le
    (T : Finset HardOriginalAtom) (W : Finset (ℕ × ℕ)) (F : HardOriginalAtom → ℂ)
    (a b : ℕ) {C : ℝ} (hC : 0 ≤ C) (hW : ∀ z ∈ T, z.1 ∈ W)
    (hF : ∀ z ∈ T, ‖F z‖ ≤ C*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
      ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)))
    {n : ℕ} (hn : n ≠ 0) :
    (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
      C*(n.divisors.card : ℝ)^(a+7) *
        (((n+2).divisors.card : ℝ)^(b+2) +
          ∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹) := by
  let U := T.filter (fun z => hardAssemblyAtomProduct z = n)
  let V (qr : ℕ × ℕ) := T.filter (fun z => z.1 = qr ∧ hardAssemblyAtomProduct z = n)
  let g (qr : ℕ × ℕ) := ((qr.1*qr.2).divisors.card : ℝ)^b *
    (hardBandResidueWeight qr n + hardBandPrincipalWeight qr n)
  let H := C*(n.divisors.card : ℝ)^a
  let H' := C*(n.divisors.card : ℝ)^(a+7)
  have hH : 0 ≤ H := by dsimp only [H]; positivity
  have hH' : 0 ≤ H' := by dsimp only [H']; positivity
  have hg (qr : ℕ × ℕ) : 0 ≤ g qr := by
    have h₀ : 0 ≤ hardBandResidueWeight qr n := by
      unfold hardBandResidueWeight
      split_ifs <;> norm_num
    have h₁ : 0 ≤ hardBandPrincipalWeight qr n := by
      unfold hardBandPrincipalWeight
      split_ifs <;> positivity
    exact mul_nonneg (by positivity) (add_nonneg h₀ h₁)
  have hSplit : (∑ z ∈ U, ‖F z‖) = ∑ qr ∈ W, ∑ z ∈ V qr, ‖F z‖ := by
    calc
      _ = ∑ z ∈ U, ∑ qr ∈ W, if z.1 = qr then ‖F z‖ else 0 := by
        apply sum_congr rfl
        intro z hz
        have hzW := hW z (mem_filter.mp hz).1
        simp [Finset.sum_ite_eq, hzW]
      _ = _ := by
        rw [sum_comm]
        apply sum_congr rfl
        intro qr hqr
        rw [← sum_filter]
        congr 1
        ext z
        simp only [U,V,mem_filter]
        tauto
  have hV (qr : ℕ × ℕ) :
      (∑ z ∈ V qr, ‖F z‖) ≤ H' * g qr := by
    have hCard : ((V qr).card : ℝ) ≤ (n.divisors.card : ℝ)^7 := by
      exact_mod_cast hardAssembly_product_pair_fiber_card_le T qr hn
    calc
      _ ≤ ∑ _z ∈ V qr, H*g qr := by
        apply sum_le_sum
        intro z hz
        obtain ⟨hzT,hqr,he⟩ := mem_filter.mp hz
        have hh := hF z hzT
        rw [hqr,he] at hh
        simpa only [H,g,mul_assoc] using hh
      _ = ((V qr).card : ℝ)*(H*g qr) := by simp
      _ ≤ (n.divisors.card : ℝ)^7*(H*g qr) :=
        mul_le_mul_of_nonneg_right hCard (mul_nonneg hH (hg qr))
      _ = _ := by simp only [H,H',pow_add]; ring
  calc
    _ = _ := hSplit
    _ ≤ ∑ qr ∈ W, H'*g qr := sum_le_sum fun qr _ => hV qr
    _ = H'*((∑ qr ∈ W, hardBandResidueWeight qr n*((qr.1*qr.2).divisors.card : ℝ)^b) +
        (∑ qr ∈ W, hardBandPrincipalWeight qr n*((qr.1*qr.2).divisors.card : ℝ)^b)) := by
      rw [← mul_sum, ← sum_add_distrib]
      congr 1
      apply sum_congr rfl
      intro qr hqr
      dsimp only [g]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (add_le_add (hardAssembly_residuePair_weight_le W n b)
        (hardAssembly_principalPair_weight_le W n b)) hH'
private theorem hardAssembly_pairTotient_harmonic_le (W : Finset (ℕ × ℕ)) (b : ℕ)
    {X : ℝ} (hX : 1 ≤ X)
    (hW : ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ X) :
    (∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*((qr.1*qr.2).totient : ℝ)⁻¹) ≤
      (1+Real.log X)^(2^(b+3)) := by
  exact (by
      let w (qr : ℕ × ℕ) := qr.1*qr.2
      let V := W.image w
      let p (u : ℕ) := (u.divisors.card : ℝ)^(b+1)/(u : ℝ)
      have hV (u : ℕ) (hu : u ∈ V) : 0 < u ∧ (u : ℝ) ≤ X := by
        obtain ⟨qr,hqr,rfl⟩ := mem_image.mp hu
        exact hW qr hqr
      have hCard (u : ℕ) (hu : u ∈ V) :
          ((W.filter fun qr => w qr = u).card : ℝ) ≤ (u.divisors.card : ℝ)^2 := by
        have hsub : (W.filter fun qr => w qr = u) ⊆ u.divisors ×ˢ u.divisors := by
          intro qr hqr
          have he : qr.1*qr.2 = u := (mem_filter.mp hqr).2
          have hd₀ : qr.1 ∣ u := ⟨qr.2,he.symm⟩
          have hd₁ : qr.2 ∣ u := ⟨qr.1,by rw [← he,Nat.mul_comm]⟩
          exact mem_product.mpr ⟨Nat.mem_divisors.mpr ⟨hd₀,(hV u hu).1.ne'⟩,
            Nat.mem_divisors.mpr ⟨hd₁,(hV u hu).1.ne'⟩⟩
        have hh := card_le_card hsub
        rw [card_product,← pow_two] at hh
        exact_mod_cast hh
      calc
        _ ≤ ∑ qr ∈ W, p (w qr) := by
          apply sum_le_sum
          intro qr hqr
          let u := w qr
          have hu : u ≠ 0 := (hW qr hqr).1.ne'
          have hphi : (u.totient : ℝ)⁻¹ ≤ (u.divisors.card : ℝ)/(u : ℝ) := by
            simpa only [fouvryTau_order_one hu,Nat.cast_one,mul_one,fouvryTau_two,one_div] using
              fouvryTau_div_totient_le 1 u
          calc
            _ ≤ (u.divisors.card : ℝ)^b*((u.divisors.card : ℝ)/(u : ℝ)) :=
              mul_le_mul_of_nonneg_left hphi (by positivity)
            _ = _ := by simp only [p,u,w,pow_succ,div_eq_mul_inv,mul_assoc]
        _ = ∑ u ∈ V, ∑ qr ∈ W.filter (fun qr => w qr = u), p u :=
          (sum_fiberwise_of_maps_to' (fun _ hqr => mem_image_of_mem w hqr) p).symm
        _ = ∑ u ∈ V, ((W.filter fun qr => w qr = u).card : ℝ)*p u := by
          simp only [sum_const,nsmul_eq_mul]
        _ ≤ ∑ u ∈ V, (u.divisors.card : ℝ)^(b+3)/(u : ℝ) := by
          apply sum_le_sum
          intro u hu
          calc
            _ ≤ (u.divisors.card : ℝ)^2*p u :=
              mul_le_mul_of_nonneg_right (hCard u hu) (by dsimp only [p]; positivity)
            _ = _ := by rw [show b+3 = 2+(b+1) by omega,pow_add]; simp [p,div_eq_mul_inv,mul_assoc]
        _ ≤ ∑ u ∈ Ioc 0 ⌊X⌋₊, (fouvryTau (2^(b+3)) u : ℝ)/(u : ℝ) := by
          apply le_trans _ (sum_le_sum_of_subset_of_nonneg
            (fun u hu => mem_Ioc.mpr ⟨(hV u hu).1,Nat.le_floor (hV u hu).2⟩)
            (fun _ _ _ => by positivity))
          apply sum_le_sum
          intro u hu
          apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
          rw [← fouvryTau_two]
          exact_mod_cast fouvryTau_pow_le 2 (b+3) (hV u hu).1.ne'
        _ ≤ _ := sum_fouvryTau_div_le_real _ hX)
theorem hardAssemblyOriginalProduct_fiber_logEnvelope
    {x : ℝ} (hx : 1 ≤ x) (hlog : 1 ≤ Real.log x)
    (T : Finset HardOriginalAtom) (W : Finset (ℕ × ℕ)) (F : HardOriginalAtom → ℂ)
    (a b k : ℕ) {C : ℝ} (hC : 0 ≤ C) (hW : ∀ z ∈ T, z.1 ∈ W)
    (hMod : ∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x)
    (hF : ∀ z ∈ T, ‖F z‖ ≤ (C*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
      ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)))
    {n : ℕ} (hn : n ≠ 0) :
    (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
      (C*(1+(2+Real.log 4)^(2^(b+3)))*(Real.log x)^(k+2^(b+3))) *
        ((n.divisors.card : ℝ)^(a+7)*((n+2).divisors.card : ℝ)^(b+2)) := by
  let L := Real.log x
  let P := 2^(b+3)
  let D := 2+Real.log (4 : ℝ)
  let W₀ := (n.divisors.card : ℝ)^(a+7)
  let W₁ := ((n+2).divisors.card : ℝ)^(b+2)
  have hLP : 1 ≤ L^P := by
    simpa only [one_pow] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hlog P
  have hW₁ : 1 ≤ W₁ := by
    have hd : (1 : ℝ) ≤ ((n+2).divisors.card : ℝ) := by
      exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,by omega⟩⟩ :
        0 < (n+2).divisors.card)
    simpa only [one_pow,W₁] using pow_le_pow_left₀ (by norm_num : (0 : ℝ) ≤ 1) hd (b+2)
  have hD : 0 < D := by dsimp only [D]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hx₀ := zero_lt_one.trans_le hx
  have hU : 0 ≤ 1+Real.log (4*x) := by linarith [Real.log_nonneg (show 1 ≤ 4*x by linarith)]
  have hLUpper : 1+Real.log (4*x) ≤ D*L := by
    rw [Real.log_mul (by norm_num) hx₀.ne']
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 1+Real.log (4:ℝ) by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)])
    dsimp only [D,L]
    nlinarith only [hh]
  have hHarm : (∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b*
        ((qr.1*qr.2).totient : ℝ)⁻¹) ≤ D^P*L^P := by
    refine (hardAssembly_pairTotient_harmonic_le W b (by linarith : 1 ≤ 4*x) hMod).trans ?_
    rw [← mul_pow]
    exact pow_le_pow_left₀ hU hLUpper P
  have hf := hardAssemblyOriginalProduct_fiber_le T W F a b
    (show 0 ≤ C*L^k by positivity) hW hF hn
  calc
    _ ≤ (C*L^k)*W₀*(W₁+(∑ qr ∈ W, ((qr.1*qr.2).divisors.card : ℝ)^b *
          ((qr.1*qr.2).totient : ℝ)⁻¹)) := hf
    _ ≤ (C*L^k)*W₀*(W₁+D^P*L^P) :=
      mul_le_mul_of_nonneg_left (add_le_add le_rfl hHarm) (by dsimp only [W₀]; positivity)
    _ ≤ (C*L^k)*W₀*(W₁*L^P+W₁*(D^P*L^P)) := by
      apply mul_le_mul_of_nonneg_left _ (by dsimp only [W₀]; positivity)
      exact add_le_add
        (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hLP (by positivity : 0 ≤ W₁))
        (by
          have hh := mul_le_mul_of_nonneg_right hW₁ (by positivity : 0 ≤ D^P*L^P)
          simpa only [one_mul] using hh)
    _ = _ := by simp only [L,D,P,W₀,W₁,pow_add]; ring
private theorem hardAssembly_projected_sum_sq_le
    (T : Finset HardOriginalAtom) (E : Finset ℕ) {X : ℕ} (hE : E ⊆ Ioc 0 X)
    (F : HardOriginalAtom → ℂ) (a b : ℕ) {C : ℝ}
    (hMaps : ∀ z ∈ T, hardAssemblyAtomProduct z ∈ E)
    (hFiber : ∀ n ∈ E, (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
      C*((n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b)) :
    ‖∑ z ∈ T, F z‖^2 ≤
      C^2*(E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^(max (2^(4*a)-1) (2^(4*b)-1)) := by
  let g (n : ℕ) := (n.divisors.card : ℝ)^a*((n+2).divisors.card : ℝ)^b
  have hNorm : ‖∑ z ∈ T, F z‖ ≤ C*∑ n ∈ E, g n := by
    calc
      _ ≤ ∑ z ∈ T, ‖F z‖ := norm_sum_le _ _
      _ = ∑ z ∈ T, ∑ n ∈ E, if hardAssemblyAtomProduct z = n then ‖F z‖ else 0 := by
        apply sum_congr rfl
        intro z hz
        simp [Finset.sum_ite_eq,hMaps z hz]
      _ = ∑ n ∈ E, ∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖ := by
        rw [sum_comm]
        simp only [sum_filter]
      _ ≤ ∑ n ∈ E, C*g n := sum_le_sum hFiber
      _ = _ := (mul_sum ..).symm
  calc
    _ ≤ (C*∑ n ∈ E, g n)^2 := pow_le_pow_left₀ (norm_nonneg _) hNorm _
    _ = C^2*(∑ n ∈ E, g n)^2 := by ring
    _ ≤ C^2*((E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^
          (max (2^(4*a)-1) (2^(4*b)-1))) :=
      mul_le_mul_of_nonneg_left (markedDivisorWeights_exceptional_set_sq_le E hE a b) (sq_nonneg C)
    _ = _ := by ring
def hardAssemblyFixedSavingDepth (A a b k : ℕ) : ℕ :=
  A*2+((k+2^(b+3))*2 + max (2^(4*(a+7))-1) (2^(4*(b+2))-1))
theorem hardAssemblyProjectedAtoms_logSaving (A a b k : ℕ) {C₀ CE : ℝ}
    (hC₀ : 0 ≤ C₀) (hCE : 0 ≤ CE) :
    ∃ C > 0, ∀ {x : ℝ}, 1 ≤ x → 1 ≤ Real.log x →
      ∀ (W : Finset (ℕ × ℕ)) (T : Finset HardOriginalAtom) (E : Finset ℕ)
        (F : HardOriginalAtom → ℂ),
      E ⊆ Ioc 0 ⌊2*x⌋₊ →
      (E.card : ℝ) ≤ CE*x/(Real.log x)^(hardAssemblyFixedSavingDepth A a b k) →
      (∀ z ∈ T, z.1 ∈ W) →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ z ∈ T, hardAssemblyAtomProduct z ∈ E) →
      (∀ z ∈ T, ‖F z‖ ≤ (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
        ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z))) →
      ‖∑ z ∈ T, F z‖ ≤ C*x/(Real.log x)^A := by
  let P := 2^(b+3)
  let k₁ := k+P
  let K := max (2^(4*(a+7))-1) (2^(4*(b+2))-1)
  let J := hardAssemblyFixedSavingDepth A a b k
  let D := 2+Real.log (4 : ℝ)
  let C₁ := C₀*(1+D^P)
  have hD : 0 < D := by dsimp only [D]; linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)]
  have hC₁ : 0 ≤ C₁ := by dsimp only [C₁]; positivity
  let C := Real.sqrt (4*(C₁^2+1)*(CE+1)*D^K)
  have hC : 0 < C := by dsimp only [C]; positivity
  refine ⟨C,hC,?_⟩
  intro x hx hlog W T E F hE hSize hW hMod hMaps hF
  let L := Real.log x
  let X := ⌊2*x⌋₊
  have hx₀ := zero_lt_one.trans_le hx
  have hL : 0 < L := zero_lt_one.trans_le hlog
  have hX : (X : ℝ) ≤ 2*x := Nat.floor_le (by positivity)
  have hX₂ : (X : ℝ)+2 ≤ 4*x := by linarith
  have hlog₀ : 0 ≤ 1+Real.log ((X:ℝ)+2) := by
    linarith [Real.log_nonneg (show (1:ℝ) ≤ (X:ℝ)+2 by linarith [Nat.cast_nonneg (α := ℝ) X])]
  have hlog₁ : 1+Real.log ((X:ℝ)+2) ≤ D*L := by
    have h := Real.log_le_log (show 0 < (X:ℝ)+2 by positivity) hX₂
    rw [Real.log_mul (by norm_num) hx₀.ne'] at h
    have hh := mul_le_mul_of_nonneg_left hlog
      (show 0 ≤ 1+Real.log (4:ℝ) by linarith [Real.log_nonneg (by norm_num : (1:ℝ) ≤ 4)])
    dsimp only [D,L]
    nlinarith only [h,hh]
  have hFiber (n : ℕ) (hn : n ∈ E) :
      (∑ z ∈ T.filter (fun z => hardAssemblyAtomProduct z = n), ‖F z‖) ≤
        (C₁*L^k₁)*((n.divisors.card : ℝ)^(a+7)*((n+2).divisors.card : ℝ)^(b+2)) :=
    hardAssemblyOriginalProduct_fiber_logEnvelope hx hlog T W F a b k hC₀ hW hMod hF
      (mem_Ioc.mp (hE hn)).1.ne'
  have hSq : ‖∑ z ∈ T, F z‖^2 ≤
      (C₁*L^k₁)^2*(E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^K :=
    hardAssembly_projected_sum_sq_le T E hE F (a+7) (b+2) hMaps hFiber
  have hPow : (L^k₁)^2*L^K*(L^A)^2 = L^J := by
    have hExp : k₁*2+K+A*2 = J := by
      dsimp only [J,hardAssemblyFixedSavingDepth,k₁,P,K]
      omega
    rw [← pow_mul L k₁ 2, ← pow_mul L A 2, ← pow_add, ← pow_add, hExp]
  have hConst : 4*C₁^2*CE*D^K ≤ C^2 := by
    have hC₁plus : 0 ≤ C₁^2+1 := add_nonneg (sq_nonneg _) zero_le_one
    have hCEplus : 0 ≤ CE+1 := add_nonneg hCE zero_le_one
    have h4 : (0 : ℝ) ≤ 4 := by norm_num
    have hDK := pow_nonneg hD.le K
    dsimp only [C]
    rw [Real.sq_sqrt (mul_nonneg (mul_nonneg (mul_nonneg h4 hC₁plus) hCEplus) hDK)]
    have h₁ : 4*C₁^2 ≤ 4*(C₁^2+1) :=
      mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) h4
    have h₂ : 4*C₁^2*CE ≤ 4*(C₁^2+1)*(CE+1) :=
      mul_le_mul h₁ (le_add_of_nonneg_right zero_le_one) hCE (mul_nonneg h4 hC₁plus)
    exact mul_le_mul_of_nonneg_right h₂ hDK
  have hTarget : 0 ≤ C*x/L^A := div_nonneg (mul_nonneg hC.le hx₀.le) (pow_nonneg hL.le A)
  have hSized : 0 ≤ CE*x/L^J := div_nonneg (mul_nonneg hCE hx₀.le) (pow_nonneg hL.le J)
  have hMainTerm : 0 ≤ (C₁*L^k₁)^2*(CE*x/L^J)*(4*x) :=
    mul_nonneg (mul_nonneg (sq_nonneg _) hSized) (mul_nonneg (by norm_num) hx₀.le)
  refine le_of_pow_le_pow_left₀ (by decide : (2:ℕ) ≠ 0) hTarget ?_
  calc
    _ ≤ (C₁*L^k₁)^2*(E.card : ℝ)*((X:ℝ)+2)*(1+Real.log ((X:ℝ)+2))^K := hSq
    _ ≤ (C₁*L^k₁)^2*(CE*x/L^J)*(4*x)*(D*L)^K :=
       mul_le_mul (mul_le_mul (mul_le_mul_of_nonneg_left hSize (sq_nonneg _)) hX₂
           (add_nonneg (Nat.cast_nonneg _) (by norm_num)) (mul_nonneg (sq_nonneg _) hSized))
         (pow_le_pow_left₀ hlog₀ hlog₁ K) (pow_nonneg hlog₀ K) hMainTerm
    _ = (4*C₁^2*CE*D^K)*(x/L^A)^2 := by
      rw [hPow.symm,mul_pow C₁,mul_pow D,div_pow]
      field_simp [hL.ne']
    _ ≤ C^2*(x/L^A)^2 := mul_le_mul_of_nonneg_right hConst (sq_nonneg _)
    _ = _ := by ring
end H1Tail.TypeIII
end
end
/- H1BTypeIIISmoothWeightedLogSaving -/
section
noncomputable section
open Finset Filter
open scoped BigOperators SchwartzMap FourierTransform Topology
namespace H1Tail.TypeIII
theorem actualSmoothWeighted_unshift_log {x C U : ℝ} (hx : 1 < x) (hC : 0 ≤ C) (A : ℕ)
    (hU : U ≤ C*x/(1+Real.log x)^A) : U ≤ C*x/(Real.log x)^A := by
  have hl : 0 < Real.log x := Real.log_pos hx
  have hpow : (Real.log x)^A ≤ (1+Real.log x)^A :=
    pow_le_pow_left₀ hl.le (by linarith) A
  exact hU.trans (div_le_div_of_nonneg_left (mul_nonneg hC (zero_lt_one.trans hx).le)
    (pow_pos hl _) hpow)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIOriginalHardTypeIII -/
section
noncomputable section
open Finset Filter
open scoped Topology BigOperators
namespace H1Tail.TypeIII
def originalHardTypeIIILabelData (x t d K₀ : ℝ) (W : Finset (ℕ × ℕ)) : Prop :=
  ∀ qu ∈ W, qu.1.Prime ∧ 0 < qu.2 ∧ Nat.Coprime 2 (qu.1*qu.2) ∧
    x^t/K₀ ≤ (qu.1 : ℝ) ∧ (qu.1 : ℝ) ≤ K₀*x^t ∧
    ((qu.1*qu.2 : ℕ) : ℝ) ≤ K₀*x^(t+d)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBAdapter -/
section
noncomputable section
open Finset Filter
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
structure HardHBOriginalLogBox (Tag Short : Type*) where
  lo : Fin 3 → ℕ
  hi : Fin 3 → ℕ
  weak : Finset (Fin 3 × Fin 3)
  strict : Finset (Fin 3 × Fin 3)
  logAxis : Fin 3
  tags : Finset Tag
  mark : Tag → ℕ
  extra : Tag → ℕ
  sieve : Tag → ℕ
  sieveWeight : Tag → ℂ
  shorts : Finset Short
  shortProduct : Short → ℕ
  shortWeight : Short → ℂ
variable {Tag Short : Type*}
abbrev HardHBOrderSixShort (order : Fin 4) :=
  (Fin (order.val+3) → ℕ) × (Fin order.val → ℕ)
def hardHBOrderSixShortProduct {order : Fin 4} (a : HardHBOrderSixShort order) : ℕ :=
  (∏ k : Fin (order.val+3), a.1 k) * (∏ k : Fin order.val, a.2 k)
def hardHBOrderSixCoefficient (j : ℕ) : ℂ :=
  (-1 : ℂ)^(j-1) * (Nat.choose 6 j : ℂ)
def hardHBOrderSixShortWeight (y : ℕ) {order : Fin 4} (a : HardHBOrderSixShort order) : ℂ :=
  hardHBOrderSixCoefficient (order.val+3) *
    ∏ k : Fin (order.val+3), if a.1 k ≤ y then (ArithmeticFunction.moebius (a.1 k) : ℂ) else 0
def HardHBOriginalLogBox.modulusPair (B : HardHBOriginalLogBox Tag Short) (t : Tag) :
    ℕ × ℕ :=
  (B.mark t, B.extra t * B.sieve t)
def HardHBOriginalLogBox.tailTags (B : HardHBOriginalLogBox Tag Short) (x : ℝ) :
    Finset Tag :=
  B.tags.filter (fun t => B.mark t ∈ H1Tail.tailPrimeBand x)
def HardHBOriginalLogBox.modulusPairs (B : HardHBOriginalLogBox Tag Short) (x : ℝ) :
    Finset (ℕ × ℕ) :=
  (B.tailTags x).image B.modulusPair
def HardHBOriginalLogBox.modulusCoefficient (B : HardHBOriginalLogBox Tag Short) (x : ℝ)
    (qr : ℕ × ℕ) : ℂ :=
  ∑ t ∈ (B.tailTags x).filter (fun t => B.modulusPair t = qr), B.sieveWeight t
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBLabelReturn -/
section
noncomputable section
open Finset
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators
namespace H1Tail.TypeIII
variable {Tag Short Family : Type*}
def hardHBCofactorDyadicIndex (s : ℕ) : ℕ := Nat.log 2 s
theorem hardHBCofactorDyadicIndex_mem {s : ℕ} (hs : 0 < s) :
    s ∈ Ico (2^hardHBCofactorDyadicIndex s) (2*2^hardHBCofactorDyadicIndex s) := by
  apply mem_Ico.mpr
  refine ⟨Nat.pow_log_le_self 2 hs.ne',?_⟩
  rw [← pow_succ']
  exact Nat.lt_pow_succ_log_self (by decide : 1 < (2 : ℕ)) s
abbrev HardHBOriginalMarkedSieveTag (k : ℕ) :=
  ℕ × List ℕ × (Fin k → ℕ) × ℕ
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPrimeWeightAudit -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open BombieriVinogradov.WeightedBombieriVinogradov BombieriVinogradov.PrimeCountingConversion
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
def hardHBPrimeDiscrepancy (w n : ℕ) : ℝ :=
  (if w ∣ n+2 then 1 else 0) - (if n.Coprime w then (w.totient : ℝ)⁻¹ else 0)
theorem hardHBPrimeDiscrepancy_eq_negTwo (w n : ℕ) :
    hardHBPrimeDiscrepancy w n =
      (if (n : ZMod w) = -2 then 1 else 0) -
        (if n.Coprime w then (w.totient : ℝ)⁻¹ else 0) := by
  have h : (n : ZMod w) = -2 ↔ w ∣ n+2 :=
    eq_comm.trans (H1Transfer.bfiResidue_iff_dvd w n)
  simp only [hardHBPrimeDiscrepancy,h]
def hardHBPrimeKernel (W : Finset (ℕ × ℕ)) (c : ℕ × ℕ → ℂ)
    (G : ℕ → ℕ → Prop) (n : ℕ) : ℂ :=
  ∑ qr ∈ W, if G n qr.1 then c qr*(hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℂ) else 0
theorem hardHBPrime_mem_shell_floor_iff {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y) {n : ℕ} :
    n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ↔ x < (n : ℝ) ∧ (n : ℝ) ≤ Y := by
  rw [mem_Ioc,Nat.floor_lt hx,Nat.le_floor_iff hY]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBSiftedReturn -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators
namespace H1Tail.TypeIII
variable {Tag Short : Type*}
def hardHBSiftedMarkGate (n q : ℕ) : Prop :=
  q^5 ≤ n^2 ∧ n < q^3
theorem hardHBSiftedMarkGate_eq_hardShell {x Y : ℝ} (hx : 0 ≤ x) (hY : 0 ≤ Y)
    (n q : ℕ) :
    n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊ ∧ hardHBSiftedMarkGate n q ↔ originalTypeIIIHardShell x Y n q := by
  rw [hardHBPrime_mem_shell_floor_iff hx hY]
  simp [hardHBSiftedMarkGate,originalTypeIIIHardShell,and_assoc]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBPrefixSplit -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped Classical BigOperators ArithmeticFunction ArithmeticFunction.Moebius ArithmeticFunction.zeta
namespace H1Tail.TypeIII
def hardHBOrderedFactors : ℕ → ℕ → Finset (List ℕ)
  | 0, n => if n = 1 then {[]} else ∅
  | j+1, n => n.divisorsAntidiagonal.biUnion
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1))
theorem mem_hardHBOrderedFactors_iff {j n : ℕ} {a : List ℕ} :
    a ∈ hardHBOrderedFactors j n ↔ n ≠ 0 ∧ a.length = j ∧ a.prod = n := by
  induction j generalizing n a with
  | zero =>
      cases a with
      | nil =>
          by_cases hn : n = 1
          · simp [hardHBOrderedFactors,hn]
          · have h₁ : (1 : ℕ) ≠ n := Ne.symm hn
            simp [hardHBOrderedFactors,hn,h₁]
      | cons a A =>
          by_cases hn : n = 1 <;> simp [hardHBOrderedFactors,hn]
  | succ j ih =>
      cases a with
      | nil => simp [hardHBOrderedFactors,mem_biUnion,mem_image]
      | cons a A =>
          constructor
          · intro ha
            rw [hardHBOrderedFactors] at ha
            obtain ⟨ab,hab,hmem⟩ := mem_biUnion.mp ha
            obtain ⟨l,hl,he⟩ := mem_image.mp hmem
            obtain ⟨ha',hl'⟩ := List.cons.inj he
            obtain ⟨hprod,hn⟩ := Nat.mem_divisorsAntidiagonal.mp hab
            obtain ⟨_,hlen,hp⟩ := ih.mp hl
            refine ⟨hn,by simpa only [List.length_cons,← hl'] using congrArg Nat.succ hlen,?_⟩
            simpa only [List.prod_cons,← ha',← hl',hp] using hprod
          · rintro ⟨hn,hlen,hprod⟩
            have haA : a*A.prod = n := hprod
            have hA : A.prod ≠ 0 := by
              intro hz
              apply hn
              simpa [hz] using haA.symm
            have hlen' : A.length = j := by simpa only [List.length_cons,Nat.succ.injEq] using hlen
            have hTail : A ∈ hardHBOrderedFactors j A.prod := ih.mpr ⟨hA,hlen',rfl⟩
            rw [hardHBOrderedFactors]
            exact mem_biUnion.mpr
              ⟨(a,A.prod),Nat.mem_divisorsAntidiagonal.mpr ⟨haA,hn⟩,
                mem_image.mpr ⟨A,hTail,rfl⟩⟩
def hardHBOrderedValue (fs : List (ArithmeticFunction ℝ)) (a : List ℕ) : ℝ :=
  (List.zipWith (fun f n => f n) fs a).prod
private theorem hardHBOrderedFactors_pairwiseDisjoint (j n : ℕ) :
    (↑n.divisorsAntidiagonal : Set (ℕ × ℕ)).PairwiseDisjoint
      (fun ab => (hardHBOrderedFactors j ab.2).image (List.cons ab.1)) := by
  intro ab hab cd hcd hne
  apply disjoint_left.mpr
  intro l hl hl'
  obtain ⟨v,hv,rfl⟩ := mem_image.mp hl
  obtain ⟨u,hu,he⟩ := mem_image.mp hl'
  obtain ⟨he₁,he₂⟩ := List.cons.inj he
  have hp₁ := (mem_hardHBOrderedFactors_iff.mp hv).2.2
  have hp₂ := (mem_hardHBOrderedFactors_iff.mp hu).2.2
  have hp₂' : v.prod = cd.2 := by simpa only [he₂] using hp₂
  exact hne (Prod.ext he₁.symm (hp₁.symm.trans hp₂'))
theorem hardHBOrderedConvolution_apply (fs : List (ArithmeticFunction ℝ)) (n : ℕ) :
    fs.prod n =
      ∑ a ∈ hardHBOrderedFactors fs.length n, hardHBOrderedValue fs a := by
  induction fs generalizing n with
  | nil =>
      by_cases hn : n = 1 <;> simp [List.prod_nil,hardHBOrderedFactors,hardHBOrderedValue,hn]
  | cons f fs ih =>
      rw [List.prod_cons,mul_apply,List.length_cons,hardHBOrderedFactors,
        sum_biUnion (hardHBOrderedFactors_pairwiseDisjoint fs.length n)]
      apply sum_congr rfl
      intro ab hab
      rw [ih ab.2,mul_sum,sum_image]
      · apply sum_congr rfl
        intro a ha
        rfl
      · intro a ha b hb he
        exact (List.cons.inj he).2
def hardHBOrderedFunctions (y : ℕ) (j : Fin 6) : List (ArithmeticFunction ℝ) :=
  List.replicate (j.val+1) (moebiusHead y) ++
    List.replicate j.val (ζ : ArithmeticFunction ℝ) ++ [ArithmeticFunction.log]
def hardHBOrderedSign (j : Fin 6) : ℝ :=
  (![6,-15,20,-15,6,-1] : Fin 6 → ℝ) j
def hardHBOrderedCoeff (y : ℕ) (j : Fin 6) (a : List ℕ) : ℝ :=
  hardHBOrderedSign j * hardHBOrderedValue (hardHBOrderedFunctions y j) a
def hardHBOrderedOrderSupport (n : ℕ) (j : Fin 6) : Finset (List ℕ) :=
  hardHBOrderedFactors (2*(j.val+1)) n
theorem hardHBOrderedFunctions_length (y : ℕ) (j : Fin 6) :
    (hardHBOrderedFunctions y j).length = 2*(j.val+1) := by
  simp only [hardHBOrderedFunctions,List.length_append,List.length_replicate,
    List.length_cons,List.length_nil]
  omega
structure HardHBTriageCuts where
  long : ℕ
  short : ℕ
  balanceLower : ℕ
  balanceUpper : ℕ
def hardHBTriageCuts (x a κ : ℝ) (n : ℕ) : HardHBTriageCuts :=
  ⟨⌊(n : ℝ)^(1-2*a)⌋₊,⌊x^κ⌋₊,⌈(n : ℝ)^a⌉₊,⌊(n : ℝ)^(1-a)⌋₊⟩
def hardHBFactorAt (l : List ℕ) (i : ℕ) : ℕ := l[i]!
def hardHBIndexedProduct (l : List ℕ) (I : Finset ℕ) : ℕ :=
  ∏ i ∈ I, hardHBFactorAt l i
theorem hardHBTriage_balanced_iff (x a κ : ℝ) (n v : ℕ) :
    ((hardHBTriageCuts x a κ n).balanceLower ≤ v ∧
      v ≤ (hardHBTriageCuts x a κ n).balanceUpper) ↔
    (n : ℝ)^a ≤ (v : ℝ) ∧ (v : ℝ) ≤ (n : ℝ)^(1-a) := by
  change (⌈(n : ℝ)^a⌉₊ ≤ v ∧ v ≤ ⌊(n : ℝ)^(1-a)⌋₊) ↔ _
  rw [Nat.ceil_le,Nat.le_floor_iff (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
def hardHBTypeIIBalancedSubsets (D : HardHBTriageCuts) (l : List ℕ) :
    Finset (Finset ℕ) :=
  (range l.length).powerset.filter (fun I =>
    D.balanceLower ≤ hardHBIndexedProduct l I ∧ hardHBIndexedProduct l I ≤ D.balanceUpper)
def hardHBTypeIDominant (D : HardHBTriageCuts) (l : List ℕ) : Prop :=
  ∃ i ∈ range l.length, D.balanceUpper < hardHBFactorAt l i
def hardHBSiftedPrefixPiece {Tag Short : Type*} (x Y : ℝ)
    (B : HardHBOriginalLogBox Tag Short) (select : ℕ → Fin 6 → List ℕ → Prop) : ℂ :=
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  ∑ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊, ∑ j : Fin 6,
    ∑ l ∈ (hardHBOrderedOrderSupport n j).filter (select n j),
      ((hardHBOrderedCoeff y j l*roughCoprimeWeight P n : ℝ) : ℂ) *
        hardHBPrimeKernel (B.modulusPairs x) (B.modulusCoefficient x) hardHBSiftedMarkGate n
theorem hardHBIndexedProduct_range (l : List ℕ) :
    hardHBIndexedProduct l (range l.length) = l.prod := by
  induction l with
  | nil => simp [hardHBIndexedProduct]
  | cons a l ih =>
      simp only [hardHBIndexedProduct,hardHBFactorAt] at ih ⊢
      rw [List.length_cons,prod_range_succ']
      simp only [List.getElem!_cons_succ,List.getElem!_cons_zero,List.prod_cons,ih,mul_comm]
theorem hardHBOrderedFactor_pos {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) {i : ℕ} (hi : i ∈ range l.length) :
    0 < hardHBFactorAt l i := by
  obtain ⟨hn,_,hp⟩ := mem_hardHBOrderedFactors_iff.mp hl
  have hd := dvd_prod_of_mem (hardHBFactorAt l) hi
  change hardHBFactorAt l i ∣ hardHBIndexedProduct l (range l.length) at hd
  rw [hardHBIndexedProduct_range,hp] at hd
  exact Nat.pos_of_dvd_of_pos hd (Nat.pos_of_ne_zero hn)
private theorem hardHBOrderedValue_replicate_zero (f : ArithmeticFunction ℝ)
    (F : List (ArithmeticFunction ℝ)) (i k : ℕ) (l : List ℕ)
    (hik : i < k) (hil : i < l.length) (hz : f (hardHBFactorAt l i) = 0) :
    hardHBOrderedValue (List.replicate k f ++ F) l = 0 := by
  induction i generalizing k l with
  | zero =>
      cases k with
      | zero => omega
      | succ k =>
          cases l with
          | nil => simp at hil
          | cons a l =>
              change f a * hardHBOrderedValue (List.replicate k f ++ F) l = 0
              have h : f a = 0 := by simpa [hardHBFactorAt] using hz
              rw [h,zero_mul]
  | succ i ih =>
      cases k with
      | zero => omega
      | succ k =>
          cases l with
          | nil => simp at hil
          | cons a l =>
              change f a * hardHBOrderedValue (List.replicate k f ++ F) l = 0
              rw [ih k l (by omega) (by simp only [List.length_cons] at hil; omega)
                (by simpa [hardHBFactorAt] using hz),mul_zero]
theorem hardHBOrderedCoeff_moebius_support {y : ℕ} {j : Fin 6} {l : List ℕ}
    (h : hardHBOrderedCoeff y j l ≠ 0) {i : ℕ} (hi : i < j.val+1)
    (hil : i < l.length) : hardHBFactorAt l i ≤ y := by
  by_contra! hn
  have h₀ : moebiusHead y (hardHBFactorAt l i) = 0 := by
    rw [moebiusHead,truncateLE_apply,if_neg (not_le_of_gt hn)]
  have hV : hardHBOrderedValue (hardHBOrderedFunctions y j) l = 0 := by
    unfold hardHBOrderedFunctions
    rw [List.append_assoc]
    exact hardHBOrderedValue_replicate_zero _ _ i _ _ hi hil h₀
  exact h (by simp [hardHBOrderedCoeff,hV])
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBTypeICoefficient -/
section
noncomputable section
open Finset ArithmeticFunction BombieriVinogradov.VaughanIdentity
open scoped ArithmeticFunction.zeta BigOperators
namespace H1Tail.TypeIII
theorem hardHBArithmeticProduct_norm_le
    (fs : List (ArithmeticFunction ℝ)) {m : ℕ} (hm : 0 < m)
    {L : ℝ} (hL : 0 ≤ L) (hfs : ∀ f ∈ fs, ∀ d : ℕ, d ∣ m → ‖f d‖ ≤ L) :
    ‖fs.prod m‖ ≤ (L * (m.divisors.card : ℝ))^fs.length := by
  induction fs generalizing m with
  | nil =>
      simp only [List.prod_nil, List.length_nil, pow_zero, ArithmeticFunction.one_apply]
      split_ifs <;> norm_num
  | cons f fs ih =>
      have hcard : m.divisorsAntidiagonal.card = m.divisors.card := by
        rw [← Nat.map_div_right_divisors, card_map]
      rw [List.prod_cons, ArithmeticFunction.mul_apply]
      refine (norm_sum_le _ _).trans ?_
      calc
        _ ≤ ∑ _v ∈ m.divisorsAntidiagonal, L * (L * (m.divisors.card : ℝ))^fs.length := by
          apply sum_le_sum
          intro v hv
          have hleft := (Nat.mem_divisors.mp (Nat.fst_mem_divisors_of_mem_antidiagonal hv)).1
          have hright := (Nat.mem_divisors.mp (Nat.snd_mem_divisors_of_mem_antidiagonal hv)).1
          have hr : 0 < v.2 := Nat.pos_of_dvd_of_pos hright hm
          have hsub : v.2.divisors ⊆ m.divisors := Nat.divisors_subset_of_dvd hm.ne' hright
          have hpow : (L * (v.2.divisors.card : ℝ))^fs.length ≤
              (L * (m.divisors.card : ℝ))^fs.length :=
            pow_le_pow_left₀ (by positivity)
              (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (card_le_card hsub)) hL) _
          have hbound := ih hr (fun g hg d hd => hfs g (List.mem_cons_of_mem _ hg) d (hd.trans hright))
          rw [norm_mul]
          exact mul_le_mul (hfs f List.mem_cons_self _ hleft) (hbound.trans hpow)
            (norm_nonneg _) hL
        _ = _ := by
          rw [sum_const, nsmul_eq_mul, hcard, List.length_cons, pow_succ]
          ring
theorem hardHBOrderedFunction_norm_le (y : ℕ) (j : Fin 6)
    {f : ArithmeticFunction ℝ} (hf : f ∈ hardHBOrderedFunctions y j)
    {X : ℝ} (hX : 1 ≤ X) {d : ℕ} (hd : 0 < d) (hdX : (d : ℝ) ≤ X) :
    ‖f d‖ ≤ 1 + Real.log X := by
  have hL : 1 ≤ 1 + Real.log X := by linarith [Real.log_nonneg hX]
  simp only [hardHBOrderedFunctions, List.mem_append, List.mem_replicate,
    List.mem_singleton, or_assoc] at hf
  rcases hf with ⟨_, rfl⟩ | ⟨_, rfl⟩ | rfl
  · apply le_trans _ hL
    rw [moebiusHead, truncateLE_apply]
    split_ifs
    · rw [ArithmeticFunction.intCoe_apply, Real.norm_eq_abs]
      exact_mod_cast (ArithmeticFunction.abs_moebius_le_one (n := d))
    · simp
  · simpa only [ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hd.ne',
      Nat.cast_one, norm_one] using hL
  · rw [ArithmeticFunction.log_apply, Real.norm_of_nonneg (Real.log_natCast_nonneg _)]
    linarith [Real.log_le_log (Nat.cast_pos.mpr hd) hdX]
theorem hardHBTypeI_freeFunction (y : ℕ) (j : Fin 6) {i : ℕ}
    (hi : i < 2*(j.val+1)) (hfree : j.val+1 ≤ i) :
    let fs := hardHBOrderedFunctions y j
    let L := fs[i]'(by simpa only [fs, hardHBOrderedFunctions_length] using hi)
    L = (ζ : ArithmeticFunction ℝ) ∨ L = ArithmeticFunction.log := by
  simp only [hardHBOrderedFunctions, List.append_assoc]
  have hm : (List.replicate (j.val+1) (moebiusHead y)).length ≤ i := by
    simpa only [List.length_replicate] using hfree
  simp only [List.getElem_append_right hm, List.length_replicate]
  by_cases h : i-(j.val+1) < j.val
  · left
    have hz : i-(j.val+1) < (List.replicate j.val (ζ : ArithmeticFunction ℝ)).length := by
      simpa only [List.length_replicate] using h
    rw [List.getElem_append_left hz, List.getElem_replicate]
  · right
    have hz : (List.replicate j.val (ζ : ArithmeticFunction ℝ)).length ≤ i-(j.val+1) := by
      simpa only [List.length_replicate] using Nat.le_of_not_lt h
    rw [List.getElem_append_right hz]
    simp only [List.length_replicate]
    have he : i-(j.val+1)-j.val = 0 := by omega
    simp [he]
theorem hardHBTypeI_shortCoefficient_norm_le {x : ℝ} (hx : 1 ≤ x)
    (P : ℕ) (j : Fin 6) {i : ℕ} (hi : i < 2*(j.val+1))
    {m : ℕ} (hm : 0 < m) (hmX : (m : ℝ) ≤ 2*x) :
    let fs := hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j
    ‖hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
        roughCoprimeWeight P m‖ ≤ 20*((1+Real.log (2*x))*(m.divisors.card : ℝ))^11 := by
  dsimp only
  let fs := hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j
  let gs := fs.take i ++ fs.drop (i+1)
  let L := 1+Real.log (2*x)
  have hX : 1 ≤ 2*x := by linarith
  have hL : 1 ≤ L := by dsimp only [L]; linarith [Real.log_nonneg hX]
  have hcard : 1 ≤ (m.divisors.card : ℝ) := by
    exact_mod_cast card_pos.mpr ⟨1, Nat.mem_divisors.mpr ⟨one_dvd _, hm.ne'⟩⟩
  have hbase : 1 ≤ L*(m.divisors.card : ℝ) := one_le_mul_of_one_le_of_one_le hL hcard
  have hlen : gs.length ≤ 11 := by
    simp only [gs, List.length_append, List.length_take, List.length_drop,
      fs, hardHBOrderedFunctions_length]
    have hj := j.isLt
    omega
  have hprod : ‖gs.prod m‖ ≤ (L*(m.divisors.card : ℝ))^11 := by
    refine (hardHBArithmeticProduct_norm_le gs hm (zero_le_one.trans hL) ?_).trans
      (pow_le_pow_right₀ hbase hlen)
    intro f hf d hd
    have hf' : f ∈ fs := by
      rcases List.mem_append.mp hf with ht | hd'
      · exact List.mem_of_mem_take ht
      · exact List.mem_of_mem_drop hd'
    have hd₀ := Nat.pos_of_dvd_of_pos hd hm
    exact hardHBOrderedFunction_norm_le _ j hf' hX hd₀
      ((Nat.cast_le.mpr (Nat.le_of_dvd hm hd)).trans hmX)
  have hsign : ‖hardHBOrderedSign j‖ ≤ 20 := by
    fin_cases j <;> norm_num [hardHBOrderedSign, Real.norm_eq_abs]
  have hrough : ‖roughCoprimeWeight P m‖ ≤ 1 := by
    unfold roughCoprimeWeight
    split_ifs <;> norm_num
  change ‖hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
      roughCoprimeWeight P m‖ ≤ _
  rw [← List.prod_append, norm_mul, norm_mul]
  simpa only [mul_one] using mul_le_mul
    (mul_le_mul hsign hprod (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 20)) hrough
    (norm_nonneg _) (by positivity)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBWuGridBridge -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBWuInteriorMark (x : ℝ) (q : ℕ) : Prop :=
  (q : ℝ)^5 ≤ x^2 ∧ 2*x < (q : ℝ)^3
end H1Tail.TypeIII
end
end
/- H1BTypeIIIWuDyadicLabels -/
section
noncomputable section
open Filter
namespace H1Tail.TypeIII
def wuMarkExponent (x : ℝ) (q : ℕ) : ℝ := Real.log (q : ℝ) / Real.log x
def wuCofactorExponent (σ t : ℝ) : ℝ := (2-4*t)/3-σ
def wuTailBoxExponent (x : ℝ) (Q : ℕ) : ℝ :=
  min (2/5) (max (1/3) (wuMarkExponent x Q))
theorem wuTailBoxExponent_mem (x : ℝ) (Q : ℕ) :
    1/3 ≤ wuTailBoxExponent x Q ∧ wuTailBoxExponent x Q ≤ 2/5 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩
private theorem wu_rpow_log_ratio {x y : ℝ} (hx : 1 < x) (hy : 0 < y) :
    x^(Real.log y/Real.log x) = y := by
  rw [Real.rpow_def_of_pos (zero_lt_one.trans hx),
    show Real.log x*(Real.log y/Real.log x) = Real.log y by
      field_simp [(Real.log_pos hx).ne'], Real.exp_log hy]
theorem wuTailMark_scale_of_band {x : ℝ} {q : ℕ} (hx : 1 < x)
    (hlo : x ≤ (q : ℝ)^3) (hhi : (q : ℝ)^5 ≤ (2*x)^2) :
    x^(1/3 : ℝ) ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^(2/5 : ℝ) := by
  have hx₀ : 0 ≤ x := zero_le_one.trans hx.le
  have hq₀ : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  constructor
  · calc
      x^(1/3 : ℝ) ≤ ((q : ℝ)^3)^(1/3 : ℝ) :=
        Real.rpow_le_rpow hx₀ hlo (by norm_num)
      _ = q := by rw [← Real.rpow_natCast_mul hq₀ 3]; norm_num
  · calc
      (q : ℝ) = ((q : ℝ)^5)^(1/5 : ℝ) := by
        rw [← Real.rpow_natCast_mul hq₀ 5]; norm_num
      _ ≤ ((2*x)^2)^(1/5 : ℝ) :=
        Real.rpow_le_rpow (pow_nonneg hq₀ _) hhi (by norm_num)
      _ = (2*x)^(2/5 : ℝ) := by
        rw [← Real.rpow_natCast_mul (mul_nonneg (by norm_num) hx₀) 2]; norm_num
      _ = 2^(2/5 : ℝ)*x^(2/5 : ℝ) := Real.mul_rpow (by norm_num) hx₀
      _ ≤ 2*x^(2/5 : ℝ) := by
        apply mul_le_mul_of_nonneg_right _ (Real.rpow_nonneg hx₀ _)
        simpa only [Real.rpow_one] using
          (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2)
            (by norm_num : (2/5 : ℝ) ≤ 1))
theorem wuTailBoxExponent_mark {x : ℝ} {Q q : ℕ} (hx : 1 < x)
    (hQq : Q < q) (hqQ : q ≤ 2*Q) (hlo : x^(1/3 : ℝ) ≤ (q : ℝ))
    (hhi : (q : ℝ) ≤ 2*x^(2/5 : ℝ)) :
    let t := wuTailBoxExponent x Q
    x^t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧ t ≤ wuMarkExponent x q ∧
      wuMarkExponent x q ≤ t+Real.log 2/Real.log x := by
  let t := wuTailBoxExponent x Q
  change x^t ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧ t ≤ wuMarkExponent x q ∧
    wuMarkExponent x q ≤ t+Real.log 2/Real.log x
  have hQ : 0 < Q := by omega
  have hq : 0 < q := hQ.trans hQq
  have hXQ : x^(wuMarkExponent x Q) = (Q : ℝ) :=
    wu_rpow_log_ratio hx (Nat.cast_pos.mpr hQ)
  have hXq : x^(wuMarkExponent x q) = (q : ℝ) :=
    wu_rpow_log_ratio hx (Nat.cast_pos.mpr hq)
  have hX2 : x^(Real.log 2/Real.log x) = 2 := wu_rpow_log_ratio hx (by norm_num)
  have hLower : x^t ≤ (q : ℝ) := by
    have h₁ : (1/3 : ℝ) ≤ wuMarkExponent x q := by
      apply (Real.rpow_le_rpow_left_iff hx).mp
      rwa [hXq]
    have h₂ : wuMarkExponent x Q ≤ wuMarkExponent x q := by
      apply (Real.rpow_le_rpow_left_iff hx).mp
      rw [hXQ, hXq]
      exact_mod_cast hQq.le
    rw [← hXq]
    exact Real.rpow_le_rpow_of_exponent_le hx.le
      ((min_le_right _ _).trans (max_le h₁ h₂))
  have hUpper : (q : ℝ) ≤ 2*x^t := by
    by_cases hcap : max (1/3 : ℝ) (wuMarkExponent x Q) ≤ 2/5
    · dsimp only [t, wuTailBoxExponent]
      rw [min_eq_right hcap]
      have hs : (Q : ℝ) ≤ x^(max (1/3 : ℝ) (wuMarkExponent x Q)) := by
        rw [← hXQ]
        exact Real.rpow_le_rpow_of_exponent_le hx.le (le_max_right _ _)
      exact (show (q : ℝ) ≤ 2*(Q : ℝ) by exact_mod_cast hqQ).trans
        (mul_le_mul_of_nonneg_left hs (by norm_num))
    · dsimp only [t, wuTailBoxExponent]
      rwa [min_eq_left (le_of_lt (lt_of_not_ge hcap))]
  refine ⟨hLower, hUpper, ?_, ?_⟩
  · apply (Real.rpow_le_rpow_left_iff hx).mp
    rwa [hXq]
  · apply (Real.rpow_le_rpow_left_iff hx).mp
    rw [hXq, Real.rpow_add (zero_lt_one.trans hx), hX2, mul_comm]
    exact hUpper
theorem wuTailBoxExponent_label {x σ κ : ℝ} {Q q u : ℕ}
    (hx : 1 < x) (hκ : κ ≤ σ) (hQq : Q < q) (hqQ : q ≤ 2*Q)
    (hq₁ : x ≤ (q : ℝ)^3) (hq₂ : (q : ℝ)^5 ≤ (2*x)^2)
    (hu : (u : ℝ) ≤ x^(wuCofactorExponent σ (wuMarkExponent x q))) :
    let t := wuTailBoxExponent x Q
    x^t/2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧
      ((q*u : ℕ) : ℝ) ≤ x^(t+wuCofactorExponent κ t) := by
  let t := wuTailBoxExponent x Q
  let tq := wuMarkExponent x q
  obtain ⟨hlo, hhi⟩ := wuTailMark_scale_of_band hx hq₁ hq₂
  obtain ⟨hmark₁, hmark₂, hmark₃, _⟩ := wuTailBoxExponent_mark hx hQq hqQ hlo hhi
  have hx₀ : 0 < x := zero_lt_one.trans hx
  have hXq : x^tq = (q : ℝ) := wu_rpow_log_ratio hx (Nat.cast_pos.mpr (by omega))
  have hmark' : t ≤ tq := hmark₃
  change x^t/2 ≤ (q : ℝ) ∧ (q : ℝ) ≤ 2*x^t ∧
    ((q*u : ℕ) : ℝ) ≤ x^(t+wuCofactorExponent κ t)
  refine ⟨(half_le_self (Real.rpow_nonneg hx₀.le _)).trans hmark₁, hmark₂, ?_⟩
  calc
    ((q*u : ℕ) : ℝ) = (q : ℝ)*(u : ℝ) := Nat.cast_mul _ _
    _ ≤ (q : ℝ)*x^(wuCofactorExponent σ tq) :=
      mul_le_mul_of_nonneg_left hu (Nat.cast_nonneg q)
    _ = x^(tq+wuCofactorExponent σ tq) := by rw [← hXq, Real.rpow_add hx₀]
    _ ≤ x^(t+wuCofactorExponent κ t) := by
      apply Real.rpow_le_rpow_of_exponent_le hx.le
      unfold wuCofactorExponent
      linarith
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBWuDyadicReturn -/
section
noncomputable section
open Finset Filter H1ShellCounts TwinH2 TwinH2.Iwaniec H1Transfer
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBWuFirstDyadicIndex (q : ℕ) : ℕ := Nat.log 2 (q-1)
theorem hardHBWuFirstDyadicIndex_mem {q : ℕ} (hq : 2 ≤ q) :
    q ∈ Ioc (2^hardHBWuFirstDyadicIndex q) (2*2^hardHBWuFirstDyadicIndex q) := by
  obtain ⟨hl,hu⟩ := mem_Ico.mp (hardHBCofactorDyadicIndex_mem
    (s := q-1) (by omega : 0 < q-1))
  change 2^hardHBWuFirstDyadicIndex q ≤ q-1 at hl
  change q-1 < 2*2^hardHBWuFirstDyadicIndex q at hu
  exact mem_Ioc.mpr ⟨by omega,by omega⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBOrderedPrefixReturn -/
section
noncomputable section
open Finset Filter
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBOrderShortCoordinates (x κ : ℝ) (o : Fin 4) : Finset (HardHBOrderSixShort o) :=
  (Fintype.piFinset (fun _ : Fin (o.val+3) => Icc 1 ⌊x^κ⌋₊)) ×ˢ
    (Fintype.piFinset (fun _ : Fin o.val => Icc 1 ⌊x^κ⌋₊))
end H1Tail.TypeIII
end
end
/- H1ATypeI -/
section
open Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
namespace H1Head
noncomputable section
def typeIClassDefect (q r n : ℕ) : ℝ :=
  (if n % q = r % q then 1 else 0) -
    (if n.Coprime q then (1 : ℝ) / q.totient else 0)
private theorem typeIClassDefect_periodic (q r : ℕ) :
    Function.Periodic (typeIClassDefect q r) q := by
  intro n
  simp only [typeIClassDefect, Nat.add_mod_right, Nat.Coprime, Nat.gcd_add_self_left]
private theorem classIndicator_period {q : ℕ} (hq : 0 < q) (r : ℕ) :
    (∑ n ∈ Ioc 0 q, if n % q = r % q then (1 : ℝ) else 0) = 1 := by
  classical
  let a := if r % q = 0 then q else r % q
  have ha : a ∈ Ioc 0 q := by
    have hmod := Nat.mod_lt r hq
    by_cases hr : r % q = 0
    · simp [a, hr, hq]
    · exact mem_Ioc.mpr ⟨by simpa [a, hr] using Nat.pos_of_ne_zero hr,
        by simpa [a, hr] using hmod.le⟩
  have hm : a % q = r % q := by
    by_cases hr : r % q = 0 <;> simp [a, hr]
  have hf : ((Ioc 0 q).filter (fun n => n % q = r % q)) = {a} := by
    ext n
    simp only [mem_filter, mem_singleton]
    refine ⟨fun hn => ?_, fun h => h ▸ ⟨ha, hm⟩⟩
    obtain ⟨hn0,hnq⟩ := mem_Ioc.mp hn.1
    have heq := hn.2
    by_cases hn : n = q
    · subst n
      have hr : r % q = 0 := by simpa using heq.symm
      simp [a, hr]
    · have hnq' : n < q := lt_of_le_of_ne hnq hn
      rw [Nat.mod_eq_of_lt hnq'] at heq
      have hr : r % q ≠ 0 := by omega
      simpa [a, hr] using heq
  rw [← sum_filter, hf, sum_singleton]
private theorem unitIndicator_prefix (q N : ℕ) :
    (∑ n ∈ Ioc 0 N, if n.Coprime q then (1 : ℝ) / q.totient else 0) =
      coprimePrefix N q / q.totient := by
  rw [coprimePrefix, sum_div]
  exact sum_congr rfl (fun n _ => by
    split_ifs with hn <;> simp [one_div])
private theorem prefix_eq_sum_range (f : ℕ → ℝ) (N : ℕ) :
    (∑ n ∈ Ioc 0 N, f n) = ∑ i ∈ range N, f (1+i) := by
  have he : Ioc 0 N = Ico 1 (1+N) := by
    ext n
    simp only [mem_Ioc, mem_Ico]
    omega
  simp [he, sum_Ico_eq_sum_range, Nat.add_comm]
private theorem abs_typeIDefect_prefix_le {q : ℕ} (hq : 0 < q) (r N : ℕ) :
    |∑ n ∈ Ioc 0 N, typeIClassDefect q r n| ≤ 1 := by
  classical
  let f : ℕ → ℝ := fun n => typeIClassDefect q r (1+n)
  have hp (n : ℕ) : f (n+q) = f n := by
    dsimp [f]
    rw [← Nat.add_assoc, typeIClassDefect_periodic q r (1+n)]
  have hqφ : (q.totient : ℝ) ≠ 0 := by exact_mod_cast (Nat.totient_pos.mpr hq).ne'
  have hzero : ∑ i ∈ range q, f i = 0 := by
    rw [show (∑ i ∈ range q, f i) = ∑ n ∈ Ioc 0 q, typeIClassDefect q r n from
      (prefix_eq_sum_range (typeIClassDefect q r) q).symm]
    unfold typeIClassDefect
    rw [sum_sub_distrib, classIndicator_period hq, unitIndicator_prefix,
      coprimePrefix_period, div_self hqφ, sub_self]
  have hper (d i : ℕ) : f (d*q+i) = f i := by
    induction d with
    | zero => simp
    | succ d ih =>
      rw [Nat.succ_mul, Nat.add_right_comm, hp, ih]
  have hblocks (d : ℕ) : ∑ i ∈ range (d*q), f i = 0 := by
    induction d with
    | zero => simp
    | succ d ih => simp only [Nat.succ_mul, sum_range_add, ih, hper, hzero, zero_add]
  have hsplit : N / q * q + N % q = N := by
    rw [Nat.mul_comm, Nat.div_add_mod]
  rw [prefix_eq_sum_range]
  change |∑ i ∈ range N, f i| ≤ _
  conv_lhs => rw [← hsplit, sum_range_add, hblocks, zero_add]
  simp_rw [hper]
  change |∑ i ∈ range (N % q), typeIClassDefect q r (1+i)| ≤ _
  rw [← prefix_eq_sum_range]
  unfold typeIClassDefect
  rw [sum_sub_distrib, unitIndicator_prefix]
  have hsub : Ioc 0 (N % q) ⊆ Ioc 0 q :=
    Ioc_subset_Ioc_right (Nat.mod_lt N hq).le
  have hclassle : (∑ n ∈ Ioc 0 (N % q), if n % q = r % q then (1 : ℝ) else 0) ≤ 1 := by
    calc
      _ ≤ ∑ n ∈ Ioc 0 q, if n % q = r % q then (1 : ℝ) else 0 :=
        sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by split_ifs <;> norm_num)
      _ = 1 := classIndicator_period hq r
  have hcop0 : 0 ≤ coprimePrefix (N % q) q := by
    exact sum_nonneg (fun n _ => by split_ifs <;> norm_num)
  have hcopq : coprimePrefix (N % q) q ≤ (q.totient : ℝ) := by
    rw [← coprimePrefix_period q]
    exact sum_le_sum_of_subset_of_nonneg hsub (fun n _ _ => by split_ifs <;> norm_num)
  have hclass0 : (0 : ℝ) ≤ ∑ n ∈ Ioc 0 (N % q), if n % q = r % q then 1 else 0 :=
    sum_nonneg (fun n _ => by split_ifs <;> norm_num)
  have hφ : 0 < (q.totient : ℝ) := by exact_mod_cast Nat.totient_pos.mpr hq
  have hu0 : 0 ≤ coprimePrefix (N % q) q / (q.totient : ℝ) := div_nonneg hcop0 hφ.le
  have hu1 : coprimePrefix (N % q) q / (q.totient : ℝ) ≤ 1 := (div_le_one hφ).2 hcopq
  apply abs_le.mpr
  constructor <;> linarith only [hclass0,hclassle,hu0,hu1]
theorem abs_typeIClassDefect_interval_le {q : ℕ} (hq : 0 < q) (r A B : ℕ) :
    |∑ n ∈ Ioc A B, typeIClassDefect q r n| ≤ 2 := by
  by_cases hAB : A ≤ B
  · have hsub : Ioc 0 A ⊆ Ioc 0 B := Ioc_subset_Ioc_right hAB
    have he : Ioc 0 B \ Ioc 0 A = Ioc A B := by
      ext n
      simp only [mem_sdiff, mem_Ioc]
      omega
    rw [← he, sum_sdiff_eq_sub hsub]
    have h := add_le_add (abs_typeIDefect_prefix_le hq r B) (abs_typeIDefect_prefix_le hq r A)
    exact (abs_sub _ _).trans (by convert h using 1 <;> norm_num)
  · have he : Ioc A B = ∅ := Ioc_eq_empty_of_le (by omega)
    simp [he]
theorem abs_typeIClassDefect_mul_interval_le {q r m : ℕ} (hq : 0 < q)
    (hr : r.Coprime q) (A B : ℕ) :
    |∑ n ∈ Ioc A B, typeIClassDefect q r (m*n)| ≤ 2 := by
  classical
  by_cases hm : m.Coprime q
  · letI : NeZero q := ⟨hq.ne'⟩
    let u : (ZMod q)ˣ := ZMod.unitOfCoprime m hm
    let v : ZMod q := (↑u⁻¹ : ZMod q) * (r : ZMod q)
    have hu : (u : ZMod q) = (m : ZMod q) := ZMod.coe_unitOfCoprime m hm
    have hres (n : ℕ) : (m*n) % q = r % q ↔ n % q = v.val % q := by
      rw [← ZMod.natCast_eq_natCast_iff', ← ZMod.natCast_eq_natCast_iff',
        Nat.cast_mul, ZMod.natCast_zmod_val, ← hu]
      constructor
      · intro h
        have hk := congrArg (fun y : ZMod q => (↑u⁻¹ : ZMod q) * y) h
        simpa only [← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one,
          one_mul, v] using hk
      · intro h
        rw [h]
        dsimp only [v]
        rw [← mul_assoc, ← Units.val_mul, mul_inv_cancel, Units.val_one, one_mul]
    have he (n : ℕ) : typeIClassDefect q r (m*n) = typeIClassDefect q v.val n := by
      have hcop : (m*n).Coprime q ↔ n.Coprime q :=
        ⟨fun h => (Nat.coprime_mul_iff_left.mp h).2,
          fun h => Nat.coprime_mul_iff_left.mpr ⟨hm,h⟩⟩
      simp only [typeIClassDefect,hres n,hcop]
    simp_rw [he]
    exact abs_typeIClassDefect_interval_le hq v.val A B
  · have hzero (n : ℕ) : typeIClassDefect q r (m*n) = 0 := by
      have hcop : ¬ (m*n).Coprime q := by
        rw [Nat.coprime_mul_iff_left]
        exact fun h => hm h.1
      have hres : (m*n) % q ≠ r % q := by
        intro he
        apply hcop
        change (m*n).gcd q = 1
        calc
          _ = q.gcd (m*n) := Nat.gcd_comm _ _
          _ = ((m*n)%q).gcd q := Nat.gcd_rec _ _
          _ = (r%q).gcd q := by rw [he]
          _ = q.gcd r := (Nat.gcd_rec _ _).symm
          _ = r.gcd q := Nat.gcd_comm _ _
          _ = 1 := hr
      simp [typeIClassDefect, hcop, hres]
    simp_rw [hzero]
    simp
end
end H1Head
end
/- H1BTypeIIIHardHBTypeIReturn -/
section
noncomputable section
open Finset
open Filter
open scoped Classical BigOperators Topology
namespace H1Tail.TypeIII
def hardHBTypeIShortProduct (l : List ℕ) (i : ℕ) : ℕ :=
  hardHBIndexedProduct l ((range l.length).erase i)
theorem hardHBTypeIShortProduct_mul {n i : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hi : i ∈ range l.length) :
    hardHBTypeIShortProduct l i * hardHBFactorAt l i = n := by
  have h := prod_erase_mul (range l.length) (hardHBFactorAt l) hi
  exact h.trans ((hardHBIndexedProduct_range l).trans (mem_hardHBOrderedFactors_iff.mp hl).2.2)
theorem hardHBTypeIDominantSlot_iff_short_lt {x a κ : ℝ} {n i : ℕ} {j : Fin 6}
    {l : List ℕ} (hl : l ∈ hardHBOrderedOrderSupport n j) (hi : i ∈ range l.length) :
    (hardHBTriageCuts x a κ n).balanceUpper < hardHBFactorAt l i ↔
      (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a := by
  have hn : 0 < (n : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero (mem_hardHBOrderedFactors_iff.mp hl).1)
  have hv : 0 < (hardHBFactorAt l i : ℝ) := Nat.cast_pos.mpr (hardHBOrderedFactor_pos hl hi)
  have hProd : (hardHBTypeIShortProduct l i : ℝ)*(hardHBFactorAt l i : ℝ) = n := by
    exact_mod_cast hardHBTypeIShortProduct_mul hl hi
  have hPow : 0 < (n : ℝ)^a := Real.rpow_pos_of_pos hn _
  have hUpper : (n : ℝ)^(1-a) = (n : ℝ)/(n : ℝ)^a := by
    apply (eq_div_iff hPow.ne').mpr
    rw [← Real.rpow_add hn,show 1-a+a = (1 : ℝ) by ring,Real.rpow_one]
  change ⌊(n : ℝ)^(1-a)⌋₊ < hardHBFactorAt l i ↔ _
  rw [Nat.floor_lt (Real.rpow_nonneg hn.le _),hUpper,div_lt_iff₀ hPow]
  calc
    _ ↔ (hardHBTypeIShortProduct l i : ℝ)*(hardHBFactorAt l i : ℝ) <
        (n : ℝ)^a*(hardHBFactorAt l i : ℝ) := by rw [hProd,mul_comm ((n : ℝ)^a)]
    _ ↔ _ := mul_lt_mul_iff_left₀ hv
private theorem hardHBTypeI_factor_le_short_of_ne {n i u : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hi : i ∈ range l.length)
    (hu : u ∈ range l.length) (hne : u ≠ i) :
    hardHBFactorAt l u ≤ hardHBTypeIShortProduct l i := by
  have hProd := hardHBTypeIShortProduct_mul hl hi
  have hm : 0 < hardHBTypeIShortProduct l i :=
    Nat.pos_of_dvd_of_pos ⟨_,hProd.symm⟩ (Nat.pos_of_ne_zero (mem_hardHBOrderedFactors_iff.mp hl).1)
  exact Nat.le_of_dvd hm (dvd_prod_of_mem (hardHBFactorAt l) (mem_erase.mpr ⟨hne,hu⟩))
theorem hardHBTypeI_noBalanced_of_slot {x a κ : ℝ} {n i : ℕ} {j : Fin 6} {l : List ℕ}
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hi : i ∈ range l.length)
    (hDom : (hardHBTriageCuts x a κ n).balanceUpper < hardHBFactorAt l i) :
    ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty := by
  let m := hardHBTypeIShortProduct l i
  have hProd := hardHBTypeIShortProduct_mul hl hi
  have hn : 0 < n := Nat.pos_of_ne_zero (mem_hardHBOrderedFactors_iff.mp hl).1
  have hm : 0 < m := Nat.pos_of_dvd_of_pos ⟨_,hProd.symm⟩ hn
  have hSmall : (m : ℝ) < (n : ℝ)^a :=
    (hardHBTypeIDominantSlot_iff_short_lt hl hi).mp hDom
  have hLarge : (n : ℝ)^(1-a) < (hardHBFactorAt l i : ℝ) :=
    (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg n) _)).mp hDom
  rintro ⟨T,hT⟩
  have hT' := mem_filter.mp hT
  have hS := mem_powerset.mp hT'.1
  have hB := (hardHBTriage_balanced_iff x a κ n _).mp hT'.2
  by_cases hIn : i ∈ T
  · have hv : hardHBFactorAt l i ∣ hardHBIndexedProduct l T :=
      dvd_prod_of_mem (hardHBFactorAt l) hIn
    have hPos : 0 < hardHBIndexedProduct l T :=
      prod_pos (fun v hv => hardHBOrderedFactor_pos hl (hS hv))
    exact (not_le_of_gt (hLarge.trans_le (Nat.cast_le.mpr (Nat.le_of_dvd hPos hv)))) hB.2
  · have hSub : T ⊆ (range l.length).erase i :=
      fun v hv => mem_erase.mpr ⟨fun he => hIn (he ▸ hv),hS hv⟩
    have hDvd : hardHBIndexedProduct l T ∣ m :=
      prod_dvd_prod_of_subset _ _ (hardHBFactorAt l) hSub
    exact (not_le_of_gt ((Nat.cast_le.mpr (Nat.le_of_dvd hm hDvd)).trans_lt hSmall)) hB.1
theorem hardHBTypeIDominantSlot_free {x a κ : ℝ} {n i : ℕ} {j : Fin 6} {l : List ℕ}
    (hx : 32 ≤ x) (hxn : x < (n : ℝ)) (ha : a ≤ 2/5)
    (hl : l ∈ hardHBOrderedOrderSupport n j) (hi : i ∈ range l.length)
    (hDom : (hardHBTriageCuts x a κ n).balanceUpper < hardHBFactorAt l i)
    (hCoeff : hardHBOrderedCoeff ⌊(2*x)^(1/6 : ℝ)⌋₊ j l ≠ 0) :
    j.val+1 ≤ i := by
  by_contra! hif
  have hx₀ : 0 ≤ x := by linarith
  have hn₁ : (1 : ℝ) ≤ n := by linarith
  have h2x : 2*x ≤ x^2 := by nlinarith [mul_nonneg hx₀ (show 0 ≤ x-2 by linarith)]
  have hY : (2*x)^(1/6 : ℝ) ≤ (n : ℝ)^(1-a) := calc
    _ ≤ (x^2)^(1/6 : ℝ) := Real.rpow_le_rpow (by positivity) h2x (by norm_num)
    _ = x^(1/3 : ℝ) := by
      rw [← Real.rpow_natCast,← Real.rpow_mul hx₀]
      norm_num
    _ ≤ (n : ℝ)^(1/3 : ℝ) := Real.rpow_le_rpow hx₀ hxn.le (by norm_num)
    _ ≤ _ := Real.rpow_le_rpow_of_exponent_le hn₁ (by linarith)
  have hCut := hardHBOrderedCoeff_moebius_support hCoeff hif (mem_range.mp hi)
  exact (not_lt_of_ge (hCut.trans (Nat.floor_mono hY))) hDom
theorem hardHBTypeI_priority_iff_unique_free {x a κ : ℝ} {n : ℕ} {j : Fin 6} {l : List ℕ}
    (hx : 32 ≤ x) (hxn : x < (n : ℝ)) (ha : a ≤ 2/5)
    (hl : l ∈ hardHBOrderedOrderSupport n j)
    (hCoeff : hardHBOrderedCoeff ⌊(2*x)^(1/6 : ℝ)⌋₊ j l ≠ 0) :
    let D := hardHBTriageCuts x a κ n
    (¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ hardHBTypeIDominant D l) ↔
      ∃! i, i ∈ range l.length ∧ j.val+1 ≤ i ∧ (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a := by
  let D := hardHBTriageCuts x a κ n
  constructor
  · rintro ⟨_,i,hi,hDom⟩
    refine ⟨i,⟨hi,hardHBTypeIDominantSlot_free hx hxn ha hl hi hDom hCoeff,
      (hardHBTypeIDominantSlot_iff_short_lt hl hi).mp hDom⟩,?_⟩
    rintro u ⟨hu,_,hSmall⟩
    by_contra hne
    have hOther := (hardHBTypeIDominantSlot_iff_short_lt (x := x) (a := a) (κ := κ) hl hu).mpr hSmall
    have hOther' := (Nat.floor_lt (Real.rpow_nonneg (Nat.cast_nonneg n) _)).mp hOther
    have hLess : (hardHBFactorAt l u : ℝ) < (n : ℝ)^a :=
      (Nat.cast_le.mpr (hardHBTypeI_factor_le_short_of_ne hl hi hu hne)).trans_lt
        ((hardHBTypeIDominantSlot_iff_short_lt hl hi).mp hDom)
    have hPower : (n : ℝ)^a ≤ (n : ℝ)^(1-a) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by linarith)
    exact (not_lt_of_ge (hLess.le.trans hPower)) hOther'
  · rintro ⟨i,⟨hi,_,hSmall⟩,_⟩
    have hDom := (hardHBTypeIDominantSlot_iff_short_lt (x := x) (a := a) (κ := κ) hl hi).mpr hSmall
    exact ⟨hardHBTypeI_noBalanced_of_slot hl hi hDom,⟨i,hi,hDom⟩⟩
def hardHBTypeIAxisDomain (x Y a : ℝ) (q m e : ℕ) : Finset ℕ :=
  (Icc 1 ⌊2*x⌋₊).filter (fun k =>
    let n := m*(e*k)
    originalTypeIIIHardShell x Y n q ∧ (m : ℝ) < (n : ℝ)^a)
theorem hardHBTypeIAxisDomain_isInterval {x Y a : ℝ} (ha : 0 ≤ a)
    (q m e : ℕ) :
    ∃ A B : ℕ, B ≤ ⌊2*x⌋₊ ∧ hardHBTypeIAxisDomain x Y a q m e = Ioc A B := by
  let S := hardHBTypeIAxisDomain x Y a q m e
  have hConv (k u v : ℕ) (hu : u ∈ S) (hv : v ∈ S) (huk : u ≤ k) (hkv : k ≤ v) : k ∈ S := by
    obtain ⟨huI,huS,huD⟩ := mem_filter.mp hu
    obtain ⟨hvI,hvS,_⟩ := mem_filter.mp hv
    have hU := Nat.mul_le_mul_left m (Nat.mul_le_mul_left e huk)
    have hV := Nat.mul_le_mul_left m (Nat.mul_le_mul_left e hkv)
    have hUR : ((m*(e*u) : ℕ) : ℝ) ≤ (m*(e*k) : ℕ) := Nat.cast_le.mpr hU
    have hVR : ((m*(e*k) : ℕ) : ℝ) ≤ (m*(e*v) : ℕ) := Nat.cast_le.mpr hV
    have hSq := Nat.pow_le_pow_left hU 2
    exact mem_filter.mpr ⟨mem_Icc.mpr ⟨(mem_Icc.mp huI).1.trans huk,hkv.trans (mem_Icc.mp hvI).2⟩,
      ⟨huS.1.trans_le hUR,hVR.trans hvS.2.1,huS.2.2.1.trans hSq,hV.trans_lt hvS.2.2.2⟩,
      huD.trans_le (Real.rpow_le_rpow (Nat.cast_nonneg _) hUR ha)⟩
  by_cases hS : S.Nonempty
  · let A := S.min' hS
    let B := S.max' hS
    have hA : A ∈ S := min'_mem _ _
    have hB : B ∈ S := max'_mem _ _
    have hA₁ := (mem_Icc.mp (mem_filter.mp hA).1).1
    refine ⟨A-1,B,(mem_Icc.mp (mem_filter.mp hB).1).2,?_⟩
    ext k
    rw [mem_Ioc]
    exact ⟨fun hk => ⟨by have := min'_le S k hk; omega,le_max' S k hk⟩,
      fun hk => hConv k A B hA hB (by omega) hk.2⟩
  · refine ⟨0,0,Nat.zero_le _,?_⟩
    change S = Ioc 0 0
    rw [not_nonempty_iff_eq_empty.mp hS]
    simp
theorem hardHBTypeI_exists_unit_residue {w : ℕ} (hw : 0 < w) (hOdd : Nat.Coprime 2 w) :
    ∃ r, r.Coprime w ∧ ∀ n, hardHBPrimeDiscrepancy w n = H1Head.typeIClassDefect w r n := by
  letI : NeZero w := ⟨hw.ne'⟩
  have hTwo : IsUnit (2 : ZMod w) := by
    exact_mod_cast (ZMod.isUnit_iff_coprime 2 w).mpr hOdd
  obtain ⟨u,hu⟩ := hTwo.neg
  let r := (u : ZMod w).val
  have hr : (r : ZMod w) = -2 := (ZMod.natCast_zmod_val _).trans hu
  refine ⟨r,ZMod.val_coe_unit_coprime u,?_⟩
  intro n
  have hCong : n % w = r % w ↔ (n : ZMod w) = -2 := by
    rw [← ZMod.natCast_eq_natCast_iff',hr]
  rw [hardHBPrimeDiscrepancy_eq_negTwo]
  simp only [H1Head.typeIClassDefect,hCong,one_div]
theorem hardHBTypeIPrimeDefect_interval_le {w : ℕ} (hw : 0 < w) (hOdd : Nat.Coprime 2 w)
    (m A B : ℕ) :
    ‖∑ k ∈ Ioc A B, (hardHBPrimeDiscrepancy w (m*k) : ℂ)‖ ≤ 2 := by
  obtain ⟨r,hr,hEq⟩ := hardHBTypeI_exists_unit_residue hw hOdd
  rw [← Complex.ofReal_sum,Complex.norm_real,Real.norm_eq_abs]
  simpa only [hEq] using H1Head.abs_typeIClassDefect_mul_interval_le (m := m) hw hr A B
private theorem hardHBTypeI_natLog_monotone (e : ℕ) :
    Monotone (fun k : ℕ => Real.log ((e*k : ℕ) : ℝ)) := by
  intro k l hkl
  by_cases hk : e*k = 0
  · simp only [hk,Nat.cast_zero,Real.log_zero]
    exact Real.log_natCast_nonneg _
  · exact Real.log_le_log (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hk))
      (Nat.cast_le.mpr (Nat.mul_le_mul_left e hkl))
theorem hardHBTypeIPrimeDefect_log_interval_le {w : ℕ} (hw : 0 < w) (hOdd : Nat.Coprime 2 w)
    (m e A B : ℕ) :
    ‖∑ k ∈ Ioc A B, (hardHBPrimeDiscrepancy w ((m*e)*k) : ℂ) *
      (Real.log ((e*k : ℕ) : ℝ) : ℂ)‖ ≤ 4*Real.log ((e*B : ℕ) : ℝ) := by
  let g (k : ℕ) := Real.log ((e*k : ℕ) : ℝ)
  have hMono := hardHBTypeI_natLog_monotone e
  by_cases hAB : A ≤ B
  · have hVar : (∑ u ∈ Ico A B, ‖(g u : ℂ)-(g (u+1) : ℂ)‖) = g B-g A := by
      calc
        _ = ∑ u ∈ Ico A B, (g (u+1)-g u) := by
          apply sum_congr rfl
          intro u hu
          rw [← Complex.ofReal_sub,Complex.norm_real,Real.norm_eq_abs,
            abs_of_nonpos (sub_nonpos.mpr (hMono (Nat.le_succ u))),neg_sub]
        _ = _ := by
          induction B, hAB using Nat.le_induction with
          | base => simp
          | succ B hAB ih => rw [sum_Ico_succ_top hAB,ih]; ring
    have h := complex_box_abel_norm_le hAB
      (fun k => (hardHBPrimeDiscrepancy w ((m*e)*k) : ℂ)) (fun k => (g k : ℂ))
      2 (by norm_num) (fun u _ => hardHBTypeIPrimeDefect_interval_le hw hOdd (m*e) A u)
    have hgA : 0 ≤ g A := Real.log_natCast_nonneg _
    have hgB : 0 ≤ g B := Real.log_natCast_nonneg _
    rw [Complex.norm_of_nonneg hgB,hVar] at h
    exact h.trans (by change _ ≤ 4*g B; linarith)
  · rw [Ioc_eq_empty_of_le (le_of_not_ge hAB),sum_empty,norm_zero]
    exact mul_nonneg (by norm_num) (Real.log_natCast_nonneg _)
theorem hardHBTypeIAxisDomain_complete_le {x Y a : ℝ} (hx : 1 ≤ x) (ha : 0 ≤ a)
    (q u m e : ℕ) (hw : 0 < q*u) (hOdd : Nat.Coprime 2 (q*u))
    (β : ℂ) :
    ‖∑ k ∈ hardHBTypeIAxisDomain x Y a q m e,
        β*(hardHBPrimeDiscrepancy (q*u) ((m*e)*k) : ℂ)‖ ≤ 2*‖β‖ ∧
    ‖∑ k ∈ hardHBTypeIAxisDomain x Y a q m e,
        (hardHBPrimeDiscrepancy (q*u) ((m*e)*k) : ℂ) *
          (Real.log ((e*k : ℕ) : ℝ) : ℂ)‖ ≤
      4*Real.log ((e*⌊2*x⌋₊ : ℕ) : ℝ) := by
  obtain ⟨A,B,hB,hBox⟩ := hardHBTypeIAxisDomain_isInterval ha q m e
  rw [hBox]
  constructor
  · rw [← mul_sum,norm_mul,mul_comm 2]
    exact mul_le_mul_of_nonneg_left (hardHBTypeIPrimeDefect_interval_le hw hOdd (m*e) A B)
      (norm_nonneg β)
  · exact (hardHBTypeIPrimeDefect_log_interval_le hw hOdd m e A B).trans
      (mul_le_mul_of_nonneg_left (hardHBTypeI_natLog_monotone e hB) (by norm_num))
private theorem hardHBTypeI_firstFactor_dvd (z : HardOriginalAtom) :
    z.2.2.1 ∣ hardAssemblyAtomProduct z := by
  refine ⟨roughShortTupleProduct z.2.1*z.2.2.2.1*z.2.2.2.2,?_⟩
  simp only [hardAssemblyAtomProduct,hardOriginalProduct]
  ac_rfl
private theorem hardHBTypeI_firstFactor_rough_eq {P D N : ℕ} {z : HardOriginalAtom}
    (hP : P ≠ 0) (hn : hardAssemblyAtomProduct z ∈ Ioc 0 N)
    (he : hardAssemblyAtomProduct z ∉ H1Transfer.TwoDivisor.truncationExceptions P D N) :
    roughCoprimeWeight P z.2.2.1 = roughTruncatedWeight P D z.2.2.1 := by
  let d := z.2.2.1
  let n := hardAssemblyAtomProduct z
  have hDvd : d ∣ n := hardHBTypeI_firstFactor_dvd z
  have hn₀ : 0 < n := (mem_Ioc.mp hn).1
  have hd₀ : 0 < d := Nat.pos_of_dvd_of_pos hDvd hn₀
  have hdN : d ≤ N := (Nat.le_of_dvd hn₀ hDvd).trans (mem_Ioc.mp hn).2
  have hEx : d ∉ H1Transfer.TwoDivisor.truncationExceptions P D N := by
    intro h
    obtain ⟨e,heP,hed⟩ := mem_biUnion.mp h
    exact he (mem_biUnion.mpr ⟨e,heP,mem_filter.mpr ⟨hn,(mem_filter.mp hed).2.trans hDvd⟩⟩)
  exact H1Transfer.TwoDivisor.coprime_indicator_eq_truncated_of_not_exception hP
    (mem_Ioc.mpr ⟨hd₀,hdN⟩) hEx
private theorem hardHBTypeI_firstFactor_rough_norm_le (P D : ℕ) (z : HardOriginalAtom)
    (hn : 0 < hardAssemblyAtomProduct z) :
    ‖(roughCoprimeWeight P z.2.2.1 : ℂ)-(roughTruncatedWeight P D z.2.2.1 : ℂ)‖ ≤
      2*(hardAssemblyAtomProduct z).divisors.card := by
  let n := hardAssemblyAtomProduct z
  let d := z.2.2.1
  have hDvd : d ∣ n := hardHBTypeI_firstFactor_dvd z
  have hd : d ≠ 0 := (Nat.pos_of_dvd_of_pos hDvd hn).ne'
  have hC : 1 ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast (card_pos.mpr ⟨1,Nat.mem_divisors.mpr ⟨one_dvd _,hn.ne'⟩⟩ :
      0 < n.divisors.card)
  have hDN : (d.divisors.card : ℝ) ≤ (n.divisors.card : ℝ) := by
    exact_mod_cast card_le_card (show d.divisors ⊆ n.divisors from fun u hu =>
      Nat.mem_divisors.mpr ⟨(Nat.mem_divisors.mp hu).1.trans hDvd,hn.ne'⟩)
  have hρ : ‖(roughCoprimeWeight P d : ℂ)‖ ≤ 1 := by
    unfold roughCoprimeWeight
    split_ifs <;> norm_num
  have hμ : ‖(roughTruncatedWeight P D d : ℂ)‖ ≤ (d.divisors.card : ℝ) := by
    simpa only [Complex.norm_real,Real.norm_eq_abs] using roughTruncatedWeight_abs_le (P := P) (D := D) hd
  exact (norm_sub_le _ _).trans ((add_le_add hρ (hμ.trans hDN)).trans (by linarith))
section
theorem eventually_hardHBTypeI_firstFactor_rough_logSaving
    (η : ℝ) (hη : 0 < η) (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ᶠ x : ℝ in Filter.atTop,
      ∀ (W : Finset (ℕ × ℕ)) (T : Finset HardOriginalAtom) (F : HardOriginalAtom → ℂ),
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let D := ⌊x^η⌋₊
      (∀ z ∈ T, z.1 ∈ W ∧ hardAssemblyAtomProduct z ∈ Ioc 0 ⌊2*x⌋₊) →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ z ∈ T, ‖F z‖ ≤ (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
        ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z)+
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z))) →
      ‖∑ z ∈ T, F z*((roughCoprimeWeight P z.2.2.1 : ℂ)-
        (roughTruncatedWeight P D z.2.2.1 : ℂ))‖ ≤ C*x/(Real.log x)^A := by
  let J := hardAssemblyFixedSavingDepth A (a+1) b k
  obtain ⟨C₁,hC₁,hExc⟩ := eventually_roughSiftingPrimeProduct_exceptions_logSaving
    η (J : ℝ) hη (Nat.cast_nonneg _)
  obtain ⟨C,hC,hCore⟩ := hardAssemblyProjectedAtoms_logSaving A (a+1) b k
    (C₀ := 2*C₀) (CE := 2*C₁) (by positivity) (by positivity)
  refine ⟨C,hC,?_⟩
  filter_upwards [hExc,Filter.eventually_ge_atTop (1 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hExcX hx hlog
  intro W T F
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^η⌋₊
  let N := ⌊2*x⌋₊
  let E := H1Transfer.TwoDivisor.truncationExceptions P D N
  let U := T.filter (fun z => hardAssemblyAtomProduct z ∈ E)
  let G (z : HardOriginalAtom) := F z*((roughCoprimeWeight P z.2.2.1 : ℂ)-
    (roughTruncatedWeight P D z.2.2.1 : ℂ))
  dsimp only
  intro hT hW hF
  have hP : P ≠ 0 := by
    apply ne_of_gt
    unfold P roughSiftingPrimeProduct
    exact prod_pos fun p hp => (AnalyticNumberTheory.Mertens.mem_primesUpTo.mp (mem_filter.mp hp).1).1.pos
  have hE : E ⊆ Ioc 0 N := by
    intro n hn
    obtain ⟨_,_,hnD⟩ := mem_biUnion.mp hn
    exact (mem_filter.mp hnD).1
  have hCount : (E.card : ℝ) ≤ (2*C₁)*x/(Real.log x)^J := calc
    _ ≤ C₁*(N : ℝ)*(Real.log x)^(-(J : ℝ)) := hExcX N
    _ ≤ _ := by
      rw [Real.rpow_neg (zero_le_one.trans hlog),Real.rpow_natCast,div_eq_mul_inv]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      have hh := mul_le_mul_of_nonneg_left (Nat.floor_le (show 0 ≤ 2*x by positivity)) hC₁.le
      convert hh using 1 <;> ring
  have hIdent : (∑ z ∈ T, G z) = ∑ z ∈ U, G z := by
    symm
    apply sum_subset (filter_subset _ _)
    intro z hz hU
    have he : hardAssemblyAtomProduct z ∉ E := fun h => hU (mem_filter.mpr ⟨hz,h⟩)
    dsimp only [G]
    rw [hardHBTypeI_firstFactor_rough_eq hP (hT z hz).2 he,sub_self,mul_zero]
  change ‖∑ z ∈ T, G z‖ ≤ _
  rw [hIdent]
  refine hCore hx hlog W U E G hE hCount
    (fun z hz => (hT z (mem_filter.mp hz).1).1) hW (fun z hz => (mem_filter.mp hz).2) ?_
  intro z hz
  let n := hardAssemblyAtomProduct z
  let K := hardBandResidueWeight z.1 n+hardBandPrincipalWeight z.1 n
  have hn : 0 < n := (mem_Ioc.mp (hT z (mem_filter.mp hz).1).2).1
  have hD := hardHBTypeI_firstFactor_rough_norm_le P D z hn
  have hFK := hF z (mem_filter.mp hz).1
  change ‖G z‖ ≤ _
  dsimp only [G]
  rw [norm_mul]
  refine (mul_le_mul hFK hD (norm_nonneg _) ?_).trans_eq ?_
  · exact (norm_nonneg _).trans hFK
  · simp only [pow_succ,n,K]
    ring
end
theorem hardHBTypeIAxisDomain_image_dvd {x Y a : ℝ} (hY : Y ≤ 2*x)
    (q : ℕ) {m e : ℕ} (hm : 0 < m) (he : 0 < e) :
    (hardHBTypeIAxisDomain x Y a q m e).image (fun k => e*k) =
      (hardHBTypeIAxisDomain x Y a q m 1).filter (fun d => e ∣ d) := by
  ext d
  constructor
  · intro hd
    obtain ⟨k,hk,rfl⟩ := mem_image.mp hd
    obtain ⟨hkI,hkShell,hkD⟩ := mem_filter.mp hk
    have hk₀ : 0 < k := (mem_Icc.mp hkI).1
    have hle : e*k ≤ m*(e*k) := by
      simpa only [one_mul] using Nat.mul_le_mul_right (e*k) (show 1 ≤ m from hm)
    have hHi : e*k ≤ ⌊2*x⌋₊ :=
      Nat.le_floor ((Nat.cast_le.mpr hle).trans (hkShell.2.1.trans hY))
    refine mem_filter.mpr ⟨mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.succ_le_iff.mpr (Nat.mul_pos he hk₀),hHi⟩,?_,?_⟩,dvd_mul_right _ _⟩
    · simpa only [one_mul] using hkShell
    · simpa only [one_mul] using hkD
  · intro hd
    obtain ⟨hd,hDiv⟩ := mem_filter.mp hd
    obtain ⟨k,rfl⟩ := hDiv
    obtain ⟨hkI,hkShell,hkD⟩ := mem_filter.mp hd
    have hk₀ : 0 < k := Nat.pos_of_ne_zero (fun hz => by
      have h := (mem_Icc.mp hkI).1
      simp [hz] at h)
    have hle : k ≤ e*k := by
      simpa only [one_mul] using Nat.mul_le_mul_right k (show 1 ≤ e from he)
    refine mem_image.mpr ⟨k,mem_filter.mpr
      ⟨mem_Icc.mpr ⟨Nat.succ_le_iff.mpr hk₀,hle.trans (mem_Icc.mp hkI).2⟩,?_,?_⟩,rfl⟩
    · simpa only [one_mul] using hkShell
    · simpa only [one_mul] using hkD
theorem hardHBTypeI_truncatedAxis_expand {x Y a : ℝ} (hY : Y ≤ 2*x)
    (q P D : ℕ) {m : ℕ} (hm : 0 < m) (hP : P ≠ 0) (F : ℕ → ℂ) :
    (∑ d ∈ hardHBTypeIAxisDomain x Y a q m 1, (roughTruncatedWeight P D d : ℂ)*F d) =
      ∑ e ∈ P.divisors.filter (fun e => e ≤ D), (ArithmeticFunction.moebius e : ℂ)*
        ∑ k ∈ hardHBTypeIAxisDomain x Y a q m e, F (e*k) := by
  let V := P.divisors.filter (fun e => e ≤ D)
  let T := hardHBTypeIAxisDomain x Y a q m 1
  calc
    _ = ∑ d ∈ T, ∑ e ∈ V, if e ∣ d then (ArithmeticFunction.moebius e : ℂ)*F d else 0 := by
      apply sum_congr rfl
      intro d hd
      simp only [roughTruncatedWeight,Complex.ofReal_sum,sum_mul,V]
      apply sum_congr rfl
      intro e he
      split_ifs <;> simp
    _ = ∑ e ∈ V, ∑ d ∈ T, if e ∣ d then (ArithmeticFunction.moebius e : ℂ)*F d else 0 := sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro e he
      have he₀ : 0 < e := Nat.pos_of_dvd_of_pos
        (Nat.mem_divisors.mp (mem_filter.mp he).1).1 (Nat.pos_of_ne_zero hP)
      rw [← sum_filter,← hardHBTypeIAxisDomain_image_dvd hY q hm he₀,
        sum_image (fun _ _ _ _ h => mul_left_cancel₀ he₀.ne' h),mul_sum]
theorem hardHBTypeI_truncatedAxis_norm_le {x Y a : ℝ} (hx : 1 ≤ x) (hY : Y ≤ 2*x)
    (ha : 0 ≤ a) (q u P D : ℕ) {m : ℕ} (hm : 0 < m) (hP : P ≠ 0)
    (hw : 0 < q*u) (hOdd : Nat.Coprime 2 (q*u)) :
    let T := hardHBTypeIAxisDomain x Y a q m 1
    ‖∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*(hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)‖ ≤
      2*(D : ℝ) ∧
    ‖∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*
      ((hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)*(Real.log (d : ℝ) : ℂ))‖ ≤
      4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ)*(D : ℝ) := by
  let V := P.divisors.filter (fun e => e ≤ D)
  have hV : V.card ≤ D := by
    have hSub : V ⊆ Icc 1 D := fun e he => mem_Icc.mpr
      ⟨Nat.succ_le_iff.mpr (Nat.pos_of_dvd_of_pos (Nat.mem_divisors.mp (mem_filter.mp he).1).1
        (Nat.pos_of_ne_zero hP)),(mem_filter.mp he).2⟩
    exact (card_le_card hSub).trans_eq (by simp [Nat.card_Icc] <;> omega)
  have hμ (e : ℕ) : ‖(ArithmeticFunction.moebius e : ℂ)‖ ≤ 1 := by
    rcases ArithmeticFunction.moebius_eq_or e with he | he | he <;> simp [he]
  dsimp only
  constructor
  · rw [hardHBTypeI_truncatedAxis_expand hY q P D hm hP]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _e ∈ V, (2 : ℝ) := by
        apply sum_le_sum
        intro e he
        obtain ⟨A,B,_,hBox⟩ := hardHBTypeIAxisDomain_isInterval ha q m e
        rw [norm_mul,hBox]
        have he' : ‖∑ k ∈ Ioc A B, (hardHBPrimeDiscrepancy (q*u) (m*(e*k)) : ℂ)‖ ≤ 2 := by
          simpa only [mul_assoc] using hardHBTypeIPrimeDefect_interval_le hw hOdd (m*e) A B
        simpa only [one_mul] using mul_le_mul (hμ e) he' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ ≤ _ := by
        simp only [sum_const,nsmul_eq_mul]
        calc
          _ ≤ (D : ℝ)*2 := mul_le_mul_of_nonneg_right (by exact_mod_cast hV) (by norm_num)
          _ = _ := mul_comm _ _
  · rw [hardHBTypeI_truncatedAxis_expand hY q P D hm hP]
    apply (norm_sum_le _ _).trans
    calc
      _ ≤ ∑ _e ∈ V, 4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ) := by
        apply sum_le_sum
        intro e he
        have heD : e ≤ D := (mem_filter.mp he).2
        have hlog : Real.log ((e*⌊2*x⌋₊ : ℕ) : ℝ) ≤ Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ) := by
          simpa only [Nat.mul_comm ⌊2*x⌋₊] using hardHBTypeI_natLog_monotone ⌊2*x⌋₊ heD
        have hb := (hardHBTypeIAxisDomain_complete_le (Y := Y) hx ha q u m e hw hOdd (1 : ℂ)).2
        have he' : ‖∑ k ∈ hardHBTypeIAxisDomain x Y a q m e,
          (hardHBPrimeDiscrepancy (q*u) (m*(e*k)) : ℂ)*(Real.log ((e*k : ℕ) : ℝ) : ℂ)‖ ≤
            4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ) := by
          simp only [mul_assoc] at hb
          exact hb.trans (mul_le_mul_of_nonneg_left hlog (by norm_num))
        rw [norm_mul]
        simpa only [one_mul] using mul_le_mul (hμ e) he' (norm_nonneg _) (by norm_num : (0 : ℝ) ≤ 1)
      _ = (V.card : ℝ)*(4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ)) := by simp [nsmul_eq_mul]
      _ ≤ _ := by
        rw [mul_comm (4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ))]
        exact mul_le_mul_of_nonneg_right (by exact_mod_cast hV)
          (mul_nonneg (by norm_num) (Real.log_natCast_nonneg _))
theorem hardHBTypeI_ordered_slot_sum {x a κ : ℝ} {n : ℕ} (j : Fin 6)
    (hx : 32 ≤ x) (hxn : x < (n : ℝ)) (ha : a ≤ 2/5) (F : List ℕ → ℂ) :
    let D := hardHBTriageCuts x a κ n
    let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
    let S := hardHBOrderedOrderSupport n j
    (∑ l ∈ S.filter (fun l => ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ hardHBTypeIDominant D l),
      (hardHBOrderedCoeff y j l : ℂ)*F l) =
      ∑ i ∈ Ico (j.val+1) (2*(j.val+1)),
        ∑ l ∈ S.filter (fun l => (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a),
          (hardHBOrderedCoeff y j l : ℂ)*F l := by
  let D := hardHBTriageCuts x a κ n
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let S := hardHBOrderedOrderSupport n j
  let I := Ico (j.val+1) (2*(j.val+1))
  let P (l : List ℕ) := ¬(hardHBTypeIIBalancedSubsets D l).Nonempty ∧ hardHBTypeIDominant D l
  let Q (l : List ℕ) (i : ℕ) := (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a
  let G (l : List ℕ) := (hardHBOrderedCoeff y j l : ℂ)*F l
  change (∑ l ∈ S.filter P, G l) = ∑ i ∈ I, ∑ l ∈ S.filter (fun l => Q l i), G l
  simp only [sum_filter]
  conv_rhs => rw [sum_comm]
  apply sum_congr rfl
  intro l hl
  have hLen : l.length = 2*(j.val+1) := (mem_hardHBOrderedFactors_iff.mp hl).2.1
  by_cases hCoeff : hardHBOrderedCoeff y j l = 0
  · simp [G,hCoeff]
  · have hSlot : P l ↔ ∃! i, i ∈ range l.length ∧ j.val+1 ≤ i ∧ Q l i :=
      hardHBTypeI_priority_iff_unique_free (κ := κ) hx hxn ha hl hCoeff
    by_cases hSel : P l
    · obtain ⟨u,⟨hu,hFree,hSmall⟩,hUnique⟩ := hSlot.mp hSel
      have hU : I.filter (Q l) = {u} := by
        ext i
        simp only [mem_filter,mem_singleton]
        constructor
        · rintro ⟨hi,hi'⟩
          exact hUnique i ⟨mem_range.mpr (hLen.symm ▸ (mem_Ico.mp hi).2),(mem_Ico.mp hi).1,hi'⟩
        · rintro rfl
          exact ⟨mem_Ico.mpr ⟨hFree,hLen ▸ mem_range.mp hu⟩,hSmall⟩
      rw [if_pos hSel,← sum_filter,hU,sum_singleton]
    · rw [if_neg hSel]
      symm
      apply sum_eq_zero
      intro i hi
      apply if_neg
      intro hSmall
      have hDom := (hardHBTypeIDominantSlot_iff_short_lt (x := x) (a := a) (κ := κ) hl
        (mem_range.mpr ((mem_Ico.mp hi).2.trans_eq hLen.symm))).mpr hSmall
      have hr : i ∈ range l.length := mem_range.mpr ((mem_Ico.mp hi).2.trans_eq hLen.symm)
      exact hSel ⟨hardHBTypeI_noBalanced_of_slot hl hr hDom,⟨i,hr,hDom⟩⟩
end H1Tail.TypeIII
end
end
/- H1BTypeIIITypeIConvolution -/
section
open Finset
namespace H1Tail.TypeIII
variable {R : Type*} [CommSemiring R]
def markedLongFactor (n : ℕ) (long : ArithmeticFunction R) (K : ℕ → ℕ → R) :
    ArithmeticFunction R :=
  ⟨fun d => long d * K (n/d) d, by simp⟩
theorem markedLongFactor_ordered_value (n d : ℕ)
    (pre post : List (ArithmeticFunction R)) (p s : List ℕ)
    (long : ArithmeticFunction R) (K : ℕ → ℕ → R) (hLen : pre.length = p.length) :
    ((pre ++ markedLongFactor n long K :: post).zipWith (fun f v => f v) (p ++ d :: s)).prod =
      ((pre ++ long :: post).zipWith (fun f v => f v) (p ++ d :: s)).prod * K (n/d) d := by
  induction pre generalizing p with
  | nil =>
    have hp : p = [] := List.length_eq_zero_iff.mp hLen.symm
    subst p
    change (long d * K (n/d) d) * (post.zipWith (fun f v => f v) s).prod = _
    simpa only [List.nil_append, List.zipWith_cons_cons, List.prod_cons] using
      (mul_right_comm (long d) (K (n/d) d) (post.zipWith (fun f v => f v) s).prod)
  | cons f pre ih =>
    cases p with
    | nil => simp at hLen
    | cons v p =>
      have hp : pre.length = p.length := by simpa only [List.length_cons, Nat.succ.injEq] using hLen
      simp only [List.cons_append, List.zipWith_cons_cons, List.prod_cons, ih p hp, mul_assoc]
theorem markedLongFactor_convolution (n : ℕ) (pre post : List (ArithmeticFunction R))
    (long : ArithmeticFunction R) (K : ℕ → ℕ → R) :
    (pre ++ markedLongFactor n long K :: post).prod n =
      ∑ md ∈ n.divisorsAntidiagonal, (pre.prod * post.prod) md.1 * long md.2 * K md.1 md.2 := by
  rw [List.prod_append, List.prod_cons, show
    pre.prod * (markedLongFactor n long K * post.prod) =
      (pre.prod * post.prod) * markedLongFactor n long K by ac_rfl, ArithmeticFunction.mul_apply]
  apply sum_congr rfl
  intro md hmd
  obtain ⟨hprod, hn⟩ := Nat.mem_divisorsAntidiagonal.mp hmd
  have hd : 0 < md.2 := Nat.pos_of_dvd_of_pos ⟨md.1, by rw [← hprod, mul_comm]⟩ (Nat.pos_of_ne_zero hn)
  have hm : n/md.2 = md.1 := hprod ▸ Nat.mul_div_cancel _ hd
  change (pre.prod * post.prod) md.1 * (long md.2 * K (n/md.2) md.2) = _
  rw [hm, mul_assoc]
theorem sum_divisor_pairs_eq_sum_short_long (N : ℕ) (F : ℕ → ℕ → R) :
    (∑ n ∈ Icc 1 N, ∑ md ∈ n.divisorsAntidiagonal, F md.1 md.2) =
      ∑ m ∈ Icc 1 N, ∑ d ∈ (Icc 1 N).filter (fun d => m*d ≤ N), F m d := by
  classical
  let U := Icc 1 N
  have hDisj : (↑U : Set ℕ).PairwiseDisjoint Nat.divisorsAntidiagonal := by
    intro n _ k _ hne
    refine disjoint_left.mpr fun md hn hk => hne ?_
    exact (Nat.mem_divisorsAntidiagonal.mp hn).1.symm.trans (Nat.mem_divisorsAntidiagonal.mp hk).1
  have hUnion : U.biUnion Nat.divisorsAntidiagonal =
      (U ×ˢ U).filter (fun md => md.1*md.2 ≤ N) := by
    ext md
    simp only [mem_biUnion, mem_filter, mem_product]
    constructor
    · rintro ⟨n, hn, hmd⟩
      obtain ⟨he, _⟩ := Nat.mem_divisorsAntidiagonal.mp hmd
      have hnData := mem_Icc.mp hn
      have hnPos : 0 < n := hnData.1
      have hmDvd : md.1 ∣ n := ⟨md.2, he.symm⟩
      have hdDvd : md.2 ∣ n := ⟨md.1, by rw [← he, mul_comm]⟩
      exact ⟨⟨mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hmDvd hnPos, (Nat.le_of_dvd hnPos hmDvd).trans hnData.2⟩,
        mem_Icc.mpr ⟨Nat.pos_of_dvd_of_pos hdDvd hnPos, (Nat.le_of_dvd hnPos hdDvd).trans hnData.2⟩⟩,
        he.symm ▸ hnData.2⟩
    · rintro ⟨⟨hm, hd⟩, hN⟩
      have hpos : 0 < md.1*md.2 := Nat.mul_pos (mem_Icc.mp hm).1 (mem_Icc.mp hd).1
      exact ⟨md.1*md.2, mem_Icc.mpr ⟨hpos, hN⟩, Nat.mem_divisorsAntidiagonal.mpr ⟨rfl, hpos.ne'⟩⟩
  calc
    _ = ∑ md ∈ U.biUnion Nat.divisorsAntidiagonal, F md.1 md.2 := (sum_biUnion hDisj).symm
    _ = ∑ md ∈ U ×ˢ U, if md.1*md.2 ≤ N then F md.1 md.2 else 0 := by rw [hUnion, sum_filter]
    _ = _ := by rw [sum_product]; simp only [U, sum_filter]
end H1Tail.TypeIII
end
/- H1BTypeIIIHardHBTypeIGrouping -/
section
noncomputable section
open Finset
open scoped BigOperators Classical
namespace H1Tail.TypeIII
private theorem hardHBTypeI_rough_mul (P m d : ℕ) :
    roughCoprimeWeight P (m*d) = roughCoprimeWeight P m * roughCoprimeWeight P d := by
  by_cases hm : m.Coprime P
  · by_cases hd : d.Coprime P
    · have h := Nat.coprime_mul_iff_left.mpr ⟨hm,hd⟩
      simp only [roughCoprimeWeight, if_pos h, if_pos hm, if_pos hd, mul_one]
    · have h : ¬(m*d).Coprime P := fun h => hd (Nat.coprime_mul_iff_left.mp h).2
      simp only [roughCoprimeWeight, if_neg h, if_pos hm, if_neg hd, mul_zero]
  · have h : ¬(m*d).Coprime P := fun h => hm (Nat.coprime_mul_iff_left.mp h).1
    simp only [roughCoprimeWeight, if_neg h, if_neg hm, zero_mul]
private theorem hardHBTypeI_weighted_slot_convolution (fs : List (ArithmeticFunction ℝ))
    (n i : ℕ) (hi : i < fs.length) (K : ℕ → ℕ → ℝ) :
    (∑ l ∈ hardHBOrderedFactors fs.length n,
      hardHBOrderedValue fs l * K (n/l[i]!) l[i]!) =
    ∑ md ∈ n.divisorsAntidiagonal,
      ((fs.take i).prod * (fs.drop (i+1)).prod) md.1 * fs[i] md.2 * K md.1 md.2 := by
  let pre := fs.take i
  let post := fs.drop (i+1)
  let L := fs[i]
  let marked := pre ++ markedLongFactor n L K :: post
  have hfs : pre ++ L :: post = fs := by
    dsimp only [pre, L, post]
    rw [← List.drop_eq_getElem_cons hi, List.take_append_drop]
  have hlen : marked.length = fs.length := calc
    _ = (pre ++ L :: post).length := by simp [marked]
    _ = _ := congrArg List.length hfs
  calc
    _ = marked.prod n := by
      rw [hardHBOrderedConvolution_apply, hlen]
      apply sum_congr rfl
      intro l hl
      have hsame := (mem_hardHBOrderedFactors_iff.mp hl).2.1
      have hil : i < l.length := hsame.symm ▸ hi
      have hs : l.take i ++ l[i] :: l.drop (i+1) = l := by
        rw [← List.drop_eq_getElem_cons hil, List.take_append_drop]
      have ht : pre.length = (l.take i).length := by
        simp [pre, List.length_take, hsame]
      have hv := markedLongFactor_ordered_value n l[i] pre post (l.take i)
        (l.drop (i+1)) L K ht
      simpa only [hardHBOrderedValue, hfs, hs, getElem!_pos l i hil, marked] using hv.symm
    _ = _ := markedLongFactor_convolution n pre post L K
theorem hardHBTypeI_ordered_slot_eq_grouped {x Y a : ℝ}
    (hx : 1 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x) (ha : 0 ≤ a) (ha₁ : a ≤ 1)
    (j : Fin 6) (i : ℕ) (hi : i < 2*(j.val+1)) (q u : ℕ) :
    let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
    let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
    let fs := hardHBOrderedFunctions y j
    let L := fs[i]'(by simpa only [fs, hardHBOrderedFunctions_length] using hi)
    (∑ n ∈ Ioc ⌊x⌋₊ ⌊Y⌋₊,
      ∑ l ∈ (hardHBOrderedOrderSupport n j).filter
        (fun l => (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a),
        hardHBOrderedCoeff y j l * roughCoprimeWeight P n *
          (if hardHBSiftedMarkGate n q then hardHBPrimeDiscrepancy (q*u) n else 0)) =
    ∑ m ∈ Icc 1 ⌊(2*x)^a⌋₊,
      (hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
        roughCoprimeWeight P m) *
      ∑ d ∈ hardHBTypeIAxisDomain x Y a q m 1,
        roughCoprimeWeight P d * L d * hardHBPrimeDiscrepancy (q*u) (m*d) := by
  dsimp only
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let fs := hardHBOrderedFunctions y j
  have hif : i < fs.length := by simpa only [fs, hardHBOrderedFunctions_length] using hi
  let L := fs[i]
  let short := (fs.take i).prod * (fs.drop (i+1)).prod
  let N := ⌊2*x⌋₊
  let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
  let U := Icc 1 N
  let M := Icc 1 ⌊(2*x)^a⌋₊
  let gate (m d : ℕ) := originalTypeIIIHardShell x Y (m*d) q ∧ (m : ℝ) < ((m*d : ℕ) : ℝ)^a
  let K (m d : ℕ) := if gate m d then
    hardHBOrderedSign j * roughCoprimeWeight P (m*d) * hardHBPrimeDiscrepancy (q*u) (m*d) else 0
  have hx₀ := zero_le_one.trans hx
  have hY₀ := hx₀.trans hxy
  have hS : S ⊆ U := by
    intro n hn
    exact mem_Icc.mpr ⟨Nat.succ_le_of_lt ((Nat.zero_le _).trans_lt (mem_Ioc.mp hn).1),
      (mem_Ioc.mp hn).2.trans (Nat.floor_mono hY)⟩
  have hReal (m d : ℕ) : gate m d ↔
      m*d ∈ S ∧ hardHBSiftedMarkGate (m*d) q ∧ (m : ℝ) < ((m*d : ℕ) : ℝ)^a := by
    simp only [gate, S, ← hardHBSiftedMarkGate_eq_hardShell hx₀ hY₀, and_assoc]
  have hM : M ⊆ U := by
    intro m hm
    have hr : (2*x)^a ≤ 2*x := by
      simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le (by linarith : 1 ≤ 2*x) ha₁
    exact mem_Icc.mpr ⟨(mem_Icc.mp hm).1,(mem_Icc.mp hm).2.trans (Nat.floor_mono hr)⟩
  have hv (m d : ℕ) : d ∈ hardHBTypeIAxisDomain x Y a q m 1 ↔ d ∈ U ∧ gate m d := by
    simp only [hardHBTypeIAxisDomain, mem_filter, one_mul, U, N, gate]
  change (∑ n ∈ S, ∑ l ∈ (hardHBOrderedOrderSupport n j).filter _, _) =
    ∑ m ∈ M, (hardHBOrderedSign j * short m * roughCoprimeWeight P m) *
      ∑ d ∈ hardHBTypeIAxisDomain x Y a q m 1,
        roughCoprimeWeight P d * L d * hardHBPrimeDiscrepancy (q*u) (m*d)
  calc
    _ = ∑ n ∈ S, ∑ l ∈ hardHBOrderedOrderSupport n j,
          hardHBOrderedValue fs l * K (n/l[i]!) l[i]! := by
      apply sum_congr rfl
      intro n hn
      rw [sum_filter]
      apply sum_congr rfl
      intro l hl
      have hil : i ∈ range l.length := mem_range.mpr
        (by simpa only [(mem_hardHBOrderedFactors_iff.mp hl).2.1] using hi)
      have hd : 0 < l[i]! := hardHBOrderedFactor_pos hl hil
      have hp : hardHBTypeIShortProduct l i * l[i]! = n := hardHBTypeIShortProduct_mul hl hil
      have hm : n/l[i]! = hardHBTypeIShortProduct l i := by
        rw [← hp, Nat.mul_div_cancel _ hd]
      rw [hm]
      simp only [K, hReal, hp, hn, true_and, hardHBOrderedCoeff, fs]
      by_cases h1 : (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a <;>
        by_cases h2 : hardHBSiftedMarkGate n q <;>
        simp only [h1, h2, true_and, false_and, and_true, and_false, if_true, if_false,
          mul_zero, y, P] <;> ring
    _ = ∑ n ∈ U, ∑ l ∈ hardHBOrderedOrderSupport n j,
          hardHBOrderedValue fs l * K (n/l[i]!) l[i]! := by
      apply sum_subset hS
      intro n _ hn
      apply sum_eq_zero
      intro l hl
      have hil : i ∈ range l.length := mem_range.mpr
        (by simpa only [(mem_hardHBOrderedFactors_iff.mp hl).2.1] using hi)
      have hd : 0 < l[i]! := hardHBOrderedFactor_pos hl hil
      have hp : hardHBTypeIShortProduct l i * l[i]! = n := hardHBTypeIShortProduct_mul hl hil
      have hm : n/l[i]! = hardHBTypeIShortProduct l i := by
        rw [← hp, Nat.mul_div_cancel _ hd]
      simp only [hm, K, hReal, hp, hn, false_and, if_false, mul_zero]
    _ = ∑ n ∈ U, ∑ md ∈ n.divisorsAntidiagonal,
          short md.1 * L md.2 * K md.1 md.2 := by
      apply sum_congr rfl
      intro n _
      have hSupport : hardHBOrderedOrderSupport n j = hardHBOrderedFactors fs.length n := by
        simp only [hardHBOrderedOrderSupport, fs, hardHBOrderedFunctions_length]
      rw [hSupport]
      exact hardHBTypeI_weighted_slot_convolution fs n i hif K
    _ = ∑ m ∈ U, ∑ d ∈ U.filter (fun d => m*d ≤ N), short m * L d * K m d :=
      sum_divisor_pairs_eq_sum_short_long N (fun m d => short m * L d * K m d)
    _ = ∑ m ∈ U, (hardHBOrderedSign j * short m * roughCoprimeWeight P m) *
          ∑ d ∈ hardHBTypeIAxisDomain x Y a q m 1,
            roughCoprimeWeight P d * L d * hardHBPrimeDiscrepancy (q*u) (m*d) := by
      apply sum_congr rfl
      intro m _
      rw [mul_sum]
      have hSub : hardHBTypeIAxisDomain x Y a q m 1 ⊆ U.filter (fun d => m*d ≤ N) := by
        intro d hd
        obtain ⟨hdU, hg⟩ := (hv m d).mp hd
        exact mem_filter.mpr ⟨hdU, (mem_Icc.mp (hS ((hReal m d).mp hg).1)).2⟩
      calc
        _ = ∑ d ∈ hardHBTypeIAxisDomain x Y a q m 1, short m * L d * K m d := by
          symm
          apply sum_subset hSub
          intro d hd hn
          have hg : ¬gate m d := fun hg => hn ((hv m d).mpr ⟨(mem_filter.mp hd).1,hg⟩)
          simp only [K, hg, if_false, mul_zero]
        _ = _ := by
          apply sum_congr rfl
          intro d hd
          simp only [K, if_pos ((hv m d).mp hd).2, hardHBTypeI_rough_mul]
          ring
    _ = _ := by
      symm
      apply sum_subset hM
      intro m hm hn
      have he : hardHBTypeIAxisDomain x Y a q m 1 = ∅ := by
        apply eq_empty_iff_forall_notMem.mpr
        intro d hd
        have hg : gate m d := ((hv m d).mp hd).2
        have hProd : ((m*d : ℕ) : ℝ) ≤ 2*x := hg.1.2.1.trans hY
        have hPow := Real.rpow_le_rpow (Nat.cast_nonneg (m*d)) hProd ha
        exact hn (mem_Icc.mpr ⟨(mem_Icc.mp hm).1,
          Nat.le_floor (hg.2.trans_le hPow).le⟩)
      rw [he, sum_empty, mul_zero]
def hardHBTypeIGroupedSlot (x Y a : ℝ) (j : Fin 6) (i : ℕ)
    (hi : i < 2*(j.val+1)) (q u : ℕ) : ℝ :=
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let fs := hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j
  let L := fs[i]'(by simpa only [fs, hardHBOrderedFunctions_length] using hi)
  ∑ m ∈ Icc 1 ⌊(2*x)^a⌋₊,
    (hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
      roughCoprimeWeight P m) *
    ∑ d ∈ hardHBTypeIAxisDomain x Y a q m 1,
      roughCoprimeWeight P d * L d * hardHBPrimeDiscrepancy (q*u) (m*d)
theorem hardHBSiftedPrefixPiece_typeI_eq_grouped {Tag Short : Type*}
    {x Y a κ : ℝ} (hx : 32 ≤ x) (hxy : x ≤ Y) (hY : Y ≤ 2*x)
    (ha : 0 ≤ a) (ha' : a ≤ 2/5) (B : HardHBOriginalLogBox Tag Short) :
    hardHBSiftedPrefixPiece x Y B (fun n _ l =>
      ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty ∧
        hardHBTypeIDominant (hardHBTriageCuts x a κ n) l) =
      ∑ j : Fin 6, ∑ i ∈ (Ico (j.val+1) (2*(j.val+1))).attach,
        ∑ qr ∈ B.modulusPairs x, B.modulusCoefficient x qr *
          (hardHBTypeIGroupedSlot x Y a j i.1 (mem_Ico.mp i.2).2 qr.1 qr.2 : ℂ) := by
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let S := Ioc ⌊x⌋₊ ⌊Y⌋₊
  let W := B.modulusPairs x
  let c := B.modulusCoefficient x
  let I (j : Fin 6) := Ico (j.val+1) (2*(j.val+1))
  let T (n : ℕ) (j : Fin 6) (i : ℕ) :=
    (hardHBOrderedOrderSupport n j).filter
      (fun l => (hardHBTypeIShortProduct l i : ℝ) < (n : ℝ)^a)
  let U (n : ℕ) (j : Fin 6) (l : List ℕ) :=
    hardHBOrderedCoeff y j l * roughCoprimeWeight P n
  let K (n : ℕ) := hardHBPrimeKernel W c hardHBSiftedMarkGate n
  let D (n : ℕ) (qr : ℕ × ℕ) :=
    if hardHBSiftedMarkGate n qr.1 then hardHBPrimeDiscrepancy (qr.1*qr.2) n else 0
  have hx₀ : 0 ≤ x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have ha₁ : a ≤ 1 := by linarith
  have hslot (j : Fin 6) (i : ℕ) (hi : i < 2*(j.val+1)) (qr : ℕ × ℕ) :
      (∑ n ∈ S, ∑ l ∈ T n j i, U n j l * D n qr) =
        hardHBTypeIGroupedSlot x Y a j i hi qr.1 qr.2 :=
    hardHBTypeI_ordered_slot_eq_grouped hx₁ hxy hY ha ha₁ j i hi qr.1 qr.2
  have hExpand (n : ℕ) (j : Fin 6) (i : ℕ) :
      (∑ l ∈ T n j i, (U n j l : ℂ) * K n) =
        ∑ qr ∈ W, c qr * ((∑ l ∈ T n j i, U n j l * D n qr) : ℂ) := by
    calc
      _ = ∑ l ∈ T n j i, ∑ qr ∈ W, c qr * ((U n j l * D n qr : ℝ) : ℂ) := by
        apply sum_congr rfl
        intro l _
        simp only [K, hardHBPrimeKernel, mul_sum, Complex.ofReal_mul]
        apply sum_congr rfl
        intro qr _
        by_cases h : hardHBSiftedMarkGate n qr.1
        · simp only [D, if_pos h]
          ac_rfl
        · simp only [D, if_neg h, Complex.ofReal_zero, mul_zero]
      _ = _ := by rw [sum_comm]; simp only [Complex.ofReal_sum, Complex.ofReal_mul, mul_sum]
  calc
    _ = ∑ n ∈ S, ∑ j : Fin 6, ∑ i ∈ I j, ∑ l ∈ T n j i, (U n j l : ℂ)*K n := by
      unfold hardHBSiftedPrefixPiece
      apply sum_congr rfl
      intro n hn
      apply sum_congr rfl
      intro j _
      have hxn : x < (n : ℝ) :=
        ((hardHBPrime_mem_shell_floor_iff hx₀ (hx₀.trans hxy)).mp hn).1
      have h := hardHBTypeI_ordered_slot_sum (κ := κ) j hx hxn ha'
        (fun _ => (roughCoprimeWeight P n : ℂ)*K n)
      simpa only [y, I, T, U, K, W, c, Complex.ofReal_mul, mul_assoc] using h
    _ = ∑ j : Fin 6, ∑ i ∈ I j, ∑ n ∈ S, ∑ l ∈ T n j i, (U n j l : ℂ)*K n := by
      rw [sum_comm]
      apply sum_congr rfl
      intro j _
      exact sum_comm
    _ = _ := by
      apply sum_congr rfl
      intro j _
      rw [← sum_attach (I j)]
      apply sum_congr rfl
      intro i _
      simp_rw [hExpand]
      rw [sum_comm]
      apply sum_congr rfl
      intro qr _
      rw [← mul_sum]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_sum]
      rw [hslot j i.1 (mem_Ico.mp i.2).2 qr]
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBTypeIAxis -/
section
noncomputable section
open Finset ArithmeticFunction
open scoped ArithmeticFunction.zeta BigOperators
namespace H1Tail.TypeIII
theorem hardHBTypeI_freeTruncatedAxis_norm_le {x Y a η : ℝ} (hx : 2 ≤ x)
    (hY : Y ≤ 2*x) (ha : 0 ≤ a) (hη₀ : 0 ≤ η) (hη₁ : η ≤ 1)
    (q u P : ℕ) {m : ℕ} (hm : 0 < m) (hP : P ≠ 0)
    (hw : 0 < q*u) (hOdd : Nat.Coprime 2 (q*u))
    (y : ℕ) (j : Fin 6) {i : ℕ} (hi : i < 2*(j.val+1)) (hfree : j.val+1 ≤ i) :
    let fs := hardHBOrderedFunctions y j
    let L := fs[i]'(by simpa only [fs, hardHBOrderedFunctions_length] using hi)
    let D := ⌊x^η⌋₊
    ‖∑ d ∈ hardHBTypeIAxisDomain x Y a q m 1,
      (roughTruncatedWeight P D d : ℂ)*(L d : ℂ)*
        (hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)‖ ≤
      12*x^η*(1+Real.log x) := by
  classical
  dsimp only
  let D := ⌊x^η⌋₊
  let T := hardHBTypeIAxisDomain x Y a q m 1
  let fs := hardHBOrderedFunctions y j
  have hi' : i < fs.length := by simpa only [fs, hardHBOrderedFunctions_length] using hi
  let L := fs[i]'hi'
  change ‖∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*(L d : ℂ)*
      (hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)‖ ≤ _
  have hx₁ := (by norm_num : (1 : ℝ) ≤ 2).trans hx
  have hx₀ := zero_lt_one.trans_le hx₁
  have hlog := Real.log_nonneg hx₁
  have hD₀ : (D : ℝ) ≤ x^η := Nat.floor_le (Real.rpow_nonneg hx₀.le _)
  have hD₁ : (D : ℝ) ≤ x := hD₀.trans (by
    simpa only [Real.rpow_one] using Real.rpow_le_rpow_of_exponent_le hx₁ hη₁)
  have hDpos : 0 < D := Nat.succ_le_iff.mp (Nat.le_floor (by
    simpa only [Nat.cast_one] using Real.one_le_rpow hx₁ hη₀))
  have hNpos : 0 < ⌊2*x⌋₊ := Nat.succ_le_iff.mp (Nat.le_floor (by
    norm_num only [Nat.cast_one]; linarith))
  have hprod : ((D*⌊2*x⌋₊ : ℕ) : ℝ) ≤ 2*x^2 := by
    rw [Nat.cast_mul]
    exact (mul_le_mul hD₁ (Nat.floor_le (by positivity : 0 ≤ 2*x))
      (Nat.cast_nonneg _) hx₀.le).trans_eq (by ring)
  have hprodLog : Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ) ≤ 3*Real.log x := by
    calc
      _ ≤ Real.log (2*x^2) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hDpos hNpos)) hprod
      _ = Real.log 2 + 2*Real.log x := by
        rw [Real.log_mul (by norm_num) (pow_ne_zero _ hx₀.ne'), Real.log_pow] <;> norm_num
      _ ≤ _ := by linarith only [Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx]
  have ht := hardHBTypeI_truncatedAxis_norm_le hx₁ hY ha q u P D hm hP hw hOdd
  have hSlot : L = (ζ : ArithmeticFunction ℝ) ∨ L = ArithmeticFunction.log :=
    hardHBTypeI_freeFunction y j hi hfree
  rcases hSlot with hConst | hLog
  · have he :
        (∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*(L d : ℂ)*
            (hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)) =
        ∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*
          (hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ) := by
      apply sum_congr rfl
      intro d hd
      have hdpos : 0 < d := (mem_Icc.mp (mem_filter.mp hd).1).1
      simp only [hConst, ArithmeticFunction.natCoe_apply, ArithmeticFunction.zeta_apply_ne hdpos.ne',
        Nat.cast_one, Complex.ofReal_one, mul_one]
    rw [he]
    calc
      _ ≤ 2*(D : ℝ) := ht.1
      _ ≤ 2*x^η := mul_le_mul_of_nonneg_left hD₀ (by norm_num)
      _ ≤ _ := by
        have hpow := Real.rpow_nonneg hx₀.le η
        nlinarith only [hpow, mul_nonneg hpow hlog]
  · simp_rw [hLog, ArithmeticFunction.log_apply]
    have he :
        (∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*(Real.log (d : ℝ) : ℂ)*
            (hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)) =
        ∑ d ∈ T, (roughTruncatedWeight P D d : ℂ)*
          ((hardHBPrimeDiscrepancy (q*u) (m*d) : ℂ)*(Real.log (d : ℝ) : ℂ)) :=
      sum_congr rfl (fun _ _ => by ac_rfl)
    rw [he]
    calc
      _ ≤ 4*Real.log ((D*⌊2*x⌋₊ : ℕ) : ℝ)*(D : ℝ) := ht.2
      _ ≤ (4*(3*Real.log x))*x^η :=
        mul_le_mul (mul_le_mul_of_nonneg_left hprodLog (by norm_num)) hD₀
          (Nat.cast_nonneg _) (mul_nonneg (by norm_num) (mul_nonneg (by norm_num) hlog))
      _ = 12*x^η*Real.log x := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (by linarith) (by positivity)
end H1Tail.TypeIII
end
end
/- H1BTypeIIIHardHBTypeIRoughReturn -/
section
noncomputable section
open Finset Filter
open scoped BigOperators Topology
namespace H1Tail.TypeIII
private def hardHBTypeIAtomEmbedding :
    (Σ _ : (ℕ × ℕ) × ℕ, ℕ) ↪ HardOriginalAtom where
  toFun v := (v.1.1, (v.1.2,1,1,1), (v.2,1,1))
  inj' := by
    rintro ⟨⟨qr,m⟩,d⟩ ⟨⟨qr',m'⟩,d'⟩ h
    have hqr : qr = qr' := congrArg Prod.fst h
    have hm : m = m' := congrArg (fun z : HardOriginalAtom => z.2.1.1) h
    have hd : d = d' := congrArg (fun z : HardOriginalAtom => z.2.2.1) h
    cases hqr
    cases hm
    cases hd
    rfl
private theorem hardHBTypeIAtomEmbedding_product (v : Σ _ : (ℕ × ℕ) × ℕ, ℕ) :
    hardAssemblyAtomProduct (hardHBTypeIAtomEmbedding v) = v.1.2*v.2 := by
  change v.1.2 * 1 * 1 * 1 * (v.2 * 1 * 1) = v.1.2 * v.2
  simp only [mul_one]
private theorem hardHBTypeI_discrepancy_norm_le (qr : ℕ × ℕ) (n : ℕ) :
    ‖(hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℂ)‖ ≤
      hardBandResidueWeight qr n + hardBandPrincipalWeight qr n := by
  have he : hardHBPrimeDiscrepancy (qr.1*qr.2) n =
      hardBandResidueWeight qr n - hardBandPrincipalWeight qr n := by
    rw [hardHBPrimeDiscrepancy_eq_negTwo]
    rfl
  have hp : 0 ≤ hardBandResidueWeight qr n := by
    unfold hardBandResidueWeight
    split_ifs <;> norm_num
  have hm : 0 ≤ hardBandPrincipalWeight qr n := by
    unfold hardBandPrincipalWeight
    split_ifs <;> positivity
  rw [he, Complex.ofReal_sub]
  simpa only [Complex.norm_of_nonneg hp, Complex.norm_of_nonneg hm] using
    norm_sub_le (hardBandResidueWeight qr n : ℂ) (hardBandPrincipalWeight qr n : ℂ)
section
theorem eventually_hardHBTypeI_groupedRough_logSaving
    (η : ℝ) (hη : 0 < η) (A a b k : ℕ) {C₀ : ℝ} (hC₀ : 0 ≤ C₀) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop, ∀ (Y a₀ : ℝ), Y ≤ 2*x →
      ∀ (W : Finset (ℕ × ℕ)) (M : Finset ℕ)
        (c : (ℕ × ℕ) → ℂ) (β f : ℕ → ℂ),
      (∀ m ∈ M, 0 < m) →
      (∀ qr ∈ W, 0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x) →
      (∀ qr ∈ W, ∀ m ∈ M, ∀ d ∈ hardHBTypeIAxisDomain x Y a₀ qr.1 m 1,
        ‖c qr*β m*f d‖ ≤ (C₀*(Real.log x)^k)*((m*d).divisors.card : ℝ)^a *
          ((qr.1*qr.2).divisors.card : ℝ)^b) →
      let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
      let D := ⌊x^η⌋₊
      ‖∑ qr ∈ W, ∑ m ∈ M, ∑ d ∈ hardHBTypeIAxisDomain x Y a₀ qr.1 m 1,
        (c qr*β m*f d*(hardHBPrimeDiscrepancy (qr.1*qr.2) (m*d) : ℂ))*
          ((roughCoprimeWeight P d : ℂ)-(roughTruncatedWeight P D d : ℂ))‖ ≤
      C*x/(Real.log x)^A := by
  classical
  obtain ⟨C,hC,hCore⟩ := eventually_hardHBTypeI_firstFactor_rough_logSaving η hη A a b k hC₀
  refine ⟨C,hC,?_⟩
  filter_upwards [hCore,eventually_ge_atTop (1 : ℝ)] with x hCoreX hx
  intro Y a₀ hY W M c β f hM hW hEnvelope
  dsimp only
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^η⌋₊
  let S := (W ×ˢ M).sigma fun qm => hardHBTypeIAxisDomain x Y a₀ qm.1.1 qm.2 1
  let T := S.map hardHBTypeIAtomEmbedding
  let F (z : HardOriginalAtom) :=
    c z.1 * β z.2.1.1 * f z.2.2.1 *
      (hardHBPrimeDiscrepancy (z.1.1*z.1.2) (hardAssemblyAtomProduct z) : ℂ)
  have hParts {v : Σ _ : (ℕ × ℕ) × ℕ, ℕ} (hv : v ∈ S) :
      v.1.1 ∈ W ∧ v.1.2 ∈ M ∧ v.2 ∈ hardHBTypeIAxisDomain x Y a₀ v.1.1.1 v.1.2 1 := by
    obtain ⟨h₁,h₂⟩ := mem_sigma.mp hv
    exact ⟨(mem_product.mp h₁).1,(mem_product.mp h₁).2,h₂⟩
  have hT : ∀ z ∈ T, z.1 ∈ W ∧ hardAssemblyAtomProduct z ∈ Ioc 0 ⌊2*x⌋₊ := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    obtain ⟨hqr,hm,hd⟩ := hParts hv
    have hdpos : 0 < v.2 := (mem_Icc.mp (mem_filter.mp hd).1).1
    have hprod : ((v.1.2*v.2 : ℕ) : ℝ) ≤ Y := by
      simpa only [one_mul] using (mem_filter.mp hd).2.1.2.1
    refine ⟨hqr,?_⟩
    rw [hardHBTypeIAtomEmbedding_product]
    exact mem_Ioc.mpr ⟨Nat.mul_pos (hM _ hm) hdpos, Nat.le_floor (hprod.trans hY)⟩
  have hF : ∀ z ∈ T, ‖F z‖ ≤ (C₀*(Real.log x)^k)*((hardAssemblyAtomProduct z).divisors.card : ℝ)^a *
      ((z.1.1*z.1.2).divisors.card : ℝ)^b *
        (hardBandResidueWeight z.1 (hardAssemblyAtomProduct z) +
          hardBandPrincipalWeight z.1 (hardAssemblyAtomProduct z)) := by
    intro z hz
    obtain ⟨v,hv,rfl⟩ := mem_map.mp hz
    obtain ⟨hqr,hm,hd⟩ := hParts hv
    dsimp only [F]
    rw [hardHBTypeIAtomEmbedding_product,norm_mul]
    have hEnv := hEnvelope v.1.1 hqr v.1.2 hm v.2 hd
    exact mul_le_mul hEnv (hardHBTypeI_discrepancy_norm_le _ _) (norm_nonneg _)
      ((norm_nonneg _).trans hEnv)
  have hs := hCoreX W T F hT hW hF
  simp only [T, sum_map, F, hardHBTypeIAtomEmbedding_product] at hs
  change ‖∑ v ∈ S,
      (c v.1.1 * β v.1.2 * f v.2 *
        (hardHBPrimeDiscrepancy (v.1.1.1 * v.1.1.2) (v.1.2 * v.2) : ℂ)) *
      ((roughCoprimeWeight P v.2 : ℂ) - (roughTruncatedWeight P D v.2 : ℂ))‖ ≤ _ at hs
  rw [show S = (W ×ˢ M).sigma (fun qm => hardHBTypeIAxisDomain x Y a₀ qm.1.1 qm.2 1) from rfl,
    sum_sigma, sum_product] at hs
  exact hs
end
end H1Tail.TypeIII
end
end
/- H1BTypeIIITypeIGroupedEstimate -/
section
open Finset
namespace H1Tail.TypeIII
theorem tailTypeI_grouped_logSaving_uniform {K : ℝ} (hK : 0 < K) (A B : ℕ) :
    ∃ C > 0, ∀ {x a θ : ℝ}, 1 ≤ x → a+θ ≤ 14/15 →
      ∀ (S : Finset (ℕ × ℕ)) (M : Finset ℕ) (w : (ℕ × ℕ) → ℂ)
        (c : ℕ → ℂ) (L : (ℕ × ℕ) → ℕ → ℂ),
        (S.card : ℝ) ≤ K*x^θ → (M.card : ℝ) ≤ K*x^a →
        (∀ qr ∈ S, ‖w qr‖ ≤ K*x^(1/100 : ℝ)) →
        (∀ m ∈ M, ‖c m‖ ≤ K*x^(1/100 : ℝ)) →
        (∀ qr ∈ S, ∀ m ∈ M, ‖L qr m‖ ≤ K*x^(1/100 : ℝ)*(1+Real.log x)^B) →
        ‖∑ qr ∈ S, ∑ m ∈ M, w qr*c m*L qr m‖ ≤ C*x/(1+Real.log x)^A := by
  obtain ⟨H, hH, hPow⟩ := powerSaving_absorbs_logLoss (σ := 11/300) (by norm_num) A B
  refine ⟨K^5*H, mul_pos (pow_pos hK _) hH, ?_⟩
  intro x a θ hx hBudget S M w c L hS hM hw hc hL
  have hx₀ : 0 < x := zero_lt_one.trans_le hx
  let D := x^(1/100 : ℝ)
  let J := (1+Real.log x)^B
  have hD : 0 ≤ D := Real.rpow_nonneg hx₀.le _
  have hJ : 0 ≤ J := pow_nonneg (by linarith [Real.log_nonneg hx]) _
  have hbase (qr : ℕ × ℕ) (hqr : qr ∈ S) (m : ℕ) (hm : m ∈ M) :
      ‖w qr*c m*L qr m‖ ≤ (K*D)*(K*D)*(K*D*J) := by
    rw [norm_mul,norm_mul]
    exact mul_le_mul (mul_le_mul (hw qr hqr) (hc m hm) (norm_nonneg _) (by positivity))
      (hL qr hqr m hm) (norm_nonneg _) (by positivity)
  have hcount : (S.card : ℝ)*(M.card : ℝ) ≤ (K*x^θ)*(K*x^a) :=
    mul_le_mul hS hM (Nat.cast_nonneg _) (by positivity)
  have hexp : θ+a+3/100 ≤ 1-11/300 := by linarith only [hBudget]
  have hterms : (K*x^θ)*(K*x^a)*((K*D)*(K*D)*(K*D*J)) =
      K^5*(x^(θ+a+3/100)*J) := by
    have hDpow : D*D*D = x^(3/100 : ℝ) := by
      dsimp only [D]
      rw [← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
      congr 1
      norm_num
    calc
      _ = K^5*(x^θ*x^a*(D*D*D)*J) := by ring
      _ = _ := by rw [hDpow, ← Real.rpow_add hx₀, ← Real.rpow_add hx₀]
  calc
    _ ≤ ∑ qr ∈ S, ∑ m ∈ M, ‖w qr*c m*L qr m‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ _qr ∈ S, ∑ _m ∈ M, (K*D)*(K*D)*(K*D*J) :=
      sum_le_sum fun qr hqr => sum_le_sum fun m hm => hbase qr hqr m hm
    _ = (S.card : ℝ)*(M.card : ℝ)*((K*D)*(K*D)*(K*D*J)) := by
      simp only [sum_const, nsmul_eq_mul]
      exact (mul_assoc _ _ _).symm
    _ ≤ (K*x^θ)*(K*x^a)*((K*D)*(K*D)*(K*D*J)) :=
      mul_le_mul_of_nonneg_right hcount (by positivity)
    _ = K^5*(x^(θ+a+3/100)*J) := hterms
    _ ≤ K^5*(x^(1-11/300)*J) := mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (Real.rpow_le_rpow_of_exponent_le hx hexp) hJ) (pow_nonneg hK.le _)
    _ ≤ K^5*(H*x/(1+Real.log x)^A) := mul_le_mul_of_nonneg_left (hPow hx) (pow_nonneg hK.le _)
    _ = _ := by ring
theorem tailTypeI_markedPair_card_le_of_first {X : ℝ} (hX : 0 ≤ X) {Q : ℕ} (hQ : 0 < Q)
    (S : Finset (ℕ × ℕ))
    (hMod : ∀ qr ∈ S, qr.1 ∈ Ioc Q (2*Q) ∧ 0 < qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ X) :
    (S.card : ℝ) ≤ X := by
  let R := ⌊X/(Q : ℝ)⌋₊
  have hQR : 0 < (Q : ℝ) := Nat.cast_pos.mpr hQ
  have hR : (R : ℝ) ≤ X/(Q : ℝ) := Nat.floor_le (div_nonneg hX hQR.le)
  have hS : S ⊆ Ioc Q (2*Q) ×ˢ Icc 1 R := by
    intro qr hqr
    obtain ⟨hq,hr,hcap⟩ := hMod qr hqr
    have hmul : (qr.2 : ℝ)*(Q : ℝ) ≤ X := calc
      _ ≤ (qr.2 : ℝ)*(qr.1 : ℝ) := mul_le_mul_of_nonneg_left
        (Nat.cast_le.mpr (mem_Ioc.mp hq).1.le) (Nat.cast_nonneg _)
      _ = ((qr.1*qr.2 : ℕ) : ℝ) := by rw [Nat.cast_mul,mul_comm]
      _ ≤ X := hcap
    exact mem_product.mpr ⟨hq,mem_Icc.mpr ⟨hr,Nat.le_floor ((le_div_iff₀ hQR).2 hmul)⟩⟩
  have hCard : S.card ≤ Q*R := by
    refine (card_le_card hS).trans_eq ?_
    rw [card_product,Nat.card_Ioc,Nat.card_Icc]
    congr 1 <;> omega
  calc
    _ ≤ (Q : ℝ)*(R : ℝ) := by exact_mod_cast hCard
    _ ≤ (Q : ℝ)*(X/(Q : ℝ)) := mul_le_mul_of_nonneg_left hR hQR.le
    _ = X := by field_simp [hQR.ne']
end H1Tail.TypeIII
end
/- H1BTypeIIIHardHBTypeIFull -/
section
noncomputable section
open Filter Finset
open MathlibNt.AnalyticNumberTheory.LargeSieve.LiLiuPrereqFouvry
open scoped BigOperators Classical Topology
namespace H1Tail.TypeIII
private theorem typeI_tau_pow_subpower (b : ℕ) {K : ℝ} (hK : 0 < K) :
    ∃ C > 0, ∀ {x : ℝ}, 1 ≤ x → ∀ {n : ℕ}, 0 < n → (n : ℝ) ≤ K*x →
      (n.divisors.card : ℝ)^b ≤ C*x^(1/100 : ℝ) := by
  by_cases hb : b = 0
  · subst b
    refine ⟨1,zero_lt_one,?_⟩
    intro x hx n hn hnx
    simpa only [pow_zero,one_mul] using Real.one_le_rpow hx (by norm_num : (0 : ℝ) ≤ 1/100)
  · obtain ⟨C,hC,h⟩ := fouvryTau_log_rpow_of_cap 2 0
      (A := (b : ℝ)) (ε := 1/100) (K := K) (d := 1)
      (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hb)) (by norm_num) hK zero_le_one
    refine ⟨C,hC,?_⟩
    intro x hx n hn hnx
    have hnx' : (n : ℝ) ≤ K*x^(1 : ℝ) := by simpa only [Real.rpow_one] using hnx
    simpa only [fouvryTau_two,Real.rpow_natCast,pow_zero,mul_one] using h hx hn hnx'
private theorem typeI_shortEnvelope_of_log {x : ℝ} (hx : 2 ≤ x)
    (hlog : 1 ≤ Real.log x) (P : ℕ) (j : Fin 6)
    {i : ℕ} (hi : i < 2*(j.val+1)) {m : ℕ} (hm : 0 < m) (hmx : (m : ℝ) ≤ 2*x) :
    let fs := hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j
    ‖hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
        roughCoprimeWeight P m‖ ≤
      (20*3^11 : ℝ)*(Real.log x)^11*(m.divisors.card : ℝ)^11 := by
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have hL : 1+Real.log (2*x) ≤ 3*Real.log x := by
    rw [Real.log_mul (by norm_num) hx₀.ne']
    linarith only [hlog,hlog2]
  have hL₀ : 0 ≤ 1+Real.log (2*x) := by
    linarith only [Real.log_nonneg (show 1 ≤ 2*x by linarith)]
  refine (hardHBTypeI_shortCoefficient_norm_le hx₁ P j hi hm hmx).trans ?_
  calc
    _ ≤ 20*((3*Real.log x)*(m.divisors.card : ℝ))^11 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)) _) (by norm_num)
    _ = _ := by rw [mul_pow, mul_pow]; ring
private theorem typeI_shortEnvelope_subpower :
    ∃ C > 0, ∀ {x : ℝ}, 2 ≤ x → ∀ (P : ℕ) (j : Fin 6)
      (i : ℕ) (hi : i < 2*(j.val+1)), ∀ {m : ℕ}, 0 < m → (m : ℝ) ≤ 2*x →
      let fs := hardHBOrderedFunctions ⌊(2*x)^(1/6 : ℝ)⌋₊ j
      ‖hardHBOrderedSign j * ((fs.take i).prod * (fs.drop (i+1)).prod) m *
        roughCoprimeWeight P m‖ ≤ C*x^(1/100 : ℝ) := by
  obtain ⟨C,hC,h⟩ := fouvryTau_log_rpow_of_cap 2 11 (A := ((11 : ℕ) : ℝ)) (ε := 1/100)
    (K := 2) (d := 1) (by norm_num) (by norm_num) (by norm_num) zero_le_one
  refine ⟨20*2^11*C,by positivity,?_⟩
  intro x hx P j i hi m hm hmx
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hlog2 := Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx
  have hL : 1+Real.log (2*x) ≤ 2*(1+Real.log x) := by
    rw [Real.log_mul (by norm_num) hx₀.ne']
    linarith only [hlog2]
  have hL₀ : 0 ≤ 1+Real.log (2*x) := by
    linarith only [Real.log_nonneg (show 1 ≤ 2*x by linarith)]
  have hmx' : (m : ℝ) ≤ 2*x^(1 : ℝ) := by simpa only [Real.rpow_one] using hmx
  have hb : (m.divisors.card : ℝ)^11*(1+Real.log x)^11 ≤ C*x^(1/100 : ℝ) := by
    simpa only [fouvryTau_two,Real.rpow_natCast] using h hx₁ hm hmx'
  refine (hardHBTypeI_shortCoefficient_norm_le hx₁ P j hi hm hmx).trans ?_
  calc
    _ ≤ 20*((2*(1+Real.log x))*(m.divisors.card : ℝ))^11 :=
      mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
        (mul_le_mul_of_nonneg_right hL (Nat.cast_nonneg _)) _) (by norm_num)
    _ = (20*2^11)*((m.divisors.card : ℝ)^11*(1+Real.log x)^11) := by
      rw [mul_pow,mul_pow]
      ring
    _ ≤ (20*2^11)*(C*x^(1/100 : ℝ)) := mul_le_mul_of_nonneg_left hb (by norm_num)
    _ = _ := by ring
private theorem typeI_sum_slots_norm_le {f : (j : Fin 6) →
    (Ico (j.val+1) (2*(j.val+1)) : Finset ℕ) → ℂ} {U : ℝ} (hU : 0 ≤ U)
    (hf : ∀ j i, ‖f j i‖ ≤ U) :
    ‖∑ j : Fin 6, ∑ i ∈ (Ico (j.val+1) (2*(j.val+1))).attach, f j i‖ ≤ 36*U := by
  have hcard (j : Fin 6) :
      ((Ico (j.val+1) (2*(j.val+1))).attach.card : ℝ) ≤ 6 := by
    rw [Finset.card_attach,Nat.card_Ico]
    exact_mod_cast (show 2*(j.val+1)-(j.val+1) ≤ 6 by have hj := j.isLt; omega)
  calc
    _ ≤ ∑ j : Fin 6, ∑ i ∈ (Ico (j.val+1) (2*(j.val+1))).attach, ‖f j i‖ :=
      (norm_sum_le _ _).trans (sum_le_sum fun _ _ => norm_sum_le _ _)
    _ ≤ ∑ j : Fin 6, ∑ _i ∈ (Ico (j.val+1) (2*(j.val+1))).attach, U :=
      sum_le_sum fun j _ => sum_le_sum fun i _ => hf j i
    _ ≤ ∑ _j : Fin 6, 6*U := by
      apply sum_le_sum
      intro j _
      rw [sum_const,nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hcard j) hU
    _ = _ := by simp [nsmul_eq_mul]; ring
section
theorem eventually_hardHBSiftedPrefixTypeI_logSaving
    (A b : ℕ) {K₀ : ℝ} (hK₀ : 0 < K₀) :
    ∃ C > 0, ∀ᶠ x : ℝ in atTop,
      ∀ {Tag Short : Type*} (Y a κ θ : ℝ) (B : HardHBOriginalLogBox Tag Short),
        x ≤ Y → Y ≤ 2*x → 0 ≤ a → a ≤ 2/5 → a+θ ≤ 14/15 →
        ((B.modulusPairs x).card : ℝ) ≤ K₀*x^θ →
        (∀ qr ∈ B.modulusPairs x, 0 < qr.1*qr.2 ∧ Nat.Coprime 2 (qr.1*qr.2) ∧
          ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x ∧
          ‖B.modulusCoefficient x qr‖ ≤ K₀*((qr.1*qr.2).divisors.card : ℝ)^b) →
        ‖hardHBSiftedPrefixPiece x Y B (fun n _ l =>
          ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x a κ n) l).Nonempty ∧
            hardHBTypeIDominant (hardHBTriageCuts x a κ n) l)‖ ≤ C*x/(Real.log x)^A := by
  let η : ℝ := 1/100
  let C₀ := K₀*(20*3^12)
  have hC₀ : 0 ≤ C₀ := by dsimp [C₀]; positivity
  obtain ⟨CE,hCE,herror⟩ :=
    eventually_hardHBTypeI_groupedRough_logSaving η (by norm_num [η]) A 11 b 12 hC₀
  obtain ⟨Cw,hCw,hwPow⟩ := typeI_tau_pow_subpower b (K := 4) (by norm_num)
  obtain ⟨Cm,hCm,hmPow⟩ := typeI_shortEnvelope_subpower
  let K := K₀+2+K₀*Cw+Cm+12
  have hK : 0 < K := by dsimp [K]; positivity
  obtain ⟨CT,hCT,htruncated⟩ := tailTypeI_grouped_logSaving_uniform hK A 1
  refine ⟨36*(CT+CE),by positivity,?_⟩
  filter_upwards [herror,eventually_ge_atTop (32 : ℝ),
    Real.tendsto_log_atTop.eventually_ge_atTop (1 : ℝ)] with x hE hx hlog
  intro Tag Short Y a κ θ B hxy hY ha ha' hBudget hCount hData
  let P := roughSiftingPrimeProduct (roughSiftingThreshold x)
  let D := ⌊x^η⌋₊
  let W := B.modulusPairs x
  let c := B.modulusCoefficient x
  let M := Icc 1 ⌊(2*x)^a⌋₊
  let y := ⌊(2*x)^(1/6 : ℝ)⌋₊
  have hx₂ : 2 ≤ x := by linarith
  have hx₀ : 0 < x := by linarith
  have hx₁ : 1 ≤ x := by linarith
  have hx' : 1 < x := by linarith
  have hP : P ≠ 0 := by
    apply ne_of_gt
    unfold P roughSiftingPrimeProduct
    exact prod_pos fun p hp => (AnalyticNumberTheory.Mertens.mem_primesUpTo.mp (mem_filter.mp hp).1).1.pos
  have hMval (m : ℕ) (hm : m ∈ M) : 0 < m ∧ (m : ℝ) ≤ 2*x := by
    have hpow : (2*x)^a ≤ 2*x := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (show 1 ≤ 2*x by linarith) (show a ≤ 1 by linarith)
    have hFloor := Nat.floor_le (Real.rpow_nonneg (show 0 ≤ 2*x by positivity) a)
    exact ⟨(mem_Icc.mp hm).1,((Nat.cast_le.mpr (mem_Icc.mp hm).2).trans hFloor).trans hpow⟩
  have hMc : (M.card : ℝ) ≤ K*x^a := by
    have h2a : (2 : ℝ)^a ≤ 2 := by
      simpa only [Real.rpow_one] using
        Real.rpow_le_rpow_of_exponent_le (by norm_num : (1 : ℝ) ≤ 2) (show a ≤ 1 by linarith)
    calc
      _ = (⌊(2*x)^a⌋₊ : ℝ) := by simp [M,Nat.card_Icc]
      _ ≤ (2*x)^a := Nat.floor_le (Real.rpow_nonneg (by positivity) _)
      _ = (2 : ℝ)^a*x^a := Real.mul_rpow (by norm_num) hx₀.le
      _ ≤ _ := mul_le_mul_of_nonneg_right (h2a.trans (by
        dsimp [K]
        linarith only [hK₀, hCm, mul_nonneg hK₀.le hCw.le])) (by positivity)
  have hw (qr : ℕ × ℕ) (hq : qr ∈ W) : ‖c qr‖ ≤ K*x^η := by
    obtain ⟨hp,ho,hcap,hc⟩ := hData qr hq
    have hK' : K₀*Cw ≤ K := by dsimp [K]; linarith
    calc
      _ ≤ K₀*((qr.1*qr.2).divisors.card : ℝ)^b := hc
      _ ≤ K₀*(Cw*x^η) := mul_le_mul_of_nonneg_left (hwPow hx₁ hp hcap) hK₀.le
      _ = (K₀*Cw)*x^η := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right hK' (by positivity)
  have hWc : (W.card : ℝ) ≤ K*x^θ := by
    have hK' : K₀ ≤ K := by dsimp [K]; linarith [mul_nonneg hK₀.le hCw.le]
    exact hCount.trans (mul_le_mul_of_nonneg_right hK' (by positivity))
  have hWmod (qr : ℕ × ℕ) (hq : qr ∈ W) :
      0 < qr.1*qr.2 ∧ ((qr.1*qr.2 : ℕ) : ℝ) ≤ 4*x :=
    ⟨(hData qr hq).1,(hData qr hq).2.2.1⟩
  rw [hardHBSiftedPrefixPiece_typeI_eq_grouped hx hxy hY ha ha']
  have hSlot (j : Fin 6) (i : (Ico (j.val+1) (2*(j.val+1)) : Finset ℕ)) :
      ‖∑ qr ∈ W, c qr * (hardHBTypeIGroupedSlot x Y a j i.1 (mem_Ico.mp i.2).2 qr.1 qr.2 : ℂ)‖ ≤
        (CT+CE)*x/(Real.log x)^A := by
    have hi := (mem_Ico.mp i.2).2
    have hfree := (mem_Ico.mp i.2).1
    let fs := hardHBOrderedFunctions y j
    let L := fs[i.1]'(by simpa only [fs,hardHBOrderedFunctions_length] using hi)
    let β (m : ℕ) : ℂ := (hardHBOrderedSign j * ((fs.take i.1).prod *
      (fs.drop (i.1+1)).prod) m * roughCoprimeWeight P m : ℝ)
    let f (n : ℕ) : ℂ := (L n : ℝ)
    let V (qr : ℕ × ℕ) (m : ℕ) := hardHBTypeIAxisDomain x Y a qr.1 m 1
    let R (qr : ℕ × ℕ) (n : ℕ) : ℂ := (hardHBPrimeDiscrepancy (qr.1*qr.2) n : ℝ)
    let T (qr : ℕ × ℕ) (m : ℕ) :=
      ∑ n ∈ V qr m, (roughTruncatedWeight P D n : ℂ)*f n*R qr (m*n)
    let E := ∑ qr ∈ W, ∑ m ∈ M, ∑ n ∈ V qr m, (c qr*β m*f n*R qr (m*n))*
      ((roughCoprimeWeight P n : ℂ)-(roughTruncatedWeight P D n : ℂ))
    have hβ (m : ℕ) (hm : m ∈ M) : ‖β m‖ ≤ K*x^η := by
      have he := hmPow hx₂ P j i.1 hi (hMval m hm).1 (hMval m hm).2
      have hK' : Cm ≤ K := by dsimp [K]; linarith [mul_nonneg hK₀.le hCw.le]
      exact (show ‖β m‖ ≤ Cm*x^η from by
        simpa only [β, fs, y, η, Complex.norm_real] using he).trans
        (mul_le_mul_of_nonneg_right hK' (by positivity))
    have hT (qr : ℕ × ℕ) (hq : qr ∈ W) (m : ℕ) (hm : m ∈ M) :
        ‖T qr m‖ ≤ K*x^η*(1+Real.log x)^1 := by
      have he := hardHBTypeI_freeTruncatedAxis_norm_le (η := η) hx₂ hY ha
        (by norm_num [η]) (by norm_num [η]) qr.1 qr.2 P (hMval m hm).1 hP
        (hData qr hq).1 (hData qr hq).2.1 y j hi hfree
      have hK' : (12 : ℝ) ≤ K := by
        dsimp [K]
        linarith [mul_nonneg hK₀.le hCw.le]
      have hb : ‖T qr m‖ ≤ 12*x^η*(1+Real.log x) := he
      exact hb.trans (by
        rw [pow_one]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hK' (by positivity)) (by positivity))
    have hTb : ‖∑ qr ∈ W, ∑ m ∈ M, c qr*β m*T qr m‖ ≤ CT*x/(Real.log x)^A :=
      actualSmoothWeighted_unshift_log hx' hCT.le A
        (htruncated hx₁ hBudget W M c β T hWc hMc hw hβ hT)
    have hEnv (qr : ℕ × ℕ) (hq : qr ∈ W) (m : ℕ) (hm : m ∈ M)
        (n : ℕ) (hn : n ∈ V qr m) :
        ‖c qr*β m*f n‖ ≤ (C₀*(Real.log x)^12)*((m*n).divisors.card : ℝ)^11*
          ((qr.1*qr.2).divisors.card : ℝ)^b := by
      have hn' : n ∈ Icc 1 ⌊2*x⌋₊ := (mem_filter.mp hn).1
      have hnp : 0 < n := (mem_Icc.mp hn').1
      have hnx : (n : ℝ) ≤ 2*x :=
        (Nat.cast_le.mpr (mem_Icc.mp hn').2).trans (Nat.floor_le (by positivity))
      have hcard : (m.divisors.card : ℝ) ≤ ((m*n).divisors.card : ℝ) := by
        exact_mod_cast card_le_card (Nat.divisors_subset_of_dvd
          (Nat.mul_pos (hMval m hm).1 hnp).ne' (dvd_mul_right m n))
      have hβ' : ‖β m‖ ≤ (20*3^11 : ℝ)*(Real.log x)^11*(m.divisors.card : ℝ)^11 := by
        simpa only [β, fs, y, Complex.norm_real] using
          typeI_shortEnvelope_of_log hx₂ hlog P j hi (hMval m hm).1 (hMval m hm).2
      have hβ'' : ‖β m‖ ≤ (20*3^11 : ℝ)*(Real.log x)^11*((m*n).divisors.card : ℝ)^11 :=
        hβ'.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Nat.cast_nonneg _) hcard _) (by positivity))
      have hf : ‖f n‖ ≤ 3*Real.log x := by
        have hSlot : L = (ArithmeticFunction.zeta : ArithmeticFunction ℝ) ∨ L = ArithmeticFunction.log :=
          hardHBTypeI_freeFunction y j hi hfree
        rcases hSlot with hζ | hLog
        · simp only [f, hζ, ArithmeticFunction.natCoe_apply,
            ArithmeticFunction.zeta_apply_ne hnp.ne', Nat.cast_one, Complex.ofReal_one, norm_one]
          linarith only [hlog]
        · simp only [f, hLog, ArithmeticFunction.log_apply, Complex.norm_of_nonneg (Real.log_natCast_nonneg n)]
          have hlogn := Real.log_le_log (Nat.cast_pos.mpr hnp) hnx
          rw [Real.log_mul (by norm_num) hx₀.ne'] at hlogn
          linarith only [hlogn,hlog,Real.log_le_log (by norm_num : (0 : ℝ) < 2) hx₂]
      rw [norm_mul,norm_mul]
      calc
        _ ≤ (K₀*((qr.1*qr.2).divisors.card : ℝ)^b)*
            ((20*3^11 : ℝ)*(Real.log x)^11*((m*n).divisors.card : ℝ)^11)*(3*Real.log x) :=
          mul_le_mul (mul_le_mul (hData qr hq).2.2.2 hβ'' (norm_nonneg _) (by positivity))
            hf (norm_nonneg _) (by positivity)
        _ = _ := by rw [show (12 : ℕ) = 11+1 by decide,pow_add,pow_one]; dsimp [C₀]; ring
    have hEb : ‖E‖ ≤ CE*x/(Real.log x)^A :=
      hE Y a hY W M c β f (fun m hm => (hMval m hm).1) hWmod hEnv
    have hGrouped : (∑ qr ∈ W, c qr *
        (hardHBTypeIGroupedSlot x Y a j i.1 hi qr.1 qr.2 : ℂ)) =
        ∑ qr ∈ W, ∑ m ∈ M, c qr*β m*
          ∑ n ∈ V qr m, (roughCoprimeWeight P n : ℂ)*f n*R qr (m*n) := by
      apply sum_congr rfl
      intro qr _
      simp only [hardHBTypeIGroupedSlot, Complex.ofReal_sum, Complex.ofReal_mul, M, β, f, R, V, L, fs, y, P,
        mul_sum, mul_assoc]
    have hSplit : (∑ qr ∈ W, ∑ m ∈ M, c qr*β m*
        ∑ n ∈ V qr m, (roughCoprimeWeight P n : ℂ)*f n*R qr (m*n)) =
        (∑ qr ∈ W, ∑ m ∈ M, c qr*β m*T qr m)+E := by
      simp only [T,E,mul_sum]
      simp only [← sum_add_distrib]
      apply sum_congr rfl
      intro qr _
      apply sum_congr rfl
      intro m _
      apply sum_congr rfl
      intro n _
      ring
    rw [hGrouped,hSplit]
    exact ((norm_add_le _ _).trans (add_le_add hTb hEb)).trans_eq (by ring)
  exact (typeI_sum_slots_norm_le (by positivity) hSlot).trans_eq (by ring)
end
end H1Tail.TypeIII
end
end
/- H1WuPrimeBox -/
section
noncomputable section
open Finset Filter Real H1AWu H1Transfer H1ShellCounts TwinH2
open MathlibNt.SieveTheory.LiLiuPrereqWF H1Tail.TypeIII
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def κ : ℝ := 1/2000000
theorem κ_pos : 0 < κ := by norm_num [κ]
def cutoff (x : ℝ) (j : ℕ) := min (2/5) (wuTailBoxExponent x (2^j)+κ/50)
def marks (A : Band) (x : ℝ) (j : ℕ) :=
  (Uniform.box x A.a A.b).filter (fun q => hardHBWuFirstDyadicIndex q = j)
def residual (A : Band) (x : ℝ) :=
  (Icc 1 ⌊x^(Uniform.level A.a)⌋₊).filter (fun d => d.Coprime 2)
def pairs (A : Band) (x : ℝ) (j : ℕ) := marks A x j ×ˢ residual A x
def code : (ℕ × ℕ) ↪ HardHBOriginalMarkedSieveTag 0 where
  toFun p := (p.1,[],fun _ => 1,p.2)
  inj' := by
    intro a b h
    exact congrArg (fun p : HardHBOriginalMarkedSieveTag 0 => (p.1,p.2.2.2)) h
def block (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    HardHBOriginalLogBox (HardHBOriginalMarkedSieveTag 0) (HardHBOrderSixShort o) where
  lo := fun _ => ⌊x^(1-2*cutoff x j)⌋₊
  hi := fun _ => ⌊2*x⌋₊
  weak := ∅
  strict := ∅
  logAxis := 2
  tags := (pairs A x j).map code
  mark := Prod.fst
  extra := fun _ => 1
  sieve := fun p => p.2.2.2
  sieveWeight := fun p => (f p.2.2.2 : ℂ)
  shorts := (hardHBOrderShortCoordinates x κ o).filter
    (fun s => hardHBOrderSixShortProduct s ∈ Icc 1 ⌊x^κ⌋₊)
  shortProduct := hardHBOrderSixShortProduct
  shortWeight := hardHBOrderSixShortWeight ⌊(2*x)^(1/6 : ℝ)⌋₊
variable {A : Band} {x : ℝ} {j : ℕ} {f : ArithmeticFunction ℝ} {o : Fin 4}
theorem mark_data {q : ℕ} (h : q ∈ marks A x j) :
    q ∈ tailPrimeBand x ∧ hardHBWuInteriorMark x q ∧
    q ∈ Ioc (2^j) (2*2^j) ∧ A.a < wuMarkExponent x q ∧ wuMarkExponent x q ≤ A.b := by
  obtain ⟨hq,he⟩ := mem_filter.mp h
  obtain ⟨hin,hl,hr⟩ := mem_filter.mp hq
  obtain ⟨ht,h₃,h₅⟩ := mem_filter.mp hin
  have hp := (mem_filter.mp ht).2.1
  refine ⟨ht,⟨h₅,h₃⟩,he ▸ hardHBWuFirstDyadicIndex_mem hp.two_le,?_,?_⟩
  · simpa [Uniform.markTime,chenAngle,wuMarkExponent] using hl
  · simpa [Uniform.markTime,chenAngle,wuMarkExponent] using hr
theorem tag_set (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    (block A x j f o).tailTags x = (pairs A x j).map code := by
  refine filter_eq_self.mpr ?_
  intro p hp
  obtain ⟨r,hr,rfl⟩ := mem_map.mp hp
  exact (mark_data (mem_product.mp hr).1).1
theorem decode (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) (p : ℕ × ℕ) :
    (block A x j f o).modulusPair (code p) = p := by
  change (p.1,1*p.2) = p
  simp
theorem pair_set (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    (block A x j f o).modulusPairs x = pairs A x j := by
  rw [HardHBOriginalLogBox.modulusPairs,tag_set]
  ext p
  constructor
  · intro hp
    obtain ⟨_,h,rfl⟩ := mem_image.mp hp
    obtain ⟨r,hr,rfl⟩ := mem_map.mp h
    rwa [decode]
  exact fun hp => mem_image.mpr ⟨code p,mem_map.mpr ⟨p,hp,rfl⟩,decode _ _ _ _ _ _⟩
theorem coefficient {p : ℕ × ℕ} (hp : p ∈ (block A x j f o).modulusPairs x) :
    (block A x j f o).modulusCoefficient x p = (f p.2 : ℂ) := by
  rw [pair_set] at hp
  rw [HardHBOriginalLogBox.modulusCoefficient,tag_set]
  have he : ((pairs A x j).map code).filter
      (fun t => (block A x j f o).modulusPair t = p) = {code p} := by
    ext t
    rw [mem_filter,mem_singleton]
    constructor
    · rintro ⟨ht,he⟩
      obtain ⟨r,hr,rfl⟩ := mem_map.mp ht
      rw [decode] at he
      rw [he]
    · rintro rfl
      exact ⟨mem_map.mpr ⟨p,hp,rfl⟩,decode _ _ _ _ _ _⟩
  rw [he,sum_singleton]
  rfl
theorem coefficient_le_one (hf : BoundedOne f) {p : ℕ × ℕ}
    (hp : p ∈ (block A x j f o).modulusPairs x) :
    ‖(block A x j f o).modulusCoefficient x p‖ ≤ 1 := by
  rw [coefficient hp,Complex.norm_real,Real.norm_eq_abs]
  exact hf _
theorem label_data (hx : 32 ≤ x) (A : Band) (j : ℕ) (f : ArithmeticFunction ℝ) (o : Fin 4) :
    let t := wuTailBoxExponent x (2^j)
    originalHardTypeIIILabelData x t (wuCofactorExponent κ t) 2
      ((block A x j f o).modulusPairs x) := by
  intro t p hp
  rw [pair_set] at hp
  obtain ⟨hq,hr⟩ := mem_product.mp hp
  obtain ⟨hb,_,hi,_,hqa⟩ := mark_data hq
  obtain ⟨hpr,h₃,h₅⟩ := (mem_filter.mp hb).2
  obtain ⟨hD,hodd⟩ := mem_filter.mp hr
  have hx₁ : 1 < x := by linarith
  have hu : (p.2 : ℝ) ≤ x^(wuCofactorExponent κ (wuMarkExponent x p.1)) := by
    refine ((Nat.le_floor_iff (rpow_nonneg (zero_lt_one.trans hx₁).le _)).mp
      (mem_Icc.mp hD).2).trans (rpow_le_rpow_of_exponent_le hx₁.le ?_)
    unfold wuCofactorExponent κ Uniform.level
    linarith only [hqa,A.narrow]
  have hq₂ : 2 ≠ p.1 := by
    intro he
    rw [← he] at h₃
    norm_num at h₃
    linarith
  have hq' := (Nat.coprime_primes Nat.prime_two hpr).mpr hq₂
  obtain ⟨hlo,hhi,hweight⟩ := wuTailBoxExponent_label hx₁ (le_refl κ)
    (mem_Ioc.mp hi).1 (mem_Ioc.mp hi).2 h₃.le h₅ hu
  exact ⟨hpr,(mem_Icc.mp hD).1,Nat.coprime_mul_iff_right.mpr ⟨hq',hodd.symm⟩,
    hlo,hhi,hweight.trans (le_mul_of_one_le_left (rpow_nonneg (zero_lt_one.trans hx₁).le _)
      (by norm_num))⟩
theorem first_range {p : ℕ × ℕ} (hp : p ∈ (block A x j f o).modulusPairs x) :
    p.1 ∈ Ioc (2^j) (2*2^j) := by
  rw [pair_set] at hp
  exact (mark_data (mem_product.mp hp).1).2.2.1
end H1Tail.Flow.PrimeBox
end
end
/- H1WuSmallTriple -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
theorem cut_bounds (x : ℝ) (j : ℕ) :
    1/3 ≤ cutoff x j ∧ cutoff x j ≤ 2/5 ∧ cutoff x j ≤ wuTailBoxExponent x (2^j)+κ/25 := by
  obtain ⟨hl,hu⟩ := wuTailBoxExponent_mem x (2^j)
  exact ⟨le_min (by norm_num) (by linarith only [hl,κ_pos]),min_le_left _ _,
    (min_le_right _ _).trans (by linarith only [κ_pos])⟩
end H1Tail.Flow.PrimeBox
end
end
/- H1WuPrefixPieces -/
section
noncomputable section
open Finset Filter Real H1Tail.TypeIII
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology
namespace H1Tail.Flow.PrimeBox
def typeOne (A : Band) (x Y : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) :=
  hardHBSiftedPrefixPiece x Y (block A x j f 0) (fun n _ l =>
    ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x (cutoff x j) κ n) l).Nonempty ∧
      hardHBTypeIDominant (hardHBTriageCuts x (cutoff x j) κ n) l)
section
theorem typeOne_saving (N : ℕ) :
    ∃ C > (0 : ℝ), ∀ᶠ x : ℝ in atTop,
      ∀ (A : Band) (j : ℕ) (f : ArithmeticFunction ℝ), BoundedOne f →
      ∀ Y ∈ Set.Icc x (2*x), ‖typeOne A x Y j f‖ ≤ C*x/(log x)^N := by
  obtain ⟨C,hC,h⟩ := eventually_hardHBSiftedPrefixTypeI_logSaving N 0
    (by norm_num : (0 : ℝ) < 2)
  refine ⟨C,hC,?_⟩
  filter_upwards [h,eventually_ge_atTop (32 : ℝ)] with x h hx
  intro A j f hf Y hY
  let B := block A x j f 0
  let t := wuTailBoxExponent x (2^j)
  let θ := t+wuCofactorExponent κ t
  obtain ⟨ha,ha',ha₀⟩ := cut_bounds x j
  have ht : 1/3 ≤ t ∧ t ≤ 2/5 := wuTailBoxExponent_mem x (2^j)
  have hx₁ : 1 ≤ x := by linarith
  have hx₀ := zero_le_one.trans hx₁
  have hθ : cutoff x j+θ ≤ 14/15 := by
    change cutoff x j ≤ t+κ/25 at ha₀
    unfold θ wuCofactorExponent
    linarith only [ha₀,κ_pos,ht.2]
  have hlabel := label_data hx A j f 0
  refine h Y (cutoff x j) κ θ B hY.1 hY.2 (by linarith only [ha]) ha' hθ ?_ ?_
  · apply tailTypeI_markedPair_card_le_of_first (by positivity) (show 0 < (2^j : ℕ) by positivity)
    intro p hp
    exact ⟨first_range hp,(hlabel p hp).2.1,(hlabel p hp).2.2.2.2.2⟩
  · intro p hp
    obtain ⟨hpr,hr,hodd,_,_,hcap⟩ := hlabel p hp
    have hpow : x^θ ≤ x := by
      simpa only [rpow_one] using rpow_le_rpow_of_exponent_le hx₁
        (show θ ≤ 1 by linarith only [ha,hθ])
    refine ⟨Nat.mul_pos hpr.pos hr,hodd,hcap.trans ?_,?_⟩
    · change 2*x^θ ≤ 4*x
      linarith only [hpow,hx]
    · rw [pow_zero,mul_one]
      exact (coefficient_le_one hf hp).trans (by norm_num)
end
end H1Tail.Flow.PrimeBox
end
end

noncomputable section
open Filter Finset Real H1Tail H1Tail.Flow H1Tail.Flow.PrimeBox H1Tail.TypeIII
open H1ShellCounts H1Transfer TwinH2 H1AWu
open MathlibNt.SieveTheory.LiLiuPrereqWF
open scoped Classical Topology BigOperators

namespace TailLambdaReturn

open Filter Finset Real
open scoped Classical Topology BigOperators ArithmeticFunction.zeta ArithmeticFunction.Moebius

private theorem box_data (x a b : ℝ) :
    Uniform.box x a b =
    (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b) := by
  ext q
  simp only [Uniform.box,tailInteriorPrimeBand,tailPrimeBand,Uniform.markTime,chenAngle,
    one_mul,Finset.mem_filter,and_assoc]

private def kernel (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (k : ℕ) : ℝ :=
  ∑ q ∈ marks A x j, if hardHBSiftedMarkGate k q then
    ∑ d ∈ residual A x, f d*hardHBPrimeDiscrepancy (q*d) k else 0

private theorem kernel_eq (A : Band) (x : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) (k : ℕ) :
    hardHBPrimeKernel ((block A x j f 0).modulusPairs x) ((block A x j f 0).modulusCoefficient x)
      hardHBSiftedMarkGate k = (kernel A x j f k : ℂ) := by
  rw [hardHBPrimeKernel,pair_set,pairs,Finset.sum_product,kernel,Complex.ofReal_sum]
  refine sum_congr rfl fun q hq => ?_
  by_cases h : hardHBSiftedMarkGate k q
  · rw [if_pos h,Complex.ofReal_sum]
    refine sum_congr rfl fun d hd => ?_
    have hm : (q,d) ∈ (block A x j f 0).modulusPairs x := by
      rw [pair_set,pairs]
      exact mem_product.mpr ⟨hq,hd⟩
    rw [if_pos h,coefficient hm,Complex.ofReal_mul]
  · rw [if_neg h,Complex.ofReal_zero]
    exact sum_eq_zero fun _ _ => if_neg h

private theorem rough_product_eq (z : ℝ) :
    roughSiftingPrimeProduct z =
      ((range (⌊z⌋₊+1)).filter (fun p : ℕ => p.Prime ∧ (p:ℝ)<z)).prod id := by
  unfold roughSiftingPrimeProduct AnalyticNumberTheory.Mertens.primesUpTo
  apply Finset.prod_congr
  · ext p
    simp only [mem_filter]
    tauto
  · intro p _
    rfl

private def factorTuples : ℕ → ℕ → Finset (List ℕ) :=
  Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)))

private theorem tuples_eq (m n : ℕ) : hardHBOrderedFactors m n = factorTuples m n := by
  induction m generalizing n with
  | zero => rfl
  | succ m ih =>
    rw [hardHBOrderedFactors]
    change _ = n.divisorsAntidiagonal.biUnion (fun p => (factorTuples m p.2).image (List.cons p.1))
    simp only [ih]

private def longFactorWeight (x : ℝ) (j k : ℕ) : ℝ :=
  let T:=Nat.rec (motive:=fun _=>ℕ→Finset (List ℕ)) (fun n=>if n=1 then {[]} else ∅) (fun _ t n=>n.divisorsAntidiagonal.biUnion (fun p=>(t p.2).image (List.cons p.1)));
  let a':=min (2/5) (min (2/5) (max (1/3) (log ((2^j:ℕ):ℝ)/log x))+1/2000000/50);
  let G:ArithmeticFunction ℝ:=⟨fun n=>if n≤⌊(2*x)^(1/6:ℝ)⌋₊ then (μ:ArithmeticFunction ℝ) n else 0,by simp⟩;
  let B(k:ℕ):=∑ o:Fin 6,∑ L∈(T (2*(o.val+1)) k).filter (fun L=>
  let U:=range L.length;let b':=⌊(k:ℝ)^(1-a')⌋₊;
  ¬(U.powerset.filter (fun I=>⌈(k:ℝ)^a'⌉₊≤I.prod (fun i=>L[i]!)∧I.prod (fun i=>L[i]!)≤b')).Nonempty∧
  ∃ i∈U,b'<L[i]!),
  (![6,-15,20,-15,6,-1]:Fin 6→ℝ) o*((List.replicate (o.val+1) G++List.replicate o.val (ζ:ArithmeticFunction ℝ)++[ArithmeticFunction.log]).zipWith
  (fun (g:ArithmeticFunction ℝ) p=>g p) L).prod;
  
  B k

private theorem longWeight_eq (x : ℝ) (j k : ℕ) :
    (∑ o : Fin 6, ∑ a ∈ (hardHBOrderedOrderSupport k o).filter (fun l =>
      ¬(hardHBTypeIIBalancedSubsets (hardHBTriageCuts x (cutoff x j) κ k) l).Nonempty ∧
        hardHBTypeIDominant (hardHBTriageCuts x (cutoff x j) κ k) l),
      hardHBOrderedCoeff ⌊(2*x)^(1/6:ℝ)⌋₊ o a) = longFactorWeight x j k := by
  unfold longFactorWeight
  refine sum_congr rfl fun o _ => sum_congr ?_ fun _ _ => rfl
  ext l
  simp only [mem_filter,hardHBOrderedOrderSupport,tuples_eq,factorTuples,
    hardHBTypeIIBalancedSubsets,hardHBTypeIDominant,hardHBTriageCuts,
    hardHBIndexedProduct,hardHBFactorAt,cutoff,wuTailBoxExponent,wuMarkExponent,κ] <;> rfl

private theorem typeOne_eq (A : Band) (x y : ℝ) (j : ℕ) (f : ArithmeticFunction ℝ) :
    typeOne A x y j f =
      Complex.ofReal (∑ k ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k =>
        k.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))),
        longFactorWeight x j k*kernel A x j f k) := by
  rw [typeOne,hardHBSiftedPrefixPiece,Complex.ofReal_sum,Finset.sum_filter]
  refine sum_congr rfl fun k _ => ?_
  by_cases h : k.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))
  · simp only [roughCoprimeWeight,if_pos h,mul_one,kernel_eq,← Finset.sum_mul,
      ← Complex.ofReal_sum,Complex.ofReal_mul]
    apply congrArg (fun v : ℝ => (v : ℂ) * (kernel A x j f k : ℂ))
    refine Eq.trans ?_ (longWeight_eq x j k)
    refine sum_congr rfl fun o _ => sum_congr ?_ (fun _ _ => rfl)
    ext l
    simp only [mem_filter] <;> rfl
  · simp only [roughCoprimeWeight,if_neg h,mul_zero,Complex.ofReal_zero,zero_mul,Finset.sum_const_zero]

private theorem compare (A : Band) (x y : ℝ) (j : ℕ) (w : ArithmeticFunction ℝ) (W : ℕ → ℝ) :
    (∑ k ∈ (Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k =>
      k.Coprime (roughSiftingPrimeProduct (roughSiftingThreshold x))), W k*kernel A x j w k) =
    (let a := A.a; let b := A.b; let l := (2-4*a)/3-1/1000000;
     let S := (Icc 0 ⌊2*x+2⌋₊).filter (fun q:ℕ=>q.Prime∧x<(q:ℝ)^3∧(q:ℝ)^5≤(2*x)^2∧(2*x < (q:ℝ)^3)∧((q:ℝ)^5≤x^2)∧a<log (q:ℝ)/log x∧log (q:ℝ)/log x≤b);
     let z:=x^(1/log (log x));
     let P:=((range (⌊z⌋₊+1)).filter (fun p:ℕ=>p.Prime∧(p:ℝ)<z)).prod id;
     let K(k:ℕ):=∑ q∈S.filter (fun q=>Nat.log 2 (q-1)=j),if q^5≤k^2∧k<q^3 then
     ∑ d∈(Icc 1 ⌊x^l⌋₊).filter (fun d=>d.Coprime 2),
     w d*((if q*d∣k+2 then (1:ℝ) else 0)-(if k.Coprime (q*d) then ((q*d).totient:ℝ)⁻¹ else 0))
     else 0;
     
     ∑ k∈(Ioc ⌊x⌋₊ ⌊y⌋₊).filter (fun k=>k.Coprime P),W k*K k) := by
  simp only [kernel,marks,box_data,H1Tail.Flow.PrimeBox.residual,Uniform.level,
    rough_product_eq,roughSiftingThreshold,hardHBWuFirstDyadicIndex,
    hardHBSiftedMarkGate,hardHBPrimeDiscrepancy,Finset.filter_filter]
  refine sum_congr rfl fun k _ => ?_
  apply congrArg (fun weight : ℝ => W k * weight)
  refine sum_congr rfl fun q _ => ?_
  refine ite_congr rfl (fun _ => ?_) (fun _ => rfl)
  refine sum_congr rfl fun d _ => ?_
  apply congrArg (fun value : ℝ => w d * value)
  exact congrArg₂ (fun left right : ℝ => left - right)
    (ite_cond_congr rfl) (ite_cond_congr rfl)
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem checkedLongFactor : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := by
  intro a b ha hab he hn
  let A : Band := ⟨a,b,ha,hab,he.trans (by norm_num),hn⟩
  obtain ⟨C,hC,hh⟩ := typeOne_saving 3
  refine ⟨C,hC,?_⟩
  filter_upwards [hh] with x hx
  dsimp only
  intro w hw j y hy
  have h := hx A j w hw y hy
  rw [typeOne_eq,Complex.norm_real,Real.norm_eq_abs] at h
  rw [compare A x y j w] at h
  simpa only [longFactorWeight,A] using h

end TailLambdaReturn

theorem OMA.solution : OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1.H1 := TailLambdaReturn.checkedLongFactor

/-
                                 Apache License
                           Version 2.0, January 2004
                        http://www.apache.org/licenses/

   TERMS AND CONDITIONS FOR USE, REPRODUCTION, AND DISTRIBUTION

   1. Definitions.

      "License" shall mean the terms and conditions for use, reproduction,
      and distribution as defined by Sections 1 through 9 of this document.

      "Licensor" shall mean the copyright owner or entity authorized by
      the copyright owner that is granting the License.

      "Legal Entity" shall mean the union of the acting entity and all
      other entities that control, are controlled by, or are under common
      control with that entity. For the purposes of this definition,
      "control" means (i) the power, direct or indirect, to cause the
      direction or management of such entity, whether by contract or
      otherwise, or (ii) ownership of fifty percent (50%) or more of the
      outstanding shares, or (iii) beneficial ownership of such entity.

      "You" (or "Your") shall mean an individual or Legal Entity
      exercising permissions granted by this License.

      "Source" form shall mean the preferred form for making modifications,
      including but not limited to software source code, documentation
      source, and configuration files.

      "Object" form shall mean any form resulting from mechanical
      transformation or translation of a Source form, including but
      not limited to compiled object code, generated documentation,
      and conversions to other media types.

      "Work" shall mean the work of authorship, whether in Source or
      Object form, made available under the License, as indicated by a
      copyright notice that is included in or attached to the work
      (an example is provided in the Appendix below).

      "Derivative Works" shall mean any work, whether in Source or Object
      form, that is based on (or derived from) the Work and for which the
      editorial revisions, annotations, elaborations, or other modifications
      represent, as a whole, an original work of authorship. For the purposes
      of this License, Derivative Works shall not include works that remain
      separable from, or merely link (or bind by name) to the interfaces of,
      the Work and Derivative Works thereof.

      "Contribution" shall mean any work of authorship, including
      the original version of the Work and any modifications or additions
      to that Work or Derivative Works thereof, that is intentionally
      submitted to Licensor for inclusion in the Work by the copyright owner
      or by an individual or Legal Entity authorized to submit on behalf of
      the copyright owner. For the purposes of this definition, "submitted"
      means any form of electronic, verbal, or written communication sent
      to the Licensor or its representatives, including but not limited to
      communication on electronic mailing lists, source code control systems,
      and issue tracking systems that are managed by, or on behalf of, the
      Licensor for the purpose of discussing and improving the Work, but
      excluding communication that is conspicuously marked or otherwise
      designated in writing by the copyright owner as "Not a Contribution."

      "Contributor" shall mean Licensor and any individual or Legal Entity
      on behalf of whom a Contribution has been received by Licensor and
      subsequently incorporated within the Work.

   2. Grant of Copyright License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      copyright license to reproduce, prepare Derivative Works of,
      publicly display, publicly perform, sublicense, and distribute the
      Work and such Derivative Works in Source or Object form.

   3. Grant of Patent License. Subject to the terms and conditions of
      this License, each Contributor hereby grants to You a perpetual,
      worldwide, non-exclusive, no-charge, royalty-free, irrevocable
      (except as stated in this section) patent license to make, have made,
      use, offer to sell, sell, import, and otherwise transfer the Work,
      where such license applies only to those patent claims licensable
      by such Contributor that are necessarily infringed by their
      Contribution(s) alone or by combination of their Contribution(s)
      with the Work to which such Contribution(s) was submitted. If You
      institute patent litigation against any entity (including a
      cross-claim or counterclaim in a lawsuit) alleging that the Work
      or a Contribution incorporated within the Work constitutes direct
      or contributory patent infringement, then any patent licenses
      granted to You under this License for that Work shall terminate
      as of the date such litigation is filed.

   4. Redistribution. You may reproduce and distribute copies of the
      Work or Derivative Works thereof in any medium, with or without
      modifications, and in Source or Object form, provided that You
      meet the following conditions:

      (a) You must give any other recipients of the Work or
          Derivative Works a copy of this License; and

      (b) You must cause any modified files to carry prominent notices
          stating that You changed the files; and

      (c) You must retain, in the Source form of any Derivative Works
          that You distribute, all copyright, patent, trademark, and
          attribution notices from the Source form of the Work,
          excluding those notices that do not pertain to any part of
          the Derivative Works; and

      (d) If the Work includes a "NOTICE" text file as part of its
          distribution, then any Derivative Works that You distribute must
          include a readable copy of the attribution notices contained
          within such NOTICE file, excluding those notices that do not
          pertain to any part of the Derivative Works, in at least one
          of the following places: within a NOTICE text file distributed
          as part of the Derivative Works; within the Source form or
          documentation, if provided along with the Derivative Works; or,
          within a display generated by the Derivative Works, if and
          wherever such third-party notices normally appear. The contents
          of the NOTICE file are for informational purposes only and
          do not modify the License. You may add Your own attribution
          notices within Derivative Works that You distribute, alongside
          or as an addendum to the NOTICE text from the Work, provided
          that such additional attribution notices cannot be construed
          as modifying the License.

      You may add Your own copyright statement to Your modifications and
      may provide additional or different license terms and conditions
      for use, reproduction, or distribution of Your modifications, or
      for any such Derivative Works as a whole, provided Your use,
      reproduction, and distribution of the Work otherwise complies with
      the conditions stated in this License.

   5. Submission of Contributions. Unless You explicitly state otherwise,
      any Contribution intentionally submitted for inclusion in the Work
      by You to the Licensor shall be under the terms and conditions of
      this License, without any additional terms or conditions.
      Notwithstanding the above, nothing herein shall supersede or modify
      the terms of any separate license agreement you may have executed
      with Licensor regarding such Contributions.

   6. Trademarks. This License does not grant permission to use the trade
      names, trademarks, service marks, or product names of the Licensor,
      except as required for reasonable and customary use in describing the
      origin of the Work and reproducing the content of the NOTICE file.

   7. Disclaimer of Warranty. Unless required by applicable law or
      agreed to in writing, Licensor provides the Work (and each
      Contributor provides its Contributions) on an "AS IS" BASIS,
      WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or
      implied, including, without limitation, any warranties or conditions
      of TITLE, NON-INFRINGEMENT, MERCHANTABILITY, or FITNESS FOR A
      PARTICULAR PURPOSE. You are solely responsible for determining the
      appropriateness of using or redistributing the Work and assume any
      risks associated with Your exercise of permissions under this License.

   8. Limitation of Liability. In no event and under no legal theory,
      whether in tort (including negligence), contract, or otherwise,
      unless required by applicable law (such as deliberate and grossly
      negligent acts) or agreed to in writing, shall any Contributor be
      liable to You for damages, including any direct, indirect, special,
      incidental, or consequential damages of any character arising as a
      result of this License or out of the use or inability to use the
      Work (including but not limited to damages for loss of goodwill,
      work stoppage, computer failure or malfunction, or any and all
      other commercial damages or losses), even if such Contributor
      has been advised of the possibility of such damages.

   9. Accepting Warranty or Additional Liability. While redistributing
      the Work or Derivative Works thereof, You may choose to offer,
      and charge a fee for, acceptance of support, warranty, indemnity,
      or other liability obligations and/or rights consistent with this
      License. However, in accepting such obligations, You may act only
      on Your own behalf and on Your sole responsibility, not on behalf
      of any other Contributor, and only if You agree to indemnify,
      defend, and hold each Contributor harmless for any liability
      incurred by, or claims asserted against, such Contributor by reason
      of your accepting any such warranty or additional liability.

   END OF TERMS AND CONDITIONS

   APPENDIX: How to apply the Apache License to your work.

      To apply the Apache License to your work, attach the following
      boilerplate notice, with the fields enclosed by brackets "[]"
      replaced with your own identifying information. (Don't include
      the brackets!)  The text should be enclosed in the appropriate
      comment syntax for the file format. We also recommend that a
      file or class name and description of purpose be included on the
      same "printed page" as the copyright notice for easier
      identification within third-party archives.

   Copyright [yyyy] [name of copyright owner]

   Licensed under the Apache License, Version 2.0 (the "License");
   you may not use this file except in compliance with the License.
   You may obtain a copy of the License at

       http://www.apache.org/licenses/LICENSE-2.0

   Unless required by applicable law or agreed to in writing, software
   distributed under the License is distributed on an "AS IS" BASIS,
   WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
   See the License for the specific language governing permissions and
   limitations under the License.

-/
