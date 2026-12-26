import OMAReductions.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H3_R1
import Mathlib

section H2RotatedEuler

/-! Mertens' second and third estimates with quantitative remainders. -/
-- Credit: @ZJU-LAPUTA
-- The Euler--Maclaurin and Mertens proofs were adapted from PrimeNumberTheoremAnd,
-- version 0f15a38c619298b5cd786d39a84dd4bb8997324c (Apache License 2.0).

section
open Finset Interval MeasureTheory
variable {𝕜 : Type*} [RCLike 𝕜] {f : ℝ → 𝕜} {a b : ℝ}
noncomputable def B1 (x:ℝ):ℝ:=x - ⌊x⌋₊ - 1 / 2
lemma aestronglyMeasurable_B1:AEStronglyMeasurable B1:=by
  unfold B1
  fun_prop
lemma abs_B1_le_half {x:ℝ} (hx:0 ≤ x) : |B1 x| ≤ 1 / 2:=by
  unfold B1
  refine abs_le.mpr ⟨?_, ?_⟩
  · grind [Nat.floor_le hx]
  · grind [Nat.lt_succ_floor x]
lemma integral_deriv_mul_add_const (c:𝕜) (hab:a ≤ b) (h_int:IntervalIntegrable (deriv f) volume a b)
    (hf_diff : ∀ t ∈ Set.Icc a b,DifferentiableAt ℝ f t) :
    ∫ t in a..b,(t + c) * deriv f t = (b + c) * f b - (a + c) * f a - ∫ t in a..b,f t:=by
  rw [← Set.uIcc_of_le hab] at hf_diff
  have : ∀ t ∈ [[a,b]],HasDerivAt (fun (t:ℝ) ↦ t + c) 1 t:=by
    intro t ht
    simp only [hasDerivAt_add_const_iff]
    convert! ContinuousLinearMap.hasDerivAt (RCLike.ofRealCLM (K:=𝕜)) using 1
    simp
  replace hf_diff:=fun t ht ↦ (hf_diff t ht).hasDerivAt
  rw [intervalIntegral.integral_mul_deriv_eq_deriv_mul this hf_diff (by simp) h_int]
  simp
lemma intervalIntegrable_deriv_mul_B1 (ha:0 ≤ a) (hab:a ≤ b) (h_cont:ContinuousOn (deriv f) [[a,b]]) :
    IntervalIntegrable (fun t ↦ deriv f t * B1 t) volume a b:=by
  refine IntervalIntegrable.continuousOn_mul ?_ h_cont
  rw [intervalIntegrable_iff']
  apply MeasureTheory.Measure.integrableOn_of_bounded (by simp) (by unfold B1; fun_prop) (M:=1 / 2)
  filter_upwards [self_mem_ae_restrict (by measurability)] with x hx
  rw [Set.uIcc_of_le hab,Set.mem_Icc] at hx
  norm_cast
  exact abs_B1_le_half (by linarith)
lemma integral_deriv_mul_floor_add_one (ha:0 ≤ a) (hab:a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b,DifferentiableAt ℝ f t) (h_cont:ContinuousOn (deriv f) [[a,b]]) :
    ∫ t in a..b,deriv f t * (⌊t⌋₊ + 1) = (b + 1 / 2) * f b - (a + 1 / 2) * f a - (∫ t in a..b,f t) - ∫ t in a..b,deriv f t * B1 t:=by
  calc
  _ = ∫ t in a..b,(deriv f t * (t + 1 / 2) -deriv f t * B1 t):=by
    congr
    ext
    simp only [B1]
    push_cast
    ring
  _ = (∫ t in a..b,deriv f t * (t + 1 / 2)) - ∫ t in a..b,deriv f t * B1 t:=by
    exact intervalIntegral.integral_sub (ContinuousOn.intervalIntegrable (by fun_prop)) (intervalIntegrable_deriv_mul_B1 ha hab h_cont)
  _ = _ := by
    conv => lhs; arg 1; arg 1; ext; rw [mul_comm]
    rw [integral_deriv_mul_add_const _ hab h_cont.intervalIntegrable hf_diff]
theorem sum_eq_integral_add_integral_deriv (ha:0 ≤ a) (hab:a ≤ b)
    (hf_diff : ∀ t ∈ Set.Icc a b,DifferentiableAt ℝ f t)
    (h_cont:ContinuousOn (deriv f) [[a,b]]) :
    ∑ k ∈ Ioc ⌊a⌋₊ ⌊b⌋₊, f k =
      f a * B1 a - f b * B1 b + (∫ t in a..b,f t) + ∫ t in a..b,deriv f t * B1 t  := by
  have:=sum_mul_eq_sub_sub_integral_mul (fun _ ↦ 1) ha hab hf_diff (Set.uIcc_of_le hab ▸ h_cont).integrableOn_Icc
  simp only [mul_one,sum_const,Nat.card_Icc,tsub_zero,nsmul_eq_mul,Nat.cast_add,
    Nat.cast_one] at this
  rw [this, ← intervalIntegral.integral_of_le hab]
  rw [integral_deriv_mul_floor_add_one ha hab hf_diff h_cont]
  unfold B1
  push_cast
  ring
end

theorem Filter.EventuallyEq.iff_eventually {α:Type _} {β:Type _} {l:Filter α} {f g:α → β}:f =ᶠ[l] g ↔ ∀ᶠ (x:α) in l,f x = g x:=by rfl
namespace Real
open Filter Asymptotics
theorem inv_log_eq_o_one:(fun x ↦ 1 / log x) =o[atTop] (fun _ ↦ (1:ℝ)):=by
    rw [isLittleO_one_iff]
    convert tendsto_log_atTop.inv_tendsto_atTop using 1
    ext; simp
end Real
section Issue1584
open MeasureTheory Set Filter Topology
private lemma integrableOn_log_mul_exp_neg :
    IntegrableOn (fun v:ℝ => Real.log v * Real.exp (-v)) (Ioi 0):=by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one' ℝ),integrableOn_union]
  constructor
  ·
    have hlog:IntegrableOn (fun v:ℝ => Real.log v) (Ioc 0 1) volume:=by
      have:=(intervalIntegral.intervalIntegrable_log' (a:=0) (b:=1))
      rwa [intervalIntegrable_iff_integrableOn_Ioc_of_le (zero_le_one' ℝ)] at this
    apply Integrable.mono' hlog.norm
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioc] with v hv
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      have h1 : |Real.exp (-v)| = Real.exp (-v):=abs_of_pos (Real.exp_pos _)
      have h2:Real.exp (-v) ≤ 1:=Real.exp_le_one_iff.mpr (by linarith [hv.1])
      rw [h1]
      nlinarith [abs_nonneg (Real.log v),Real.exp_pos (-v)]
  ·
    have hexp:IntegrableOn (fun v:ℝ => (2:ℝ) * Real.exp ((-1/2) * v)) (Ioi 1) volume:=by
      exact (integrableOn_exp_mul_Ioi (by norm_num:(-1/2:ℝ) < 0) 1).const_mul 2
    apply Integrable.mono' hexp
    · apply (Measurable.aestronglyMeasurable ?_)
      exact (Real.measurable_log.mul (Real.measurable_exp.comp measurable_neg))
    · filter_upwards [self_mem_ae_restrict measurableSet_Ioi] with v hv
      have hv1:(1:ℝ) ≤ v:=le_of_lt hv
      have hvpos:(0:ℝ) < v:=by linarith
      rw [norm_mul,Real.norm_eq_abs,Real.norm_eq_abs]
      have hlogabs : |Real.log v| = Real.log v :=
        abs_of_nonneg (Real.log_nonneg hv1)
      have hexpabs : |Real.exp (-v)| = Real.exp (-v):=abs_of_pos (Real.exp_pos _)
      rw [hlogabs,hexpabs]
      have hlogv:Real.log v ≤ v:=(Real.log_le_sub_one_of_pos hvpos).trans (by linarith)
      have hvexp:v ≤ 2 * Real.exp (v/2):=by
        have:=Real.add_one_le_exp (v/2)
        nlinarith [Real.exp_pos (v/2)]
      have hstep:Real.log v * Real.exp (-v) ≤ 2 * Real.exp (v/2) * Real.exp (-v):=by
        apply mul_le_mul_of_nonneg_right (hlogv.trans hvexp) (le_of_lt (Real.exp_pos _))
      have heq:2 * Real.exp (v/2) * Real.exp (-v) = 2 * Real.exp ((-1/2) * v):=by
        rw [mul_assoc, ← Real.exp_add]
        ring_nf
      rw [heq] at hstep
      exact hstep
private lemma integral_log_mul_exp_neg_eq_deriv_Gamma :
    ∫ t in Ioi (0:ℝ),Real.log t * Real.exp (-t) = deriv Real.Gamma 1:=by
  set I:ℝ := ∫ t in Ioi (0:ℝ),Real.log t * Real.exp (-t) with hI
  have h1:=Complex.hasDerivAt_GammaIntegral (s:=(1:ℂ)) (by norm_num)
  have hval:(∫ t:ℝ in Ioi 0,(↑t:ℂ) ^ ((1:ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t))))
      = (I:ℂ):=by
    have key : ∀ t:ℝ,(↑t:ℂ) ^ ((1:ℂ) - 1) * (↑(Real.log t) * ↑(Real.exp (-t)))
        = ((Real.log t * Real.exp (-t):ℝ):ℂ):=by
      intro t
      rw [sub_self,Complex.cpow_zero,one_mul,Complex.ofReal_mul]
    simp_rw [key]
    rw [integral_complex_ofReal,hI]
  rw [hval] at h1
  have h2:HasDerivAt Complex.Gamma (I:ℂ) 1:=by
    apply h1.congr_of_eventuallyEq
    filter_upwards [(isOpen_lt continuous_const Complex.continuous_re).mem_nhds
      (show (0:ℝ) < (1:ℂ).re by norm_num)] with z hz
    exact Complex.Gamma_eq_integral hz
  have h3:=h2.real_of_complex
  have h4:HasDerivAt Real.Gamma I 1:=by
    have hcongr:(fun x:ℝ => (Complex.Gamma ↑x).re) = Real.Gamma:=by
      funext x
      rw [Complex.Gamma_ofReal,Complex.ofReal_re]
    rw [hcongr,Complex.ofReal_re] at h3
    exact h3
  rw [← h4.deriv]
private theorem mul_integ_log_log_eq_aux (s:ℝ) (hs:1 < s) :
    (s - 1) * ∫ x in Ioi (1:ℝ),Real.log (Real.log x) * x ^ (-s) =
      - Real.log (s - 1) + deriv Real.Gamma 1:=by
  have hs0:0 < s - 1:=by linarith
  set f:ℝ → ℝ:=fun x => (s - 1) * Real.log x with hf_def
  set f':ℝ → ℝ:=fun x => (s - 1) / x with hf'_def
  set g:ℝ → ℝ:=fun u => (Real.log u - Real.log (s - 1)) * Real.exp (-u) with hg_def
  have hf1:f 1 = 0:=by simp [hf_def]
  have hf_cont:ContinuousOn f (Ici 1):=by
    apply ContinuousOn.mul continuousOn_const
    apply Real.continuousOn_log.mono
    intro x hx
    simp only [mem_Ici] at hx
    simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
    linarith
  have hft:Tendsto f atTop atTop:=by
    apply Filter.Tendsto.const_mul_atTop hs0
    exact Real.tendsto_log_atTop
  have hff' : ∀ x ∈ Ioi (1:ℝ),HasDerivWithinAt f (f' x) (Ioi x) x:=by
    intro x hx
    simp only [mem_Ioi] at hx
    have hxne:x ≠ 0:=by linarith
    have:=(Real.hasDerivAt_log hxne).const_mul (s - 1)
    have h2:HasDerivAt f ((s - 1) * x⁻¹) x:=this
    have:(s - 1) * x⁻¹ = f' x:=by rw [hf'_def]; field_simp
    rw [this] at h2
    exact h2.hasDerivWithinAt
  have hmono:StrictMonoOn f (Ici 1):=by
    intro a ha b hb hab
    simp only [mem_Ici] at ha hb
    apply mul_lt_mul_of_pos_left _ hs0
    exact Real.log_lt_log (by linarith) hab
  have himg_Ioi:f '' Ioi 1 = Ioi 0:=by
    ext y
    simp only [Set.mem_image,mem_Ioi]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have:0 < Real.log x:=Real.log_pos hx
      positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_lt_exp_iff.mpr (div_pos hy hs0)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have himg_Ici:f '' Ici 1 = Ici 0:=by
    ext y
    simp only [Set.mem_image,mem_Ici]
    constructor
    · rintro ⟨x,hx,rfl⟩
      have:0 ≤ Real.log x:=Real.log_nonneg hx
      rw [hf_def]; positivity
    · intro hy
      refine ⟨Real.exp (y / (s - 1)), ?_, ?_⟩
      · exact Real.one_le_exp_iff.mpr (div_nonneg hy hs0.le)
      · rw [hf_def]
        simp only [Real.log_exp]
        field_simp
  have hg_cont:ContinuousOn g (f '' Ioi 1):=by
    rw [himg_Ioi]
    apply ContinuousOn.mul
    · apply ContinuousOn.sub _ continuousOn_const
      apply Real.continuousOn_log.mono
      intro u hu
      simp only [mem_Ioi] at hu
      simp only [Set.mem_compl_iff,Set.mem_singleton_iff]
      linarith
    · exact (Real.continuous_exp.comp continuous_neg).continuousOn
  have hg1:IntegrableOn g (f '' Ici 1):=by
    rw [himg_Ici,integrableOn_Ici_iff_integrableOn_Ioi]
    have e1:IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2:IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have:g = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u):=by
      funext u; rw [hg_def]; ring
    rw [this]
    exact e1.sub e2
  have hg2:IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici 1):=by
    have hff'_Ici : ∀ x ∈ Ici (1:ℝ),HasDerivWithinAt f (f' x) (Ici 1) x:=by
      intro x hx
      simp only [mem_Ici] at hx
      have hxne:x ≠ 0:=by linarith
      have hd:HasDerivAt f ((s - 1) * x⁻¹) x:=(Real.hasDerivAt_log hxne).const_mul (s - 1)
      have heq:(s - 1) * x⁻¹ = f' x:=by rw [hf'_def]; field_simp
      rw [heq] at hd
      exact hd.hasDerivWithinAt
    have hinj:InjOn f (Ici 1):=hmono.injOn
    have hiff:=integrableOn_image_iff_integrableOn_abs_deriv_smul
      (s:=Ici (1:ℝ)) (f:=f) (f':=f') measurableSet_Ici hff'_Ici hinj g
    rw [hiff] at hg1
    apply hg1.congr
    filter_upwards [self_mem_ae_restrict measurableSet_Ici] with x hx
    simp only [mem_Ici] at hx
    have hxpos:(0:ℝ) < x:=by linarith
    have hf'pos:0 < f' x:=by rw [hf'_def]; positivity
    simp only [smul_eq_mul,Function.comp,abs_of_pos hf'pos]
    ring
  have hcov:=integral_comp_mul_deriv_Ioi hf_cont hft hff' hg_cont hg1 hg2
  rw [hf1] at hcov
  have hrhs : ∫ u in Ioi (0:ℝ),g u = deriv Real.Gamma 1 - Real.log (s - 1):=by
    have e1:IntegrableOn (fun u => Real.log u * Real.exp (-u)) (Ioi 0) :=
      integrableOn_log_mul_exp_neg
    have e2:IntegrableOn (fun u => Real.log (s - 1) * Real.exp (-u)) (Ioi 0) :=
      (integrableOn_exp_neg_Ioi 0).const_mul _
    have hsplit:(fun u => g u)
        = fun u => Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u):=by
      funext u; rw [hg_def]; ring
    rw [show (∫ u in Ioi (0:ℝ),g u)
        = ∫ u in Ioi (0:ℝ),(Real.log u * Real.exp (-u) - Real.log (s - 1) * Real.exp (-u))
        from by rw [hsplit] ]
    rw [integral_sub e1 e2,integral_log_mul_exp_neg_eq_deriv_Gamma]
    rw [integral_const_mul,integral_exp_neg_Ioi_zero,mul_one]
  have hlhs : ∫ x in Ioi (1:ℝ),(g ∘ f) x * f' x
      = (s - 1) * ∫ x in Ioi (1:ℝ),Real.log (Real.log x) * x ^ (-s):=by
    have hpt : ∀ x ∈ Ioi (1:ℝ),(g ∘ f) x * f' x
        = (s - 1) * (Real.log (Real.log x) * x ^ (-s)):=by
      intro x hx
      simp only [mem_Ioi] at hx
      have hxpos:(0:ℝ) < x:=by linarith
      have hlogpos:0 < Real.log x:=Real.log_pos hx
      have hlogne:Real.log x ≠ 0:=ne_of_gt hlogpos
      have hs1ne:s - 1 ≠ 0:=ne_of_gt hs0
      simp only [Function.comp,hf_def,hg_def,hf'_def]
      rw [Real.log_mul hs1ne hlogne]
      have hexp:Real.exp (-((s - 1) * Real.log x)) = x ^ (-(s - 1)):=by
        rw [Real.rpow_def_of_pos hxpos]
        ring_nf
      rw [hexp]
      have hx1:x ^ (-(s - 1)) * ((s - 1) / x) = (s - 1) * x ^ (-s):=by
        rw [div_eq_mul_inv, ← Real.rpow_neg_one x]
        rw [show x ^ (-(s - 1)) * ((s - 1) * x ^ (-1:ℝ))
            = (s - 1) * (x ^ (-(s - 1)) * x ^ (-1:ℝ)) by ring]
        rw [← Real.rpow_add hxpos]
        ring_nf
      rw [show (Real.log (s - 1) + Real.log (Real.log x) - Real.log (s - 1))
          = Real.log (Real.log x) by ring]
      linear_combination Real.log (Real.log x) * hx1
    rw [setIntegral_congr_fun measurableSet_Ioi hpt,integral_const_mul]
  rw [hlhs,hrhs] at hcov
  rw [hcov]
  ring
end Issue1584
namespace Mertens
open Real Finset Filter Asymptotics Topology
open ArithmeticFunction hiding log
lemma sum_Ioc_one_eq_sum_Ioc_zero {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf:f 1 = 0) :
    ∑ n ∈ Ioc 1 x,f n = ∑ n ∈ Ioc 0 x,f n:=by
  rw [(by rfl:Ioc 0 x = Icc 1 x), ← add_sum_Ioc_eq_sum_Icc hx]
  simpa
theorem sum_log_le {x:ℝ} (hx:1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≤ x * log x:=by
  calc
  _ ≤ ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log x:=by
    refine sum_le_sum fun n hn ↦ ?_
    simp only [mem_Ioc] at hn
    exact log_le_log (by exact_mod_cast hn.1) (Nat.le_floor_iff (by linarith)|>.mp hn.2)
  _ = ⌊x⌋₊ * log x:=by simp
  _ ≤ _ := by
    gcongr
    · exact log_nonneg hx
    · exact Nat.floor_le (by linarith)
lemma integral_log_le {a b:ℝ} (ha:1 ≤ a) (hab:a ≤ b) :
    ∫ t in a..b,log t ≤ log b * (b - a):=by
  apply le_of_abs_le
  have : ∀ t ∈ Set.uIoc a b, ‖log t‖ ≤ log b:=by
    intro t ht
    rw [Set.uIoc_of_le hab,Set.mem_Ioc] at ht
    rw [norm_of_nonneg <| log_nonneg (by linarith)]
    gcongr <;> linarith
  grw [← norm_eq_abs,intervalIntegral.norm_integral_le_of_norm_le_const this,
    abs_of_nonneg (by linarith)]
theorem sum_log_ge {x:ℝ} (hx:1 ≤ x) :
    ∑ n ∈ Ioc 0 ⌊ x ⌋₊, log n ≥ x * log x - 2 * x:=by
  have one_le_floor:1 ≤ ⌊x⌋₊ := by simpa
  calc
  _ = ∑ n ∈ Icc 1 ⌊ x ⌋₊, log n:=by rfl
  _ = ∑ n ∈ Ico (1 + 1) (⌊ x ⌋₊ + 1),log n:=by
    rw [← add_sum_Ioc_eq_sum_Icc one_le_floor]
    simp
    rfl
  _ = ∑ n ∈ Ico 1 ⌊ x ⌋₊, log ((n + 1:ℕ)):=by
    rw [← Finset.sum_Ico_add']
  _ ≥ ∫ t in 1..⌊x⌋₊, log t:=by
    convert MonotoneOn.integral_le_sum_Ico one_le_floor ?_|>.ge
    · norm_cast
    · exact StrictMonoOn.monotoneOn (strictMonoOn_log.mono fun y hy ↦ (by simp_all; linarith))
  _ = (∫ t in 1..x,log t) - ∫ t in ⌊x⌋₊..x,log t:=by
    nth_rw 3 [intervalIntegral.integral_symm]
    rw [sub_neg_eq_add,intervalIntegral.integral_add_adjacent_intervals] <;> exact intervalIntegral.intervalIntegrable_log'
  _ ≥ (∫ t in 1..x,log t) - log x:=by
    gcongr
    grw [integral_log_le (by simpa) (Nat.floor_le (by linarith))]
    nth_rw 2 [← mul_one (log x)]
    gcongr
    · exact log_nonneg hx
    · linarith [Nat.lt_floor_add_one x]
  _ ≥ x * log x - x - log x:=by simp only [integral_log,log_one,mul_zero,sub_zero,ge_iff_le,
    tsub_le_iff_right,sub_add_cancel,le_add_iff_nonneg_right,zero_le_one]
  _ ≥ _ := by linarith [log_le_self (by linarith:0 ≤ x)]
theorem sum_log_eq_sum_mangoldt {x:ℝ} :
    ∑ n ∈ Ioc 0 ⌊x⌋₊, log n = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
  have : ∀ n:ℕ,log n = (Λ * zeta) n:=by simp [vonMangoldt_mul_zeta]
  simp_rw [this,sum_Ioc_mul_zeta_eq_sum, ← Nat.floor_div_natCast]
noncomputable abbrev E₁Λ (x:ℝ):ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x
theorem sum_mangoldt_div_eq (x:ℝ) : ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d = log x + E₁Λ x:=by
    grind
theorem E₁Λ.ge {x:ℝ} (hx:1 ≤ x) :
    E₁Λ x  ≥ -2:=by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d  ≥ x * (log x - 2) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d):=by
    rw [Finset.mul_sum]
    ring_nf
  _ ≥ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * ⌊x / d⌋₊ := by
    gcongr
    exact Nat.floor_le <| div_nonneg (by linarith) (by linarith)
  _ ≥ x * log x - 2 * x :=
    sum_log_eq_sum_mangoldt ▸ sum_log_ge hx
  _ = _ := by ring
theorem E₁Λ.le {x:ℝ} (hx:1 ≤ x) :
    E₁Λ x ≤ log 4 + 4:=by
  unfold E₁Λ
  suffices x * ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ x * (log x + log 4 + 4) by
    linarith [le_of_mul_le_mul_left this (by linarith)]
  calc
  _ = ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (x / d):=by
    rw [Finset.mul_sum]
    ring_nf
  _ ≤ ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d * (⌊x / d⌋₊ + 1):=by
    gcongr
    exact Nat.lt_floor_add_one _|>.le
  _ = (∑ d ∈ Ioc 0 ⌊x⌋₊, log d) + ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d:=by
    simp_rw [mul_add,mul_one]
    rw [Finset.sum_add_distrib,sum_log_eq_sum_mangoldt]
  _ ≤ x * log x + (log 4 + 4) * x:=by
    gcongr
    · exact sum_log_le hx
    · exact Chebyshev.psi_le_const_mul_self (by linarith)
  _ = _ := by ring
theorem sum_mangoldt_div_eq_log {x:ℝ} (hx:1 ≤ x) :
    |∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / d - log x| ≤ log 4 + 4:=by
  grind [E₁Λ.le hx,E₁Λ.ge hx,log_nonneg]
theorem E₁Λ.bounded' : ∃ c > 0, ∀ x ≥ 1, |E₁Λ x| ≤ c:=by
  exact ⟨log 4 + 4,(by positivity),fun x hx ↦ sum_mangoldt_div_eq_log hx⟩
theorem E₁Λ.bounded:E₁Λ =O[atTop] (fun _ ↦ (1:ℝ)):=by
  simp only [isBigO_iff,norm_eq_abs,norm_one,mul_one,
    eventually_atTop]
  exact ⟨log 4 + 4,1,fun _ hx ↦ sum_mangoldt_div_eq_log hx⟩
noncomputable abbrev E₁p (x:ℝ):ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p) / p - log x
theorem sum_log_prime_div_eq (x:ℝ) : ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p) / p = log x + E₁p x:=by
    grind
theorem E₁p.le_E₁Λ (x:ℝ) :
    E₁p x ≤ E₁Λ x:=by
    unfold E₁p E₁Λ; rw [sum_filter]
    gcongr with p _
    split_ifs with hp
    · simp [vonMangoldt_apply_prime hp]
    have:0 ≤ Λ p:=vonMangoldt_nonneg
    positivity
theorem E₁p.le {x:ℝ} (hx:1 ≤ x) :
    E₁p x ≤ log 4 + 4:=by
    linarith [E₁Λ.le hx,E₁p.le_E₁Λ x]
noncomputable abbrev E₁:ℝ := ∑' p:ℕ,if p.Prime then (log p) / (p*(p-1)) else 0
lemma E₁.summand_nonneg (p:ℕ):0 ≤ if p.Prime then (log p) / (p*(p-1)) else 0:=by
  split_ifs with h
  · refine div_nonneg (log_natCast_nonneg _) (mul_nonneg (Nat.cast_nonneg _) ?_)
    suffices 1 ≤ (p:ℝ) by linarith
    exact_mod_cast h.one_le
  · rfl
theorem E₁.summable:Summable (fun p:ℕ ↦ if p.Prime then (log p) / (p*(p-1)) else 0):=by
  refine (Real.summable_one_div_nat_rpow.mpr (by norm_num:1 < (3:ℝ) / 2)|>.const_div
    4).of_nonneg_of_le E₁.summand_nonneg fun n ↦ ?_
  split_ifs with h
  · grw [Real.log_le_rpow_div (Nat.cast_nonneg _) (by norm_num:0 < (1:ℝ) / 2)]
    · have denom:(n:ℝ) * ((n:ℝ) - 1) ≥ n ^ 2/ 2:=by
        rw [sq,mul_div_assoc]
        gcongr
        suffices (n:ℝ) ≥ 2 by linarith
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
      suffices 1 ≤ (n:ℝ) by linarith
      exact_mod_cast h.one_le
  · positivity
private lemma antitoneOn_log_div_sq :
    AntitoneOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ici 0):=by
  apply antitoneOn_of_deriv_nonpos (convex_Ici 0)
  · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp at ht
    have:(t + 2) ≠ 0:=by simp; linarith
    fun_prop (disch:=grind)
  · refine fun t ht ↦ DifferentiableAt.differentiableWithinAt ?_
    simp at ht
    have:(t + 2) ^ 2 ≠ 0:=by simp; grind
    fun_prop (disch:=grind)
  · intro t ht
    simp at ht
    rw [deriv_fun_div (by fun_prop (disch:=grind)) (by fun_prop) (by simp; grind),deriv_comp_add_const,deriv_log]
    simp
    field_simp
    simp only [mul_zero,tsub_le_iff_right,zero_add]
    rw [← log_rpow (by linarith), ← log_exp 1,rpow_ofNat]
    gcongr
    nlinarith [exp_one_lt_three]
private lemma log_div_sq_nonneg :
    ∀ t ∈ Set.Ioi 0,0 ≤ log (t + 2) / (t + 2) ^ 2:=by
  exact fun t ht ↦  div_nonneg (log_nonneg (by simp_all; linarith)) (by positivity)
private lemma log_div_sq_is_deriv :
    ∀ x ∈ Set.Ici 0,HasDerivAt (fun t ↦ (-log (t + 2) - 1) / (t + 2)) (log (x + 2) / (x + 2) ^ 2) x:=by
  intro t ht
  simp at ht
  apply HasDerivAt.comp_add_const (f:=(fun t ↦ (-log t - 1)/ t)) t 2
  convert! HasDerivAt.fun_div (c' := -1 / (t + 2)) (d':=(1:ℝ)) _ _  _ using 1
  · field
  · apply HasDerivAt.sub_const
    convert! (hasDerivAt_log (by linarith:t + 2 ≠ 0)).neg using 1
    ring_nf
  · exact hasDerivAt_id _
  · linarith
private lemma tendsto_antideriv_log_div_sq :
    Tendsto (fun t ↦ (-log (t + 2) - 1) / (t + 2)) atTop (nhds 0):=by
  have:Tendsto (fun (t:ℝ) ↦ t + 2) atTop atTop:=by exact tendsto_atTop_add_const_right atTop 2 tendsto_id
  apply Tendsto.comp (g:=(fun t ↦ (-log t - 1) / t)) _ this
  convert! Tendsto.sub (f:=(fun t ↦ -log t / t)) (a:=0) _ tendsto_inv_atTop_zero using 1
  · ring_nf
  · ring_nf
  · convert! (Real.tendsto_pow_log_div_mul_add_atTop 1 0 1 (by linarith)).neg using 1
    · ext; ring
    · simp
private lemma integrableOn_log_div_sq :
    MeasureTheory.IntegrableOn (fun t ↦ log (t + 2) / (t + 2) ^ 2) (Set.Ioi 0):=by
  exact MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq
private lemma integral_log_div_sq :
    ∫ t in Set.Ioi 0,log (t + 2) / (t + 2) ^ 2 = (log 2 + 1) / 2:=by
  rw [MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg' log_div_sq_is_deriv log_div_sq_nonneg tendsto_antideriv_log_div_sq]
  ring_nf
private lemma summable_log_div_sq :
    Summable (fun (n:ℕ)↦ log (n + 3) / (n + 3) ^ 2):=by
  let g:ℝ → ℝ:=(fun n ↦ log (n + 2) / (n + 2) ^ 2)
  suffices Summable (fun (n:ℕ) ↦ g n ) by
    convert! summable_nat_add_iff 1|>.mpr this using 2
    unfold g
    push_cast
    ring_nf
  exact antitoneOn_log_div_sq.summable_of_integrableOn_Ioi_zero integrableOn_log_div_sq log_div_sq_nonneg
private lemma sum_log_div_sq_le :
    ∑' (n:ℕ),log (n + 3) / (n + 3) ^2 ≤ (log 2 + 1) / 2:=by
  let g:ℝ → ℝ:=(fun n ↦ log (n + 2) / (n + 2) ^ 2)
  calc
  _ = ∑' (n:ℕ),g (n + 1:ℕ):=by
    unfold g
    congr
    push_cast
    ring_nf
  _ ≤ ∫ x in Set.Ioi 0,g x:=by
    exact antitoneOn_log_div_sq.tsum_add_one_le_integral integrableOn_log_div_sq log_div_sq_nonneg
  _ = _ := by
    exact integral_log_div_sq
theorem E₁.le:E₁ ≤ (5 * log 2 + 3) / 4:=by
  unfold E₁
  calc
  _ = log 2 / 2 + ∑' (n:ℕ),if (n + 3).Prime then log (n + 3) / ((n + 3) * (n + 2)) else 0:=by
    rw [← E₁.summable.sum_add_tsum_nat_add 3,(by rfl:range 3 = {0,1,2})]
    simp [Nat.prime_two]
    ring_nf
  _ ≤ log 2 / 2 + ∑' (n:ℕ),(3 / 2) * (log (n + 3) / (n + 3) ^ 2):=by
    gcongr with n
    · convert! summable_nat_add_iff 3|>.mpr E₁.summable using 4
      · norm_cast
      · push_cast; ring
    · exact summable_log_div_sq.mul_left _
    · split_ifs with h
      · grw [(by linarith:(n + 2:ℝ) ≥ 2 * (n + 3) / 3)]
        · field_simp
          rfl
        · exact log_nonneg (by grind)
      · exact mul_nonneg (by norm_num) (div_nonneg (log_nonneg (by grind)) (by positivity))
  _ = log 2 / 2 + (3 / 2) * ∑' (n:ℕ),log (n + 3) / (n + 3) ^ 2:=by
    rw [tsum_mul_left]
  _ ≤ _ := by
    grw [sum_log_div_sq_le]
    ring_nf
    rfl
theorem E₁.nonneg:E₁ ≥ 0 :=
  tsum_nonneg E₁.summand_nonneg
theorem E₁Λ.le_E₁p_add_E₁ {x:ℝ} (hx:1 ≤ x) :
    E₁Λ x ≤ E₁p x + E₁:=by
  unfold E₁Λ E₁p
  suffices ∑ d ∈ Ioc 0 ⌊x⌋₊, Λ d / d ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p / p + E₁ by linarith
  simp_rw [vonMangoldt_apply,ite_div,zero_div, ← sum_filter,Chebyshev.sum_PrimePow_eq_sum_sum _ (by linarith)]
  calc
  _ = ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x ^ (1 / (k:ℝ))⌋₊ with Nat.Prime p,log p / (p ^ k:ℕ):=by
    refine sum_congr rfl fun k hk ↦ sum_congr rfl fun p hp ↦ ?_
    rw [Nat.Prime.pow_minFac (by simp_all) (by simp_all; linarith)]
  _ ≤ ∑ k ∈ Icc 1 ⌊log x / log 2⌋₊, ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p / (p ^ k:ℕ):=by
    gcongr with k hk
    apply rpow_le_self_of_one_le hx
    simp only [mem_Icc] at hk
    exact div_le_one₀ (by norm_cast; linarith)|>.mpr (mod_cast hk.1)
  _ ≤ ∑ k ∈ Icc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p / (p ^ k:ℕ):=by
    apply sum_le_sum_of_subset_of_nonneg
    · gcongr
      exact le_max_right ..
    · exact fun _ _ _ ↦ sum_nonneg fun _ _ ↦ (by positivity)
  _ = ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,(log p / p) + ∑ k ∈ Ioc 1 (max 1 ⌊log x / log 2⌋₊), ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p / (p ^ k:ℕ):=by
    rw [← add_sum_Ioc_eq_sum_Icc (le_max_left ..)]
    simp
  _ ≤ _ := by
    gcongr
    rw [sum_comm]
    conv => lhs; arg 2; ext p; arg 2; ext k; rw [← mul_one_div,Nat.cast_pow, ← one_div_pow]
    simp_rw [← mul_sum]
    calc
    _ ≤ ∑ p ∈ Ioc 0 ⌊x⌋₊ with Nat.Prime p,log p / (p * (p - 1)):=by
      gcongr with p hp
      simp only [mem_filter,mem_Ioc] at hp
      conv => rhs; rw [← mul_one_div]
      gcongr
      rw [(by rfl:Ioc 1 (max 1 ⌊log x / log 2⌋₊) = Ico 2 (max 1 ⌊log x / log 2⌋₊  + 1))]
      grw [geom_sum_Ico_le_of_lt_one (by simp)]
      · apply le_of_eq
        have:(p:ℝ) ≠ 0:=by exact_mod_cast hp.1.1.ne.symm
        field
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast hp.2.one_lt)
    _ ≤ _ := by
      rw [sum_filter]
      exact E₁.summable.sum_le_tsum _ fun p hp ↦ E₁.summand_nonneg p
theorem E₁p.ge {x:ℝ} (hx:1 ≤ x) :
    E₁p x ≥ -2 - E₁:=by
    linarith [E₁Λ.le_E₁p_add_E₁ hx,E₁Λ.ge hx]
theorem sum_log_prime_div_eq_log {x:ℝ} (hx:1 ≤ x) :
    |∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(log p) / p - log x| ≤ log 4 + 4:=by
    rw [abs_le']
    refine ⟨ E₁p.le hx, ?_ ⟩
    have:log 2 > 0:=by apply log_pos; norm_num
    have:log 4 = 2 * log 2:=by rw [←Real.log_rpow (by norm_num)]; norm_num
    grind [E₁p.ge hx,E₁.le]
theorem E₁p.bounded : ∃ c > 0, ∀ x ≥ 1, |E₁p x| ≤ c:=by
  exact ⟨log 4 + 4,(by positivity),fun _ hx ↦ sum_log_prime_div_eq_log  hx⟩
noncomputable abbrev γ:ℝ:=(∫ t in Set.Ioi 2,E₁Λ t / (t * log t^2)) + 1 - log (log 2)
noncomputable abbrev E₂Λ (x:ℝ):ℝ := ∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ
lemma sum_Ioc_one_eq_sum_Icc_zero {f:ℕ → ℝ} {x:ℕ} (hx:1 ≤ x) (hf1:f 1 = 0) (hf0:f 0 = 0) :
    ∑ n ∈ Ioc 1 x,f n = ∑ n ∈ Icc 0 x,f n:=by
  rw [sum_Ioc_one_eq_sum_Ioc_zero hx hf1, ← add_sum_Ioc_eq_sum_Icc (by linarith)]
  simpa
private theorem sum_div_log_eq {x:ℝ} (hx:2 ≤ x) (f:ℕ → ℝ) :
    ∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n / log n =
      (∑ n ∈ Ioc 1 ⌊ x ⌋₊, f n) / log x + ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊ t ⌋₊, f n) / (t * log t^2):=by
  let g:ℕ → ℝ:=(fun n ↦ if n < 2 then 0 else f n)
  trans ∑ n ∈ Icc 0 ⌊ x ⌋₊, (log n)⁻¹ * g n
  · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp) (by simp)]
    refine sum_congr rfl fun n hn ↦ ?_
    have : ¬(n ≤ 1):=by simp_all
    simp [g,this]
    field
  rw [sum_mul_eq_sub_integral_mul₁ g (f:=(fun n ↦ (log n)⁻¹)) (by simp [g]) (by simp [g])]
  · rw [intervalIntegral.integral_of_le hx,mul_comm, ← div_eq_mul_inv, ← sub_neg_eq_add]
    simp_rw [deriv_inv_log]
    congr 1
    · rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      congr 1
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1):=by linarith
      simp [g,this]
    · rw [← MeasureTheory.integral_neg]
      refine  MeasureTheory.setIntegral_congr_fun (by measurability) fun t ht ↦ ?_
      simp only [Set.mem_Ioc] at ht
      rw [← sum_Ioc_one_eq_sum_Icc_zero (Nat.le_floor (by grind)) (by simp [g]) (by simp [g])]
      field_simp
      congr 2
      refine sum_congr rfl fun n hn ↦ ?_
      simp only [mem_Ioc] at hn
      have : ¬(n ≤ 1):=by linarith
      simp [g,this]
  · intro t ht
    simp only [Set.mem_Icc] at ht
    have:log t ≠ 0:=by simp; grind
    fun_prop (disch:=grind)
  · refine ContinuousOn.integrableOn_Icc fun t ht ↦ ContinuousAt.continuousWithinAt ?_
    simp only [Set.mem_Icc] at ht
    conv => arg 1; ext x; rw [deriv_inv_log]
    have:log t ^2 ≠ 0:=by simp; grind
    fun_prop (disch:=grind)
private theorem integrable_const_div_mul_log_sq {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ c / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume:=by
  conv => arg 1; ext t; rw [← mul_one_div]
  apply MeasureTheory.Integrable.const_mul
  refine MeasureTheory.integrableOn_Ioi_deriv_of_nonneg' ?_ ?_ tendsto_log_atTop.inv_tendsto_atTop.neg
  · intro t ht
    simp only [Set.mem_Ici] at ht
    have:log t ≠ 0:=by simp; grind
    have:DifferentiableAt ℝ (fun t ↦ -(log t)⁻¹) t:=by
      fun_prop (disch:=grind)
    convert! this.hasDerivAt using 1
    simp [deriv_inv_log]
    field
  · intro t ht
    simp only [Set.mem_Ioi] at ht
    exact one_div_nonneg.mpr <| mul_nonneg (by linarith) (sq_nonneg _)
private theorem integrable_E₁Λ_div_mul_log_sq {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁Λ x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁Λ.bounded'
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop (disch:=apply measurable_from_top))
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
private theorem integrable_E₁p_div_mul_log_sq {x:ℝ} (hx:2 ≤ x) :
    MeasureTheory.IntegrableOn (fun x ↦ E₁p x / (x * log x ^ 2)) (Set.Ioi x) MeasureTheory.volume:=by
  obtain ⟨c,hc1,hc2⟩:=E₁p.bounded
  apply MeasureTheory.Integrable.mono (integrable_const_div_mul_log_sq c hx)
  · exact Measurable.aestronglyMeasurable (by fun_prop (disch:=apply measurable_from_top))
  · filter_upwards [MeasureTheory.ae_restrict_mem (by measurability)] with t ht
    simp only [Set.mem_Ioi] at ht
    simp only [norm_div,norm_eq_abs,norm_mul,norm_pow,sq_abs,abs_of_pos hc1]
    gcongr
    exact hc2 t (by linarith)
lemma deriv_log_log {x:ℝ} (hx:1 < x) :
    deriv (fun t ↦ log (log t)) x = 1 / (x * log x):=by
  rw [deriv.log (differentiableAt_log (by linarith)) (by simp; grind),deriv_log]
  field
lemma integral_one_div_mul_log {x:ℝ} (hx:2 ≤ x) :
    ∫ t in 2..x,1 / (t * log t) = log (log x) - log (log 2):=by
  rw [← intervalIntegral.integral_deriv_eq_sub (f:=fun t ↦ log (log t))]
  · refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [deriv_log_log]
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    linarith
  · intro t ht
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    have:log t ≠ 0:=by simp; grind
    fun_prop (disch:=grind)
  · refine ContinuousOn.intervalIntegrable ?_
    apply ContinuousOn.congr (f:=(fun t ↦ 1 / (t * log t)))
    · refine fun t ht ↦ ContinuousAt.continuousWithinAt ?_
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      have:log t ≠ 0:=by simp; grind
      fun_prop (disch:=grind)
    · intro t ht
      rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
      exact deriv_log_log (by linarith)
lemma intervalIntegrable_one_div_mul_log {x:ℝ} (hx:2 ≤ x) :
    IntervalIntegrable (fun t ↦ 1 / (t * log t)) MeasureTheory.volume 2 x:=by
  refine ContinuousOn.intervalIntegrable fun t ht ↦ ContinuousAt.continuousWithinAt ?_
  rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
  have:log t ≠ 0:=by simp; grind
  fun_prop (disch:=grind)
theorem E₂Λ.eq {x:ℝ} (hx:2 ≤ x) :
    E₂Λ x = E₁Λ x / log x - ∫ t in Set.Ioi x,E₁Λ t / (t * log t^2):=by
  unfold E₂Λ
  rw [← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp)]
  conv => lhs; arg 1; arg 1; arg 2; ext n; rw [(by field:Λ n / (n * log n) = (Λ n / n) / log n)]
  rw [sum_div_log_eq hx]
  rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp),sum_mangoldt_div_eq]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊, Λ n / n) / (t * log t ^ 2) = ∫ t in 2..x,(1 / (t * log t) + E₁Λ t / (t * log t ^ 2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp),sum_mangoldt_div_eq]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx,add_div,div_self (by simp; grind)]
    unfold γ
    calc
    _ = E₁Λ x / log x + (∫ (x:ℝ) in 2..x,E₁Λ x / (x * log x ^ 2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁Λ t / (t * log t ^ 2))):=by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁Λ_div_mul_log_sq (by rfl)) (integrable_E₁Λ_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact integrable_E₁Λ_div_mul_log_sq (x:=2) (by rfl)|>.mono (by grind) (by rfl)
private theorem integ_div_mul_log_sq {x:ℝ} (c:ℝ) (hx:2 ≤ x) :
    ∫ t in Set.Ioi x,c / (t * log t^2) = c / log x:=by
    convert! MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto' (m:=0) (f:=fun x ↦ - c / log x) ?_
      (integrable_const_div_mul_log_sq c hx) ?_ using 1
    · grind
    · intro t ht; simp at ht
      convert! HasDerivAt.fun_div (hasDerivAt_const _ (-c)) (hasDerivAt_log (by linarith)) ?_ using 1
      · grind
      simp; grind
    convert! tendsto_log_atTop.inv_tendsto_atTop.const_mul (-c) using 1
    simp
theorem E₂Λ.abs_le {x:ℝ} (hx:2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log x:=by
    have:0 < log x:=by apply log_pos; linarith
    rw [E₂Λ.eq hx,abs_le']
    constructor
    · grw [E₁Λ.le (by linarith)]
      have : ∫ t in Set.Ioi x,E₁Λ t / (t * log t^2) ≥ - 2 / log x:=calc
        _ ≥ ∫ t in Set.Ioi x,(-2) / (t * log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2) hx)
            (integrable_E₁Λ_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2) hx
      grw [this]
      grind
    grw [E₁Λ.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁Λ t / (t * log t^2) ≤ (log 4 + 4) / log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4 + 4) / (t * log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁Λ_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁Λ.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
theorem E₂Λ.bound:E₂Λ =O[atTop] (fun x ↦ 1 / log x):=by
    simp only [one_div,isBigO_iff,norm_eq_abs,norm_inv,eventually_atTop]
    use log 4 + 6,2
    intro x hx
    convert E₂Λ.abs_le hx using 1
    have:0 < log x:=by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂Λ.bound':E₂Λ =o[atTop] (fun _ ↦ (1:ℝ)):=E₂Λ.bound.trans_isLittleO inv_log_eq_o_one
theorem log_zeta_eq_sum (s:ℝ) (hs:1 < s) :
    log (riemannZeta (s:ℂ)).re = ∑' n,Λ n / (n^s * log n):=by
  have hsc:(1:ℝ) < ((s:ℂ)).re:=by simpa using hs
  have hep:=riemannZeta_eulerProduct_exp_log (s:=(s:ℂ)) hsc
  set S:ℂ := ∑' p:Nat.Primes, -Complex.log (1 - (p:ℂ) ^ (-(s:ℂ))) with hS
  have hcpow : ∀ p:Nat.Primes,(p:ℂ) ^ (-(s:ℂ)) = (((p:ℝ) ^ (-s):ℝ):ℂ):=by
    intro p
    rw [Complex.ofReal_cpow (by positivity)]
    push_cast; ring_nf
  set z:Nat.Primes → ℝ:=fun p => (p:ℝ) ^ (-s) with hz
  have hz_pos : ∀ p:Nat.Primes,0 < z p:=fun p => by
    have:(0:ℝ) < (p:ℝ):=by exact_mod_cast p.prop.pos
    positivity
  have hz_lt_one : ∀ p:Nat.Primes,z p < 1:=by
    intro p
    have hp1:(1:ℝ) < (p:ℝ):=by exact_mod_cast p.prop.one_lt
    change (p:ℝ) ^ (-s) < 1
    rw [Real.rpow_neg (by positivity),inv_lt_one_iff₀]
    right
    exact (Real.one_lt_rpow_iff_of_pos (by positivity)).mpr (Or.inl ⟨hp1,by linarith⟩)
  have hterm : ∀ p:Nat.Primes,
      -Complex.log (1 - (p:ℂ) ^ (-(s:ℂ))) = ((-Real.log (1 - z p):ℝ):ℂ):=by
    intro p
    rw [hcpow p]
    have h1z:(0:ℝ) < 1 - z p:=by have:=hz_lt_one p; linarith
    rw [show (1:ℂ) - ((z p:ℝ):ℂ) = (((1 - z p:ℝ)):ℂ) by push_cast; ring]
    rw [← Complex.ofReal_log h1z.le]
    push_cast; ring
  set Sr:ℝ := ∑' p:Nat.Primes, -Real.log (1 - z p) with hSr
  have hSeq:S = (Sr:ℂ):=by
    rw [hS,hSr,Complex.ofReal_tsum]
    exact tsum_congr hterm
  have hSim:S.im = 0:=by rw [hSeq]; exact Complex.ofReal_im _
  have hSre:S.re = Sr:=by rw [hSeq]; exact Complex.ofReal_re _
  have hlog_zeta:Complex.log (riemannZeta (s:ℂ)) = S:=by
    rw [← hep,Complex.log_exp (by rw [hSim]; exact neg_lt_zero.mpr Real.pi_pos)
      (by rw [hSim]; exact Real.pi_pos.le)]
  have hkey:Real.log (riemannZeta (s:ℂ)).re = Sr:=by
    have hζim:(riemannZeta (s:ℂ)).im = 0:=riemannZeta_im_eq_zero_of_one_lt hs
    have hζeq:riemannZeta (s:ℂ) = ((riemannZeta (s:ℂ)).re:ℂ):=by
      apply Complex.ext <;> simp [hζim]
    have:Real.log (riemannZeta (s:ℂ)).re
        = (Complex.log (riemannZeta (s:ℂ))).re:=by
      conv_rhs => rw [hζeq]
      rw [Complex.log_ofReal_re]
    rw [this,hlog_zeta,hSre]
  rw [hkey]
  have habs : ∀ p:Nat.Primes, |z p| < 1:=by
    intro p
    rw [abs_of_pos (hz_pos p)]; exact hz_lt_one p
  have htaylor : ∀ p:Nat.Primes,
      HasSum (fun n:ℕ => (z p) ^ (n + 1) / (n + 1)) (-Real.log (1 - z p)) :=
    fun p => hasSum_pow_div_log_of_abs_lt_one (habs p)
  have hSr_double:Sr = ∑' (p:Nat.Primes) (n:ℕ),(z p) ^ (n + 1) / (n + 1):=by
    rw [hSr]
    exact tsum_congr fun p => ((htaylor p).tsum_eq).symm
  have hsummable_z:Summable z:=Nat.Primes.summable_rpow.mpr (by linarith)
  have hsummable_prime:Summable (fun p:Nat.Primes => -Real.log (1 - z p)):=by
    have:=Real.summable_log_one_add_of_summable hsummable_z.neg
    convert! this.neg using 1
  have hg_nonneg : ∀ pk:Nat.Primes × ℕ,0 ≤ (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1):=by
    intro pk; positivity [hz_pos pk.1]
  have hsummable_g:Summable (fun pk:Nat.Primes × ℕ => (z pk.1) ^ (pk.2 + 1) / (pk.2 + 1)):=by
    rw [summable_prod_of_nonneg hg_nonneg]
    refine ⟨fun p => (htaylor p).summable, ?_⟩
    refine hsummable_prime.congr (fun p => ?_)
    exact ((htaylor p).tsum_eq).symm
  have hpoint : ∀ (p:Nat.Primes) (n:ℕ),
      Λ ((p:ℕ) ^ (n + 1)) /
        ((((p:ℕ) ^ (n + 1):ℕ):ℝ) ^ s * Real.log (((p:ℕ) ^ (n + 1):ℕ):ℝ))
      = (z p) ^ (n + 1) / (n + 1):=by
    intro p n
    have hp1:(1:ℝ) < (p:ℝ):=by exact_mod_cast p.prop.one_lt
    have hlogp:0 < Real.log (p:ℝ):=Real.log_pos hp1
    rw [vonMangoldt_apply_pow (Nat.succ_ne_zero n),vonMangoldt_apply_prime p.prop]
    have hcast:(((p:ℕ) ^ (n + 1):ℕ):ℝ) = (p:ℝ) ^ (n + 1):=by push_cast; ring
    rw [hcast,Real.log_pow]
    rw [show (z p) ^ (n + 1) = ((p:ℝ) ^ (n + 1)) ^ (-s) by
      rw [hz]; rw [← Real.rpow_natCast ((p:ℝ) ^ (-s)) (n + 1),
        ← Real.rpow_natCast ((p:ℝ)) (n + 1), ← Real.rpow_mul (by positivity),
        ← Real.rpow_mul (by positivity)]; ring_nf]
    rw [Real.rpow_neg (by positivity)]
    field_simp
    push_cast
    ring
  set F:ℕ → ℝ:=fun n => Λ n / ((n:ℝ) ^ s * Real.log n) with hF
  have hsupp:Function.support F ⊆ {n:ℕ | IsPrimePow n}:=by
    intro n hn
    rw [Function.mem_support] at hn
    simp only [Set.mem_ofPred_eq]
    by_contra hpp
    apply hn
    simp only [hF,vonMangoldt_eq_zero_iff.mpr hpp,zero_div]
  have hprod_eq:(∑' pk:Nat.Primes × ℕ,(z pk.1) ^ (pk.2 + 1) / (pk.2 + 1))
      = ∑' m:{n:ℕ // IsPrimePow n},F m.val:=by
    rw [← Equiv.tsum_eq Nat.Primes.prodNatEquiv (fun m:{n:ℕ // IsPrimePow n} => F m.val)]
    apply tsum_congr
    intro pk
    rw [Nat.Primes.coe_prodNatEquiv_apply,hF]
    exact (hpoint pk.1 pk.2).symm
  rw [hSr_double, ← hsummable_g.tsum_prod' (fun p => (htaylor p).summable),hprod_eq]
  exact tsum_subtype_eq_of_support_subset hsupp
section
open MeasureTheory Set
namespace LogZetaInteg
private noncomputable def c (d:ℕ):ℝ:=Λ d / (d * Real.log d)
private noncomputable def f (s:ℝ) (d:ℕ) (x:ℝ):ℝ :=
    c d * (Set.Ici (d:ℝ)).indicator (fun x => x ^ (-s)) x
@[simp] private lemma c_zero:c 0 = 0:=by simp [c]
@[simp] private lemma c_one:c 1 = 0:=by simp [c,vonMangoldt_apply_one]
private lemma c_nonneg (d:ℕ):0 ≤ c d:=by
  unfold c
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply div_nonneg vonMangoldt_nonneg
    have:(0:ℝ) ≤ (d:ℝ):=Nat.cast_nonneg d
    have hlog:0 ≤ Real.log d:=Real.log_natCast_nonneg d
    positivity
private lemma summable_log_rpow_div_rpow (a:ℝ) {s:ℝ} (hs:1 < s) :
    Summable (fun n:ℕ => (Real.log n) ^ a / (n:ℝ) ^ s):=by
  have hε:(0:ℝ) < (s - 1) / 2:=by linarith
  refine summable_of_isBigO_nat (g:=fun n:ℕ => (n:ℝ) ^ ((s - 1) / 2 - s)) ?_ ?_
  · rw [Real.summable_nat_rpow]; linarith
  · have ho:(fun x:ℝ => (Real.log x) ^ a) =O[atTop] (fun x:ℝ => x ^ ((s - 1) / 2)) :=
      (isLittleO_log_rpow_rpow_atTop a hε).isBigO
    have hmul:(fun x:ℝ => (Real.log x) ^ a / x ^ s)
        =O[atTop] (fun x:ℝ => x ^ ((s - 1) / 2) / x ^ s):=by
      simpa only [div_eq_mul_inv] using ho.mul (isBigO_refl (fun x:ℝ => (x ^ s)⁻¹) atTop)
    have heq:(fun x:ℝ => x ^ ((s - 1) / 2) / x ^ s)
        =ᶠ[atTop] (fun x:ℝ => x ^ ((s - 1) / 2 - s)):=by
      filter_upwards [eventually_gt_atTop 0] with x hx
      rw [← Real.rpow_sub hx]
    exact (hmul.trans_eventuallyEq heq).natCast_atTop
private lemma summable_vonMangoldt_div_rpow (s:ℝ) (hs:1 < s) :
    Summable (fun n:ℕ => (Λ n:ℝ) / (n:ℝ) ^ s):=by
  refine Summable.of_nonneg_of_le (fun n => div_nonneg vonMangoldt_nonneg (by positivity)) ?_
    (summable_log_rpow_div_rpow 1 hs)
  intro n
  rw [Real.rpow_one]
  gcongr
  exact vonMangoldt_le_log
private lemma summable_c_term (s:ℝ) (hs:1 < s) :
    Summable (fun d:ℕ => c d * ((d:ℝ) ^ (1 - s) / (s - 1))):=by
  have hs1:(0:ℝ) < s - 1:=by linarith
  have hlog2:(0:ℝ) < Real.log 2:=Real.log_pos (by norm_num)
  refine Summable.of_nonneg_of_le (fun d => ?_) (fun d => ?_)
    ((summable_vonMangoldt_div_rpow s hs).mul_left (1 / (Real.log 2 * (s - 1))))
  ·
    refine mul_nonneg (c_nonneg d) (div_nonneg ?_ hs1.le)
    rcases eq_or_ne (d:ℝ) 0 with hd | hd
    · rw [hd,Real.zero_rpow (by linarith:(1 - s) ≠ 0)]
    · positivity
  ·
    rcases lt_or_ge d 2 with hd | hd
    · have hc:c d = 0:=by interval_cases d <;> simp
      rw [hc,zero_mul]
      exact mul_nonneg (by positivity) (div_nonneg vonMangoldt_nonneg (by positivity))
    · have hd2:(2:ℝ) ≤ (d:ℝ):=by exact_mod_cast hd
      have hd0:(0:ℝ) < (d:ℝ):=by linarith
      have hlogge:Real.log 2 ≤ Real.log d:=Real.log_le_log (by norm_num) hd2
      have hds:(0:ℝ) < (d:ℝ) ^ s:=Real.rpow_pos_of_pos hd0 s
      have hkey:c d * ((d:ℝ) ^ (1 - s) / (s - 1)) = Λ d / ((d:ℝ) ^ s * Real.log d * (s - 1)):=by
        unfold c
        rw [show (1 - s:ℝ) = -s + 1 by ring,Real.rpow_add hd0,Real.rpow_one,Real.rpow_neg hd0.le]
        field_simp
      have hcb:(d:ℝ) ^ s * Real.log 2 * (s - 1) ≤ (d:ℝ) ^ s * Real.log d * (s - 1) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlogge hds.le) hs1.le
      rw [hkey,show (1 / (Real.log 2 * (s - 1))) * ((Λ d:ℝ) / (d:ℝ) ^ s)
          = Λ d / ((d:ℝ) ^ s * Real.log 2 * (s - 1)) from by field_simp]
      exact div_le_div_of_nonneg_left vonMangoldt_nonneg (by positivity) hcb
theorem log_zeta_eq_integ_aux (s:ℝ) (hs:1 < s) :
    Real.log (riemannZeta (s:ℂ)).re =
      (s - 1) * ∫ x in Set.Ioi 1,(Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s):=by
  rw [Mertens.log_zeta_eq_sum s hs]
  symm
  have hstep1 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s)
        = (∑ d ∈ Finset.Ioc 0 ⌊x⌋₊, c d) * x ^ (-s):=by
    intro x hx
    simp only [Mertens.E₂Λ,c]
    ring
  have hstep2 : ∀ x ∈ Set.Ioi (1:ℝ),
      (Real.log (Real.log x) + γ + E₂Λ x) * x ^ (-s) = ∑' d:ℕ,f s d x:=by
    intro x hx
    rw [hstep1 x hx]
    simp only [f]
    rw [Finset.sum_mul]
    have hx0:(0:ℝ) ≤ x:=by have:=hx; simp only [Set.mem_Ioi] at this; linarith
    rw [tsum_eq_sum (s:=Finset.Ioc 0 ⌊x⌋₊) ?_]
    · apply Finset.sum_congr rfl
      intro d hd
      simp only [Finset.mem_Ioc] at hd
      have hdx:(d:ℝ) ≤ x:=by
        rw [← Nat.le_floor_iff hx0]; exact hd.2
      rw [Set.indicator_of_mem (by simpa using hdx)]
    · intro d hd
      simp only [Finset.mem_Ioc,not_and,not_le] at hd
      rcases Nat.eq_zero_or_pos d with hd0 | hd0
      · subst hd0; simp
      · have hfloor:⌊x⌋₊ < d:=hd hd0
        have hdx:x < (d:ℝ):=by
          rw [← Nat.floor_lt hx0]; exact hfloor
        rw [Set.indicator_of_notMem (by simpa using not_le.mpr hdx)]
        ring
  rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi hstep2]
  have hperterm : ∀ d:ℕ, ∫ x in Set.Ioi (1:ℝ),f s d x = c d * ((d:ℝ) ^ (1 - s) / (s - 1)):=by
    intro d
    rcases Nat.eq_zero_or_pos d with hd0 | hd0
    · subst hd0; simp [f]
    simp only [f]
    rw [MeasureTheory.integral_const_mul,MeasureTheory.setIntegral_indicator measurableSet_Ici]
    congr 1
    have hdR:(1:ℝ) ≤ (d:ℝ):=by exact_mod_cast hd0
    have hdR0:(0:ℝ) < (d:ℝ):=by exact_mod_cast hd0
    set A:Set ℝ:=Set.Ioi (1:ℝ) ∩ Set.Ici (d:ℝ) with hA
    have hae:A =ᵐ[volume] Set.Ioi (d:ℝ):=by
      have h1:A =ᵐ[volume] (Set.Ici (1:ℝ) ∩ Set.Ici (d:ℝ):Set ℝ) :=
        MeasureTheory.ae_eq_set_inter MeasureTheory.Ioi_ae_eq_Ici (ae_eq_refl _)
      rw [Set.Ici_inter_Ici,max_eq_right hdR] at h1
      exact h1.trans MeasureTheory.Ioi_ae_eq_Ici.symm
    rw [MeasureTheory.setIntegral_congr_set hae]
    rw [integral_Ioi_rpow_of_lt (by linarith:(-s:ℝ) < -1) hdR0,
      show (-s + 1:ℝ) = 1 - s by ring]
    have hs1:(1 - s) ≠ 0:=by linarith
    have hs2:(s - 1) ≠ 0:=by linarith
    field_simp
    ring
  have hint : ∀ d:ℕ,MeasureTheory.IntegrableOn (f s d) (Set.Ioi (1:ℝ)):=by
    intro d
    unfold f
    apply MeasureTheory.Integrable.const_mul
    rw [show MeasureTheory.Integrable ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
        (volume.restrict (Set.Ioi (1:ℝ)))
      ↔ MeasureTheory.IntegrableOn ((Set.Ici (d:ℝ)).indicator fun x => x ^ (-s))
          (Set.Ioi (1:ℝ)) volume from Iff.rfl,
      MeasureTheory.integrableOn_indicator_iff measurableSet_Ici]
    apply MeasureTheory.IntegrableOn.mono_set
      (integrableOn_Ioi_rpow_of_lt (by linarith:(-s:ℝ) < -1) (by norm_num:(0:ℝ) < 1/2))
    intro x hx
    simp only [Set.mem_inter_iff,Set.mem_Ici,Set.mem_Ioi] at hx ⊢
    linarith [hx.2]
  have hnorm_int : ∀ d:ℕ,
      ∫ x in Set.Ioi (1:ℝ), ‖f s d x‖ = c d * ((d:ℝ) ^ (1 - s) / (s - 1)):=by
    intro d
    rw [← hperterm d]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hfnn:0 ≤ f s d x:=by
      simp only [f]
      apply mul_nonneg (c_nonneg d)
      by_cases hxd:(d:ℝ) ≤ x
      · rw [Set.indicator_of_mem (by simpa using hxd)]
        exact le_of_lt (Real.rpow_pos_of_pos (by linarith) _)
      · rw [Set.indicator_of_notMem (by simpa using hxd)]
    change ‖f s d x‖ = f s d x
    rw [Real.norm_eq_abs,abs_of_nonneg hfnn]
  have hinterchange : ∫ x in Set.Ioi (1:ℝ), ∑' d:ℕ,f s d x
      = ∑' d:ℕ, ∫ x in Set.Ioi (1:ℝ),f s d x:=by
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
  · have hdR:(0:ℝ) < (d:ℝ):=by exact_mod_cast hd0
    have hsub:(d:ℝ) ^ (1 - s) = (d:ℝ) ^ (-s) * (d:ℝ):=by
      rw [show (1 - s:ℝ) = -s + 1 by ring,Real.rpow_add hdR,Real.rpow_one]
    have hs1:s - 1 ≠ 0:=by linarith
    have hneg:(d:ℝ) ^ (-s) = ((d:ℝ) ^ s)⁻¹:=by
      rw [Real.rpow_neg (le_of_lt hdR)]
    unfold c
    rw [hsub,hneg]
    field_simp
end LogZetaInteg
end
private theorem log_zeta_eq_integ (s:ℝ) (hs:1 < s) :
    log (riemannZeta (s:ℂ)).re = (s - 1) * ∫ x in .Ioi 1,(log (log x) + γ + E₂Λ x) * x^(-s) :=
  LogZetaInteg.log_zeta_eq_integ_aux s hs
private theorem mul_integ_log_log_eq (s:ℝ) (hs:1 < s) :
    (s - 1) * ∫ x in .Ioi 1,log (log x) * x^(-s) = - log (s - 1) + deriv Gamma 1 :=
  mul_integ_log_log_eq_aux s hs
private theorem mul_integ_gamma_eq (s) (hs:1 < s):(s - 1) * ∫ x in .Ioi 1,γ * x^(-s) = γ:=by
  rw [MeasureTheory.integral_const_mul γ (· ^ (-s)), @integral_Ioi_rpow_of_lt (-s),one_rpow] <;>
    grind
private theorem integrableOn_Ioi_mul_rpow_neg_of_abs_le
    {c B a s:ℝ} (hc:0 < c) (has:a + 1 < s) {f:ℝ → ℝ} (hf:Measurable f)
    (hbound : ∀ x ∈ Set.Ioi c, |f x| ≤ B * x ^ a) :
    MeasureTheory.IntegrableOn (fun x => f x * x ^ (-s)) (Set.Ioi c):=by
  have hg:MeasureTheory.IntegrableOn (fun x => B * x ^ (a - s)) (Set.Ioi c) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith:a - s < -1) hc).const_mul B
  refine MeasureTheory.Integrable.mono' hg
    (hf.mul (measurable_id.pow_const (-s))).aestronglyMeasurable ?_
  filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioi] with x hx
  have hxpos:(0:ℝ) < x:=hc.trans hx
  have hxs:(0:ℝ) < x ^ (-s):=Real.rpow_pos_of_pos hxpos _
  rw [norm_mul,norm_eq_abs,norm_eq_abs,abs_of_pos hxs]
  calc |f x| * x ^ (-s) ≤ B * x ^ a * x ^ (-s) :=
        mul_le_mul_of_nonneg_right (hbound x hx) hxs.le
    _ = B * x ^ (a - s):=by rw [mul_assoc, ← Real.rpow_add hxpos,sub_eq_add_neg]
private theorem integrableOn_log_log_mul_rpow (s:ℝ) (hs:1 < s) :
    MeasureTheory.IntegrableOn (fun x => log (log x) * x ^ (-s)) (Set.Ioi 1):=by
  rw [← Set.Ioc_union_Ioi_eq_Ioi (by norm_num:(1:ℝ) ≤ 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hll:MeasureTheory.IntegrableOn (fun x => log (log x)) (Set.Ioc 1 2):=by
      have h:IntervalIntegrable (log ∘ log) MeasureTheory.volume 1 2:=by
        apply MeromorphicOn.intervalIntegrable_log
        intro x hx
        rw [Set.uIcc_of_le (by norm_num:(1:ℝ) ≤ 2)] at hx
        exact (analyticAt_log (by linarith [hx.1]:0 < x)).meromorphicAt
      exact (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num)).mp h
    have hmul:MeasureTheory.IntegrableOn (fun x => x ^ (-s) * log (log x)) (Set.Ioc 1 2):=by
      apply hll.bdd_mul (c:=1)
      · fun_prop
      · filter_upwards [MeasureTheory.ae_restrict_mem measurableSet_Ioc] with x hx
        rw [norm_eq_abs,abs_of_nonneg (Real.rpow_nonneg (by linarith [hx.1]:(0:ℝ) ≤ x) _)]
        calc x ^ (-s) ≤ (1:ℝ) ^ (-s) :=
              Real.rpow_le_rpow_of_nonpos (by norm_num) hx.1.le (by linarith)
          _ = 1:=Real.one_rpow _
    simpa [mul_comm] using hmul
  ·
    set ε:=(s - 1) / 2 with hε
    have hεpos:0 < ε:=by rw [hε]; linarith
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a:=ε) (B:=1 / ε + |log (log 2)|)
      (by norm_num) (by rw [hε]; linarith) (Real.measurable_log.comp Real.measurable_log) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hx1:(1:ℝ) ≤ x ^ ε:=Real.one_le_rpow (by linarith) hεpos.le
    have hlogx:0 < log x:=Real.log_pos (by linarith)
    have hlog2:0 < log 2:=Real.log_pos (by norm_num)
    have hmono:log 2 ≤ log x:=Real.log_le_log (by norm_num) (by linarith)
    have hub:log (log x) ≤ x ^ ε / ε :=
      calc log (log x) ≤ log x:=(Real.log_le_sub_one_of_pos hlogx).trans (by linarith)
        _ ≤ x ^ ε / ε:=Real.log_le_rpow_div (by linarith) hεpos
    have hlb:log (log 2) ≤ log (log x):=Real.log_le_log hlog2 hmono
    have hxε:0 ≤ x ^ ε / ε:=by positivity
    calc |log (log x)| ≤ x ^ ε / ε + |log (log 2)| := by
          rw [abs_le]
          exact ⟨by linarith [neg_abs_le (log (log 2))],
            by linarith [abs_nonneg (log (log 2))]⟩
      _ ≤ (1 / ε + |log (log 2)|) * x ^ ε:=by
          have h2 : |log (log 2)| ≤ |log (log 2)| * x ^ ε:=le_mul_of_one_le_right (abs_nonneg _) hx1
          have h1:x ^ ε / ε = 1 / ε * x ^ ε:=by ring
          rw [add_mul]; linarith
private theorem integrableOn_γ_mul_rpow (s:ℝ) (hs:1 < s) :
    MeasureTheory.IntegrableOn (fun x => γ * x ^ (-s)) (Set.Ioi 1):=by
  exact (integrableOn_Ioi_rpow_of_lt (by linarith : -s < -1) one_pos).const_mul γ
private theorem integrableOn_E₂Λ_mul_rpow (s:ℝ) (hs:1 < s) :
    MeasureTheory.IntegrableOn (fun x => E₂Λ x * x ^ (-s)) (Set.Ioi 1):=by
  rw [← Set.Ioo_union_Ici_eq_Ioi (by norm_num:(1:ℝ) < 2)]
  apply MeasureTheory.IntegrableOn.union
  ·
    have hsub:Set.Ioo (1:ℝ) 2 ⊆ Set.Ioi 1:=fun x hx => hx.1
    have h1:=(integrableOn_γ_mul_rpow s hs).mono_set hsub
    have h2:=(integrableOn_log_log_mul_rpow s hs).mono_set hsub
    have hb:MeasureTheory.IntegrableOn
        (fun x => -(log (log x) * x ^ (-s)) - γ * x ^ (-s)) (Set.Ioo 1 2) :=
      h2.neg.sub h1
    apply hb.congr_fun _ measurableSet_Ioo
    intro x hx
    simp only [Set.mem_Ioo] at hx
    have hfloor:⌊ x ⌋₊ = 1:=by
      rw [Nat.floor_eq_iff (by linarith)]
      exact ⟨by push_cast; linarith [hx.1],by push_cast; linarith [hx.2]⟩
    have hsum:(∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / ((d:ℝ) * log d)) = 0:=by rw [hfloor]; norm_num
    change -(log (log x) * x ^ (-s)) - γ * x ^ (-s)
        = (∑ d ∈ Ioc 0 ⌊ x ⌋₊, (Λ d) / (d * log d) - log (log x) - γ) * x ^ (-s)
    rw [hsum]; ring
  ·
    rw [integrableOn_Ici_iff_integrableOn_Ioi]
    refine integrableOn_Ioi_mul_rpow_neg_of_abs_le (a:=0) (B:=(log 4 + 6) / log 2)
      (by norm_num) (by linarith) (by fun_prop) ?_
    intro x hx
    simp only [Set.mem_Ioi] at hx
    have hlog2:0 < log 2:=Real.log_pos (by norm_num)
    have hc:0 ≤ log 4 + 6:=by positivity
    rw [Real.rpow_zero,mul_one]
    have hb2:(log 4 + 6) / log x ≤ (log 4 + 6) / log 2 :=
      div_le_div_of_nonneg_left hc hlog2 (Real.log_le_log (by norm_num) (le_of_lt hx))
    exact (E₂Λ.abs_le (le_of_lt hx)).trans hb2
private theorem log_zeta_eq (s:ℝ) (hs:1 < s) :
    log (riemannZeta (s:ℂ)).re = - log (s - 1) + deriv Gamma 1 + γ + (s - 1) * ∫ x in Set.Ioi 1,E₂Λ x * x^(-s):=by
  rw [log_zeta_eq_integ s hs]
  have key:(∫ x in Set.Ioi 1,(log (log x) + γ + E₂Λ x) * x ^ (-s))
      = (∫ x in Set.Ioi 1,log (log x) * x ^ (-s))
        + (∫ x in Set.Ioi 1,γ * x ^ (-s))
        + (∫ x in Set.Ioi 1,E₂Λ x * x ^ (-s)):=by
    rw [← MeasureTheory.integral_add (integrableOn_log_log_mul_rpow s hs)
      (integrableOn_γ_mul_rpow s hs)]
    rw [← MeasureTheory.integral_add (f:=fun x => log (log x) * x ^ (-s) + γ * x ^ (-s))
      (g:=fun x => E₂Λ x * x ^ (-s))
      ((integrableOn_log_log_mul_rpow s hs).add (integrableOn_γ_mul_rpow s hs))
      (integrableOn_E₂Λ_mul_rpow s hs)]
    apply MeasureTheory.setIntegral_congr_fun measurableSet_Ioi
    intro x _
    ring
  rw [key,mul_add,mul_add,mul_integ_log_log_eq s hs,mul_integ_gamma_eq s hs]
private lemma zeta_pole_mul_re_tendsto_one :
    Filter.Tendsto (fun s:ℝ => (s - 1) * (riemannZeta (s:ℂ)).re)
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 1):=by
  have hofReal :
      Filter.Tendsto (fun s:ℝ => (s:ℂ)) (nhdsWithin 1 (Set.Ioi 1))
        (nhdsWithin (1:ℂ) ({1}:Set ℂ)ᶜ):=by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · exact (Complex.continuous_ofReal.tendsto 1).mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with s hs
      exact Set.mem_compl_singleton_iff.mpr (by
        norm_num
        exact ne_of_gt (Set.mem_Ioi.mp hs))
  have hcomplex :
      Filter.Tendsto (fun s:ℝ => ((s:ℂ) - 1) * riemannZeta (s:ℂ))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds 1) :=
    riemannZeta_residue_one.comp hofReal
  have hreal :
      Filter.Tendsto
        (fun s:ℝ => (((s:ℂ) - 1) * riemannZeta (s:ℂ)).re)
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (1:ℝ)) :=
    (Complex.continuous_re.tendsto (1:ℂ)).comp hcomplex
  simpa [Complex.ofReal_sub,Complex.ofReal_mul] using hreal
private theorem log_zeta_limit :
    Filter.Tendsto
      (fun s:ℝ => Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0):=by
  have hlog :
      Filter.Tendsto
        (fun s:ℝ => Real.log ((s - 1) * (riemannZeta (s:ℂ)).re))
        (nhdsWithin 1 (Set.Ioi 1)) (nhds (Real.log 1)) :=
    (Real.continuousAt_log (by norm_num:(1:ℝ) ≠ 0)).tendsto.comp
      zeta_pole_mul_re_tendsto_one
  have hEq :
      (fun s:ℝ => Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        =ᶠ[nhdsWithin 1 (Set.Ioi 1)]
      fun s:ℝ => Real.log ((s - 1) * (riemannZeta (s:ℂ)).re):=by
    filter_upwards [self_mem_nhdsWithin] with s hs
    have hspos:0 < s - 1:=sub_pos.mpr (Set.mem_Ioi.mp hs)
    have hzpos:0 < (riemannZeta (s:ℂ)).re :=
      riemannZeta_re_pos_of_one_lt (Set.mem_Ioi.mp hs)
    rw [Real.log_mul hspos.ne' hzpos.ne']
    ring
  simpa using hlog.congr' (hEq.mono fun s hs => hs.symm)
section
open MeasureTheory Set
private lemma measurable_E₂Λ:Measurable E₂Λ:=by fun_prop
private lemma E₂Λ_eq_on_Ioo {x:ℝ} (hx:x ∈ Set.Ioo (1:ℝ) 2) :
    E₂Λ x = - log (log x) - γ:=by
  obtain ⟨h1,h2⟩:=hx
  have hf:⌊x⌋₊ = 1:=by
    rw [Nat.floor_eq_iff (by linarith)]
    exact ⟨by exact_mod_cast h1.le,by exact_mod_cast h2⟩
  unfold E₂Λ
  rw [hf]
  simp
private lemma abs_E₂Λ_le_on_Ioo {x:ℝ} (hx:x ∈ Set.Ioo (1:ℝ) 2) :
    |E₂Λ x| ≤ |log (x - 1)| + log 2 + |γ| := by
  obtain ⟨hx1,hx2⟩:=hx
  have hloglog : |log (log x)| ≤ |log (x - 1)| + log 2:=by
    have hxpos:(0:ℝ) < x:=by linarith
    have hlogx_pos:0 < log x:=Real.log_pos hx1
    have hxm1:0 < x - 1:=by linarith
    have hub:log x ≤ x - 1:=by have:=Real.log_le_sub_one_of_pos hxpos; linarith
    have hlb2:(x - 1) / 2 ≤ log x:=by
      have h:=Real.log_le_sub_one_of_pos (x:=1 / x) (by positivity)
      rw [Real.log_div one_ne_zero (by positivity),Real.log_one] at h
      simp only [zero_sub] at h
      have h12:(x - 1) / 2 ≤ 1 - 1 / x:=by
        rw [← sub_nonneg]
        have e:(1 - 1 / x) - (x - 1) / 2 = (3 * x - 2 - x ^ 2) / (2 * x):=by field_simp; ring
        rw [e]; exact div_nonneg (by nlinarith [hx1,hx2]) (by positivity)
      linarith
    have hupper:log (log x) ≤ log (x - 1):=Real.log_le_log hlogx_pos hub
    have hlower:log (x - 1) - log 2 ≤ log (log x):=by
      have:=Real.log_le_log (show (0:ℝ) < (x - 1) / 2 by positivity) hlb2
      rwa [Real.log_div (by linarith) (by norm_num)] at this
    have h2:(0:ℝ) ≤ log 2:=Real.log_nonneg (by norm_num)
    rw [abs_le]
    exact ⟨by have:=neg_abs_le (log (x - 1)); linarith,
          by have:=le_abs_self (log (x - 1)); linarith⟩
  rw [E₂Λ_eq_on_Ioo ⟨hx1,hx2⟩]
  have htri : |(- log (log x) - γ)| ≤ |log (log x)| + |γ| := by
    have h:=abs_sub (-log (log x)) γ
    rwa [abs_neg] at h
  linarith
private lemma abs_E₂Λ_le_const {x:ℝ} (hx:2 ≤ x) :
    |E₂Λ x| ≤ (log 4 + 6) / log 2 :=
  (E₂Λ.abs_le hx).trans <| div_le_div_of_nonneg_left (by positivity)
    (Real.log_pos (by norm_num)) (Real.log_le_log (by norm_num) hx)
private lemma integrableOn_log_sub_one_bound :
    IntegrableOn (fun x => |log (x - 1)| + log 2 + |γ|) (Set.Ioo 1 2) volume:=by
  have hlog:IntegrableOn (fun x => |log (x - 1)|) (Set.Ioo 1 2) volume:=by
    have h0:IntervalIntegrable (fun x => log x) volume 0 1 :=
      intervalIntegral.intervalIntegrable_log'
    have h1:IntervalIntegrable (fun x => log (x - 1)) volume (0 + 1) (1 + 1) :=
      h0.comp_sub_right 1
    norm_num at h1
    exact (h1.1.mono_set Set.Ioo_subset_Ioc_self).abs
  have hc:IntegrableOn (fun _ : ℝ => log 2 + |γ|) (Set.Ioo (1:ℝ) 2) volume :=
    integrableOn_const (measure_Ioo_lt_top).ne (by finiteness)
  have hsum:IntegrableOn (fun x => |log (x - 1)| + (log 2 + |γ|)) (Set.Ioo 1 2) volume :=
    hlog.add hc
  exact hsum.congr_fun (fun x _ => by ring) measurableSet_Ioo
private lemma integrableOn_E₂Λ_Ioo {X:ℝ} (_hX:2 ≤ X) :
    IntegrableOn E₂Λ (Set.Ioo 1 X) volume:=by
  have hsub:Set.Ioo (1:ℝ) X ⊆ Set.Ioo 1 2 ∪ Set.Icc 2 X:=by
    intro x hx; simp only [Set.mem_Ioo,Set.mem_union,Set.mem_Icc] at *
    rcases lt_or_ge x 2 with h | h
    · exact Or.inl ⟨hx.1,h⟩
    · exact Or.inr ⟨h,hx.2.le⟩
  apply IntegrableOn.mono_set _ hsub
  apply IntegrableOn.union
  · have hg:=integrableOn_log_sub_one_bound
    refine Integrable.mono' hg measurable_E₂Λ.aestronglyMeasurable ?_
    filter_upwards [self_mem_ae_restrict measurableSet_Ioo] with x hx
    rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_on_Ioo hx
  · refine Integrable.mono' (g:=fun _ => (log 4 + 6) / log 2) ?_
      measurable_E₂Λ.aestronglyMeasurable ?_
    · exact integrableOn_const (by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top) (by finiteness)
    · filter_upwards [self_mem_ae_restrict measurableSet_Icc] with x hx
      rw [Real.norm_eq_abs]; exact abs_E₂Λ_le_const hx.1
private lemma sub_one_mul_integral_E₂Λ_tendsto :
    Filter.Tendsto (fun s:ℝ => (s - 1) * ∫ x in Set.Ioi 1,E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds 0):=by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro ε hε
  obtain ⟨X₀,hX₀⟩ : ∃ X, ∀ x ≥ X, |E₂Λ x| ≤ ε / 2:=by
    have:=E₂Λ.bound'.def (by positivity:(0:ℝ) < ε / 2)
    simp only [Real.norm_eq_abs,abs_one,mul_one] at this
    rw [Filter.eventually_atTop] at this; exact this
  set X:=max X₀ 2 with hXdef
  have hX2:2 ≤ X:=le_max_right _ _
  have hXge : ∀ x ≥ X, |E₂Λ x| ≤ ε / 2:=fun x hx => hX₀ x (le_trans (le_max_left _ _) hx)
  set B := ∫ x in Set.Ioo 1 X, |E₂Λ x| with hBdef
  have hB0:0 ≤ B:=setIntegral_nonneg measurableSet_Ioo (fun x _ => abs_nonneg _)
  refine ⟨min 1 (ε / 2 / (B + 1)),by positivity, ?_⟩
  intro s hs hdist
  simp only [Set.mem_Ioi] at hs
  rw [Real.dist_eq] at hdist
  have hs1:s - 1 < min 1 (ε / 2 / (B + 1)):=by
    rw [abs_of_pos (by linarith)] at hdist; exact hdist
  have hsm1:0 < s - 1:=by linarith
  have hintAbs:IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi 1) volume:=by
    have h2:IntegrableOn (fun x => |E₂Λ x * x ^ (-s)|) (Set.Ioi 1) volume :=
      (integrableOn_E₂Λ_mul_rpow s hs).abs
    refine h2.congr_fun ?_ measurableSet_Ioi
    intro x hx; simp only [Set.mem_Ioi] at hx
    change |E₂Λ x * x ^ (-s)| = |E₂Λ x| * x ^ (-s)
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  have hintAbsIoc:IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioc 1 X) volume :=
    hintAbs.mono_set Set.Ioc_subset_Ioi_self
  have hintAbsIoiX:IntegrableOn (fun x => |E₂Λ x| * x ^ (-s)) (Set.Ioi X) volume :=
    hintAbs.mono_set (Set.Ioi_subset_Ioi (by linarith))
  have hsplit : ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) =
      (∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s)) + ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s):=by
    have hu:Set.Ioi (1:ℝ) = Set.Ioc 1 X ∪ Set.Ioi X :=
      (Set.Ioc_union_Ioi_eq_Ioi (by linarith)).symm
    rw [hu,setIntegral_union (Set.Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_left))
      (hintAbs.mono_set (by rw [hu]; exact Set.subset_union_right))]
  have hp1 : ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ B:=by
    rw [hBdef]
    have ha:IntegrableOn (fun x => |E₂Λ x|) (Set.Ioo 1 X) volume:=(integrableOn_E₂Λ_Ioo hX2).abs
    have habsIoc:IntegrableOn (fun x => |E₂Λ x|) (Set.Ioc 1 X) volume :=
      ha.congr_set_ae (Ioo_ae_eq_Ioc).symm
    rw [← integral_Ioc_eq_integral_Ioo]
    apply setIntegral_mono_on hintAbsIoc habsIoc measurableSet_Ioc
    intro x hx
    have hx1:(1:ℝ) ≤ x:=by have:=hx.1; linarith
    have hle1:x ^ (-s) ≤ 1:=Real.rpow_le_one_of_one_le_of_nonpos hx1 (by linarith)
    calc |E₂Λ x| * x ^ (-s) ≤ |E₂Λ x| * 1:=by gcongr
      _ = |E₂Λ x| := mul_one _
  have hp2 : ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ (ε / 2) * (X ^ (1 - s) / (s - 1)):=by
    have hrpow_int:IntegrableOn (fun x:ℝ => x ^ (-s)) (Set.Ioi X) volume :=
      integrableOn_Ioi_rpow_of_lt (by linarith) (by linarith:(0:ℝ) < X)
    have hval : ∫ x in Set.Ioi X,x ^ (-s) = X ^ (1 - s) / (s - 1):=by
      rw [integral_Ioi_rpow_of_lt (by linarith) (by linarith:(0:ℝ) < X),
        show -s + 1 = 1 - s by ring,show (1:ℝ) - s = -(s - 1) by ring]
      rw [div_neg,neg_div,neg_neg]
    rw [← hval, ← integral_const_mul]
    apply setIntegral_mono_on hintAbsIoiX (hrpow_int.const_mul (ε / 2)) measurableSet_Ioi
    intro x hx
    have hxpos:(0:ℝ) < x:=by simp only [Set.mem_Ioi] at hx; linarith
    have hnn:0 ≤ x ^ (-s):=Real.rpow_nonneg hxpos.le _
    have hb : |E₂Λ x| ≤ ε / 2:=hXge x (by simp only [Set.mem_Ioi] at hx; linarith)
    gcongr
  have hXpow:X ^ (1 - s) ≤ 1 :=
    Real.rpow_le_one_of_one_le_of_nonpos (by linarith) (by linarith)
  have hbound:(s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B + ε / 2:=by
    rw [hsplit,mul_add]
    have ht2:(s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s) ≤ ε / 2:=by
      calc (s - 1) * ∫ x in Set.Ioi X, |E₂Λ x| * x ^ (-s)
          ≤ (s - 1) * ((ε / 2) * (X ^ (1 - s) / (s - 1))) :=
            mul_le_mul_of_nonneg_left hp2 hsm1.le
        _ = (ε / 2) * X ^ (1 - s):=by
              have hne:s - 1 ≠ 0:=by linarith
              field_simp
        _ ≤ (ε / 2) * 1:=by gcongr
        _ = ε / 2:=mul_one _
    have ht1:(s - 1) * ∫ x in Set.Ioc 1 X, |E₂Λ x| * x ^ (-s) ≤ (s - 1) * B :=
      mul_le_mul_of_nonneg_left hp1 hsm1.le
    linarith
  have habs_le : |(s - 1) * ∫ x in Set.Ioi 1,E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s):=by
    rw [abs_mul,abs_of_pos hsm1]
    gcongr
    rw [← Real.norm_eq_abs]
    refine (norm_integral_le_integral_norm _).trans_eq ?_
    refine setIntegral_congr_fun measurableSet_Ioi (fun x hx => ?_)
    simp only [Set.mem_Ioi] at hx
    change ‖E₂Λ x * x ^ (-s)‖ = |E₂Λ x| * x ^ (-s)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (Real.rpow_nonneg (by linarith) _)]
  rw [Real.dist_eq,sub_zero]
  have hfin:(s - 1) * B + ε / 2 < ε:=by
    have hlt:s - 1 < ε / 2 / (B + 1):=lt_of_lt_of_le hs1 (min_le_right _ _)
    have hBp:0 < B + 1:=by linarith
    have h1:(s - 1) * B ≤ (s - 1) * (B + 1):=by nlinarith
    have h2:(s - 1) * (B + 1) < (ε / 2 / (B + 1)) * (B + 1):=mul_lt_mul_of_pos_right hlt hBp
    have h3:(ε / 2 / (B + 1)) * (B + 1) = ε / 2:=by field_simp
    linarith
  calc |(s - 1) * ∫ x in Set.Ioi 1,E₂Λ x * x ^ (-s)|
      ≤ (s - 1) * ∫ x in Set.Ioi 1, |E₂Λ x| * x ^ (-s):=habs_le
    _ ≤ (s - 1) * B + ε / 2:=hbound
    _ < ε:=hfin
end
theorem deriv_gamma_add_γ_eq_zero:deriv Gamma 1 + γ = 0:=by
  have key : ∀ s:ℝ,1 < s →
      (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1,E₂Λ x * x ^ (-s) = deriv Gamma 1 + γ:=by
    intro s hs
    have h:=log_zeta_eq s hs
    linarith
  have hconst:Filter.Tendsto
      (fun s:ℝ => (Real.log (riemannZeta (s:ℂ)).re + Real.log (s - 1))
        - (s - 1) * ∫ x in Set.Ioi 1,E₂Λ x * x ^ (-s))
      (nhdsWithin 1 (Set.Ioi 1)) (nhds (deriv Gamma 1 + γ)):=by
    refine Filter.Tendsto.congr' ?_ tendsto_const_nhds
    filter_upwards [self_mem_nhdsWithin] with s hs
    exact (key s hs).symm
  have hlim:=log_zeta_limit.sub sub_one_mul_integral_E₂Λ_tendsto
  rw [sub_zero] at hlim
  exact tendsto_nhds_unique hconst hlim
theorem γ.eq_eulerMascheroni:γ = eulerMascheroniConstant:=by
  linarith [Real.eulerMascheroniConstant_eq_neg_deriv,deriv_gamma_add_γ_eq_zero]
noncomputable def M:ℝ:=(∫ t in Set.Ioi 2,E₁p t / (t * log t^2)) + 1 - log (log 2)
theorem M.le:M ≤ (log 4 + 4) / log 2 + 1 - log (log 2):=calc
    _ ≤ (∫ t in Set.Ioi 2,(log 4 + 4) / (t * log t^2)) + 1 - log (log 2):=by
      unfold M; gcongr with x hx
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.le (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]
theorem M.ge:M ≥ (-2 - E₁) / log 2 + 1 - log (log 2):=calc
    _ ≥ (∫ t in Set.Ioi 2,(-2 - E₁) / (t * log t^2)) + 1 - log (log 2):=by
      unfold M; gcongr with x hx
      · exact integrable_const_div_mul_log_sq _ (by norm_num)
      · exact integrable_E₁p_div_mul_log_sq (by norm_num)
      · measurability
      · simp at hx; positivity
      simp at hx; exact E₁p.ge (by linarith)
    _ = _ := by rw [integ_div_mul_log_sq _ (by norm_num)]
noncomputable abbrev E₂p (x:ℝ):ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,(1:ℝ) / p - log (log x) - M
theorem E₂p.eq {x:ℝ} (hx:2 ≤ x) :
    E₂p x = E₁p x / log x - ∫ t in Set.Ioi x,E₁p t / (t * log t^2):=by
  unfold E₂p
  rw [sum_filter, ← sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp [Nat.not_prime_one])]
  have (n:ℕ):(if Nat.Prime n then (1:ℝ) / n else 0) = (if Nat.Prime n then log n / n else 0) / log n:=by
    split_ifs with h
    · have:log n ≠ 0:=by simp; grind [h.two_le]
      field
    · simp
  simp_rw [this]
  rw [sum_div_log_eq hx,sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter]
  rw [sum_log_prime_div_eq]
  have : ∫ t in 2..x,(∑ n ∈ Ioc 1 ⌊t⌋₊, if Nat.Prime n then log ↑n / ↑n else 0) / (t * log t ^ 2) = ∫ t in 2..x,(1 / (t * log t) + E₁p t / (t * log t ^2)):=by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hx,Set.mem_Icc] at ht
    rw [sum_Ioc_one_eq_sum_Ioc_zero (Nat.le_floor (by grind)) (by simp), ← sum_filter,sum_log_prime_div_eq]
    field
  rw [this,intervalIntegral.integral_add]
  · rw [integral_one_div_mul_log hx,add_div,div_self (by simp; grind)]
    unfold M
    calc
    _ = E₁p x / log x + (∫ (x:ℝ) in 2..x,E₁p x / (x * log x ^ 2)) -
      ((∫ (t:ℝ) in Set.Ioi 2,E₁p t / (t * log t ^ 2))):=by ring
    _ = _ := by
      rw [← intervalIntegral.integral_interval_add_Ioi (integrable_E₁p_div_mul_log_sq (by rfl)) (integrable_E₁p_div_mul_log_sq hx)]
      ring
  · exact intervalIntegrable_one_div_mul_log hx
  · rw [intervalIntegrable_iff,Set.uIoc_of_le hx]
    exact integrable_E₁p_div_mul_log_sq (x:=2) (by rfl)|>.mono (by grind) (by rfl)
theorem E₂p.abs_le {x:ℝ} (hx:2 ≤ x) :
    |E₂p x| ≤ (log 4 + 6 + E₁) / log x:=by
    have:0 < log x:=by apply log_pos; linarith
    rw [E₂p.eq hx,abs_le']
    constructor
    · grw [E₁p.le (by linarith)]
      have : ∫ t in Set.Ioi x,E₁p t / (t * log t^2) ≥ (- 2 - E₁) / log x:=calc
        _ ≥ ∫ t in Set.Ioi x,(-2 - E₁) / (t * log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (integrable_const_div_mul_log_sq (-2 - E₁) hx)
            (integrable_E₁p_div_mul_log_sq hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.ge (by linarith)
        _ = _ := integ_div_mul_log_sq (-2 - E₁) hx
      grw [this]
      grind
    grw [E₁p.ge (by linarith)]
    have : ∫ t in Set.Ioi x,E₁p t / (t * log t^2) ≤ (log 4 + 4) / log x:=calc
        _ ≤ ∫ t in Set.Ioi x,(log 4 + 4) / (t * log t^2):=by
          apply MeasureTheory.setIntegral_mono_on (integrable_E₁p_div_mul_log_sq hx)
            (integrable_const_div_mul_log_sq (log 4 + 4) hx) (by measurability)
          intro y hy; simp at hy
          have:1 < y:=by linarith
          have:0 < log y:=log_pos this
          gcongr; exact E₁p.le (by linarith)
        _ = _ := integ_div_mul_log_sq (log 4 + 4) hx
    grw [this]
    grind
theorem E₂p.bound:E₂p =O[atTop] (fun x ↦ 1 / log x):=by
    simp only [one_div,isBigO_iff,norm_eq_abs,norm_inv,eventually_atTop]
    use log 4 + 6 + E₁,2
    intro x hx
    convert E₂p.abs_le hx using 1
    have:0 < log x:=by apply log_pos; linarith
    grind [abs_of_pos this]
theorem E₂p.bound':E₂p =o[atTop] (fun _ ↦ (1:ℝ)):=E₂p.bound.trans_isLittleO inv_log_eq_o_one
lemma HasSum_log_one_sub_one_div_prime {p:ℕ} (hp:p.Prime) :
    HasSum (fun n:ℕ ↦ (-1:ℝ) / (( n + 1) * p ^ (n + 1))) (log (1 - 1 / p)):=by
  convert! Real.hasSum_pow_div_log_of_abs_lt_one (x:=1 / p) _|>.neg using 1
  · ext
    rw [div_pow,one_pow,div_div]
    ring
  · ring
  · simp only [one_div,abs_inv,Nat.abs_cast]
    exact inv_lt_one_of_one_lt₀ (mod_cast hp.one_lt)
lemma E₂Λ_sub_E₂p_tendsto :
    Tendsto (E₂Λ - E₂p) atTop (nhds 0):=by
  exact isLittleO_one_iff ℝ|>.mp <| E₂Λ.bound'.sub E₂p.bound'
noncomputable abbrev M_eq_f (n:ℕ) :=
    if ¬n.Prime then Λ n /(n * log n) else 0
lemma E₂Λ_sub_E₂p_eq (x:ℝ) :
    E₂Λ x - E₂p x = ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n - (γ - M):=by
  calc
  _ = ∑ n ∈ Ioc 0 ⌊x⌋₊, Λ n / (n * log n) - ∑ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime,(1:ℝ) / p - (γ - M):=by ring
  _ = _ := by
    rw [sum_filter, ← sum_sub_distrib]
    congr
    ext n
    split_ifs with hn
    · rw [vonMangoldt_apply_prime hn]
      have:log n ≠ 0:=by simp; grind [hn.two_le]
      field
    · ring
lemma M_eq_f.sum_tendsto :
    Tendsto (fun (x:ℝ) ↦ ∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_f n) atTop (nhds (γ - M)):=by
  apply tendsto_sub_nhds_zero_iff.mp
  convert E₂Λ_sub_E₂p_tendsto using 1
  ext
  rw [← E₂Λ_sub_E₂p_eq]
  simp
lemma M_eq_f.sum_tendsto' :
    Tendsto (fun (N:ℕ) ↦ ∑ n ∈ range N,M_eq_f n) atTop (nhds (γ - M)):=by
  have:Tendsto (fun (N:ℕ) ↦ (∑ n ∈ Ioc 0 ⌊(N:ℝ)⌋₊, M_eq_f n)) atTop (nhds (γ - M)):=M_eq_f.sum_tendsto.comp tendsto_natCast_atTop_atTop
  simp_rw [Nat.floor_natCast] at this
  apply (this.comp (tendsto_sub_atTop_nat 1)).congr'
  filter_upwards [eventually_ge_atTop 1] with N hn
  rw [Nat.range_eq_Icc_zero_sub_one, ← add_sum_Ioc_eq_sum_Icc] <;> grind
lemma M_eq_f.HasSum :
    HasSum M_eq_f (γ - M):=by
  refine hasSum_iff_tendsto_nat_of_nonneg (fun n ↦ ?_) _|>.mpr M_eq_f.sum_tendsto'
  unfold M_eq_f
  split_ifs with hn
  · rfl
  · exact div_nonneg vonMangoldt_nonneg (by positivity)
lemma M_eq_f.sum_primes :
    ∑' (p:Nat.Primes),M_eq_f p = 0:=by
  convert! tsum_zero with p
  grind
lemma tsum_primes_eq_tsum_ite (f:ℕ → ℝ) :
    ∑' (n:Nat.Primes),f n = ∑' (n:ℕ),if n.Prime then f n else 0:=by
  convert! _root_.tsum_subtype Nat.Prime f using 2
  ext
  simp [Set.indicator]
  congr
lemma tsum_M_eq_f_eq_tsum :
    -∑' (n:ℕ),M_eq_f n = ∑' p:ℕ,if p.Prime then log (1 - 1 / p) + 1 / p else 0:=by
  rw [tsum_eq_tsum_primes_add_tsum_primes_of_support_subset_prime_powers M_eq_f.HasSum.summable
    (fun n hn ↦ (by simp_all [vonMangoldt_ne_zero_iff])),M_eq_f.sum_primes,zero_add,
    tsum_primes_eq_tsum_ite (fun p ↦ ∑' (k:ℕ),M_eq_f (p ^ (k + 2))), ← tsum_neg]
  refine tsum_congr fun n ↦ ?_
  split_ifs with hn
  · rw [← HasSum_log_one_sub_one_div_prime hn|>.tsum_eq,HasSum_log_one_sub_one_div_prime hn|>.summable.tsum_eq_zero_add]
    simp only [ite_not,Nat.cast_pow,log_pow,Nat.cast_add,Nat.cast_ofNat,CharP.cast_eq_zero,
      zero_add,pow_one,one_mul,Nat.cast_one,one_div]
    trans -∑' (k:ℕ),(1:ℝ) / ((k + 2) * n ^ (k + 2))
    · congr
      ext k
      have : ¬(Nat.Prime (n ^ (k + 2))):=by exact Nat.Prime.not_prime_pow (by grind)
      simp only [this, ↓reduceIte,one_div,mul_inv_rev]
      rw [vonMangoldt_apply_pow (by grind),vonMangoldt_apply_prime hn]
      have:log n ≠ 0:=by simp; grind [hn.two_le]
      field
    · rw [← tsum_neg]
      ring_nf
      congr
      ext
      ring_nf
  · ring
theorem M.eq:M = γ + ∑' p:ℕ,if p.Prime then log (1 - 1 / p) + 1 / p else 0:=by
  rw [← tsum_M_eq_f_eq_tsum,M_eq_f.HasSum.tsum_eq]
  ring
noncomputable def E₃ (x:ℝ):ℝ := ∑ p ∈ Ioc 0 ⌊ x ⌋₊ with p.Prime,log (1 - (1:ℝ) / p) + log (log x) + eulerMascheroniConstant
theorem prod_one_minus_div_prime_eq {x:ℝ} (hx:1 < x) :
    ∏ p ∈ Ioc 0 ⌊x⌋₊ with p.Prime,(1 - (1:ℝ) / p) =
      exp (-eulerMascheroniConstant) * exp (E₃ x) / log x:=by
  have hlog:0 < log x:=log_pos hx
  have hpos : ∀ {p:ℕ},p.Prime → (0:ℝ) < 1 - 1 / p:=fun {p} hp ↦ by
    have:(2:ℝ) ≤ p:=mod_cast hp.two_le
    grind [one_div_le_one_div_of_le two_pos this]
  rw [E₃,exp_add,exp_add,exp_sum,exp_log hlog,exp_neg,
    prod_congr rfl fun p hp ↦ exp_log (hpos (mem_filter.mp hp).2)]
  field_simp
noncomputable abbrev M_eq_summand (p:ℕ):=if p.Prime then log (1 - 1 / p) + 1 / p else 0
lemma M_eq_summand_bound (n:ℕ) :
    |M_eq_summand n| ≤ 2 / n ^ 2:=by
  unfold M_eq_summand
  split_ifs with h
  · trans 1 / n ^ 2 / (1 - 1 / n)
    · convert abs_log_sub_add_sum_range_le (x:=1 / n) _ 1 using 1
      · rw [add_comm]
        simp
      · rw [abs_of_nonneg (by simp)]
        ring
      · simpa using inv_lt_one_of_one_lt₀ (mod_cast h.one_lt)
    rw [(by ring:(2:ℝ) / n ^ 2 = 1 / n ^ 2 / (1 / 2))]
    gcongr
    suffices (1:ℝ) / n ≤ 1 / 2 by linarith
    gcongr
    exact_mod_cast h.two_le
  · rw [abs_zero]
    positivity
lemma M_eq_summable:Summable M_eq_summand:=by
  apply Summable.of_abs
  exact Summable.of_nonneg_of_le (by simp) M_eq_summand_bound (Summable.const_div (by simp) _)
lemma tsum_M_eq_summand_eq :
    ∑' (n:ℕ),M_eq_summand n = M - γ:=by
  rw [M.eq]
  grind
lemma sum_one_div_sq_le {N:ℝ} (hN:1 ≤ N) :
    ∑' (n:ℕ),(1:ℝ) / (n + N) ^ 2 ≤ 2 / N:=by
  grw [AntitoneOn.tsum_le_integral (f:=(fun t ↦ 1 / (t + N) ^ 2))]
  · have hd : ∀ x ∈ Set.Ici 0,HasDerivAt (fun t ↦ -1 / (t + N)) (1 / (x + N) ^ 2) x:=by
      intro t ht
      convert! HasDerivAt.fun_div (d':=(1:ℝ)) (hasDerivAt_const ..) _ _ using 1
      · ring
      · simpa using hasDerivAt_id' t
      · simp at ht
        linarith
    have lim:Tendsto (fun t ↦ -1 / (t + N)) atTop (nhds 0):=by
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
  · convert! integrableOn_add_rpow_Ioi_of_lt (by norm_num:(-2:ℝ) < -1) (by linarith : -N < 0) using 2
    simp
  · exact fun _ _ ↦ (by positivity)
lemma sum_M_eq_summand_le {N:ℕ} (hN:0 < N) :
    |∑ n ∈ range N,M_eq_summand n - (M - γ)| ≤ 4 / N:=by
  rw [← tsum_M_eq_summand_eq, ← M_eq_summable.sum_add_tsum_nat_add N]
  simp only [sub_add_cancel_left,abs_neg]
  rw [← norm_eq_abs]
  have summable:=summable_nat_add_iff N|>.mpr M_eq_summable.norm
  apply norm_tsum_le_tsum_norm summable|>.trans
  apply Summable.tsum_le_tsum (fun _ ↦ M_eq_summand_bound _) summable _|>.trans
  · conv => lhs; arg 1; ext; rw [← mul_one_div]
    rw [tsum_mul_left]
    push_cast
    grw [sum_one_div_sq_le (mod_cast hN)]
    ring_nf
    rfl
  · exact (summable_nat_add_iff N|>.mpr (summable_one_div_nat_pow.mpr one_lt_two))|>.const_div _
lemma sum_M_eq_summand_le' {x:ℝ} (hx:2 ≤ x) :
    |∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)| ≤ 4 / x:=by
  have:=sum_M_eq_summand_le (by grind:0 < ⌊x⌋₊ + 1)
  rw [Nat.range_eq_Icc_zero_sub_one _ (by grind), ← add_sum_Ioc_eq_sum_Icc (by grind),
    (by simp:M_eq_summand 0 = 0),zero_add] at this
  simp only [add_tsub_cancel_right,Nat.cast_add,Nat.cast_one] at this
  grw [this]
  gcongr
  exact Nat.lt_floor_add_one _|>.le
theorem E₃.abs_le : ∃ C, ∀ x,2 ≤ x → |E₃ x| ≤ C / log x:=by
  unfold E₃
  refine ⟨4 + (log 4 + 6 + E₁),fun x hx ↦ ?_⟩
  calc
  _ = |(∑ n ∈ Ioc 0 ⌊x⌋₊, M_eq_summand n - (M - γ)) - E₂p x| := by
    unfold E₂p
    have (n:ℕ):M_eq_summand n = (if n.Prime then log (1 - 1 / n) else 0) + (if n.Prime then (1:ℝ) / n else 0):=by
      unfold M_eq_summand
      split_ifs
      · rfl
      · ring
    simp_rw [this]
    rw [sum_filter,sum_filter,sum_add_distrib,γ.eq_eulerMascheroni]
    ring_nf
  _ ≤ _ := by
    grw [abs_sub,E₂p.abs_le hx,sum_M_eq_summand_le' hx]
    have:4 / x ≤ 4 / log x:=by
      gcongr
      · exact log_pos (by linarith)
      · exact log_le_self (by linarith)
    grw [this]
    rw [← add_div]
theorem E₃.bound:E₃ =O[atTop] (fun x ↦ 1 / log x):=by
    simp only [isBigO_iff,norm_eq_abs,eventually_atTop]
    obtain ⟨ C,hC ⟩:=E₃.abs_le
    use C,2
    convert hC using 3 with x hx
    have:0 < log x:=by apply log_pos; linarith
    have:0 < 1 / log x:=by positivity
    grind [abs_of_pos this]
theorem E₃.bound':E₃ =o[atTop] (fun _ ↦ (1:ℝ)):=E₃.bound.trans_isLittleO inv_log_eq_o_one
end Mertens
end H2RotatedEuler
section
open Filter Finset Real
open scoped Classical Topology Interval BigOperators

namespace RoughInput
def ProductData:Prop :=
  ∃ M K:ℝ,0<K∧∀ n:ℕ,2≤n→
    let P:=(Ioc 0 n).filter Nat.Prime
    |(∑ p∈P,(1:ℝ)/p)-(log (log n)+M)|≤K/log n∧
    ∃ E:ℝ,|E|≤K/log n∧(∏ p∈P,(1-(1:ℝ)/p))=exp (-eulerMascheroniConstant)*exp E/log n
private theorem same_primes (n:ℕ) :
    (Ioc 0 n).filter Nat.Prime = (range (n+1)).filter Nat.Prime:=by
  ext p
  simp only [mem_filter,mem_Ioc,mem_range]
  constructor
  · rintro ⟨⟨_,hp⟩,hprime⟩
    exact ⟨Nat.lt_succ_of_le hp,hprime⟩
  · rintro ⟨hp,hprime⟩
    exact ⟨⟨hprime.pos,Nat.le_of_lt_succ hp⟩,hprime⟩

theorem second (h:ProductData) :
    ∃ B C:ℝ, ∀ n:ℕ,2 ≤ n →
      |(∑ p ∈ (range (n+1)).filter Nat.Prime,(1:ℝ)/p) - (log (log n)+B)| ≤ C / log n:=by
  obtain ⟨B,C,_,hb⟩:=h
  refine ⟨B,C,fun n hn => ?_⟩
  rw [← same_primes n]
  exact (hb n hn).1

end RoughInput

set_option maxHeartbeats 1800000 in
private theorem tail_product:RoughInput.ProductData:=by
  obtain ⟨C,hC⟩:=Mertens.E₃.abs_le
  let K:=max 1 (max (log 4 + 6 + Mertens.E₁) C)
  have hK:1 ≤ K:=le_max_left _ _
  refine ⟨Mertens.M,K,zero_lt_one.trans_le hK,?_⟩
  intro n hn
  have hn':2 ≤ (n:ℝ):=by exact_mod_cast hn
  have hl:0 < log (n:ℝ):=log_pos (by linarith)
  constructor
  · have h:=(Mertens.E₂p.abs_le hn').trans
      (div_le_div_of_nonneg_right ((le_max_left _ C).trans (le_max_right 1 _)) hl.le)
    simpa only [Mertens.E₂p,Nat.floor_natCast,sub_add_eq_sub_sub] using h
  · refine ⟨Mertens.E₃ n,(hC _ hn').trans
      (div_le_div_of_nonneg_right ((le_max_right _ C).trans (le_max_right 1 _)) hl.le),?_⟩
    simpa only [Nat.floor_natCast] using Mertens.prod_one_minus_div_prime_eq (x:=(n:ℝ)) (by linarith)

end
/-!
Reciprocal prime sums with moving endpoints and the lower bound for the twin Euler product.
The following source fragments have been selected in dependency order, with local
scope and explicit hypotheses for the preceding estimates. Adapted in part from
Bombieri-Vinogradov in Lean 0.1.4 and goldbach-lean at 9d4c3a4 (Apache-2.0).
-/
namespace AnalyticNumberTheory.Mertens
end AnalyticNumberTheory.Mertens
namespace H1ShellCounts
end H1ShellCounts
namespace H1Transfer
end H1Transfer
namespace MathlibNt.SieveTheory.MertensTheorem
end MathlibNt.SieveTheory.MertensTheorem
namespace TwinH2
end TwinH2
namespace TwinH2.Iwaniec
end TwinH2.Iwaniec
/- TwinH2Shells -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def twinEulerConstant:ℝ :=
  ∏' p:ℕ,if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
end TwinH2
end
/- TwinH2LinearSieve -/
section
open Filter Finset Real
open scoped BigOperators
namespace TwinH2
noncomputable def oddSievePrimes (z:ℝ):Finset ℕ :=
  (Finset.range (⌊z⌋₊ + 1)).filter (fun p => p.Prime ∧ 2 < p ∧ (p:ℝ) < z)
theorem mem_oddSievePrimes {z:ℝ} {p:ℕ} :
    p ∈ oddSievePrimes z ↔ p.Prime ∧ 2 < p ∧ (p:ℝ) < z:=by
  constructor
  · exact fun hp => (Finset.mem_filter.mp hp).2
  · intro hp
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_floor hp.2.2.le)),hp⟩
end TwinH2
end
/- AnalyticNumberTheory.Mertens.Basic -/
section
namespace AnalyticNumberTheory.Mertens
open Finset Real
def primesUpTo (x:ℕ):Finset ℕ :=
  (range (x + 1)).filter Nat.Prime
@[simp]
theorem mem_primesUpTo {p x:ℕ}:p ∈ primesUpTo x ↔ p.Prime ∧ p ≤ x:=by
  simp [primesUpTo,and_comm]
end AnalyticNumberTheory.Mertens
end
/- MathlibNt.SieveTheory.Arithmetic.MertensTheorem -/
section
namespace MathlibNt.SieveTheory.MertensTheorem
open Filter Real Finset
open scoped Topology
noncomputable def primeReciprocalSum (x:ℕ):ℝ :=
  ((range (x + 1)).filter Nat.Prime).sum (fun p => 1 / (p:ℝ))
section
theorem mertens_second_theorem :
    ∃ B₁:ℝ, ∃ C:ℝ,
      ∀ x:ℕ,2 ≤ x →
        |primeReciprocalSum x - (log (log x) + B₁)| ≤ C / log x :=
  RoughInput.second tail_product
end
end MathlibNt.SieveTheory.MertensTheorem
end
/- H1SwitchingFactors -/
section
open Finset Real TwinH2 TwinH2.Iwaniec
namespace H1Transfer
noncomputable section
def switchingPrimes (w z:ℝ):Finset ℕ :=
  oddSievePrimes z \ oddSievePrimes w
theorem mem_switchingPrimes {r:ℕ} {w z:ℝ} :
    r ∈ switchingPrimes w z ↔ r.Prime ∧ 2 < r ∧ w ≤ (r:ℝ) ∧ (r:ℝ) < z:=by
  rw [switchingPrimes,mem_sdiff]
  constructor
  · rintro ⟨h,hn⟩
    obtain ⟨hp,h₂,hz⟩:=mem_oddSievePrimes.mp h
    exact ⟨hp,h₂,le_of_not_gt (fun hw => hn (mem_oddSievePrimes.mpr ⟨hp,h₂,hw⟩)),hz⟩
  · rintro ⟨hp,h₂,hw,hz⟩
    exact ⟨mem_oddSievePrimes.mpr ⟨hp,h₂,hz⟩,fun h => hw.not_gt (mem_oddSievePrimes.mp h).2.2⟩
end
end H1Transfer
end
/- H1AWuPrimeIntervalMass -/
section
open Finset Filter Real H1Transfer
open MathlibNt.SieveTheory.MertensTheorem
open scoped Topology
namespace H1AWu
private theorem reciprocalPrimeInterval_eq_sub {A B:ℕ} (hAB:A ≤ B) :
    (∑ p ∈ (Ioc A B).filter Nat.Prime,1/(p:ℝ)) =
      primeReciprocalSum B-primeReciprocalSum A:=by
  let S (n:ℕ):=(range (n+1)).filter Nat.Prime
  have hsub:S A ⊆ S B:=by
    intro p hp
    have h:=mem_filter.mp hp
    exact mem_filter.mpr ⟨mem_range.mpr (by have:=mem_range.mp h.1; omega),h.2⟩
  have hdiff:S B \ S A = (Ioc A B).filter Nat.Prime:=by
    ext p
    change p ∈ S B \ S A ↔ p ∈ (Ioc A B).filter Nat.Prime
    rw [Finset.mem_sdiff]
    simp only [S,mem_filter,mem_range,mem_Ioc]
    constructor
    · rintro ⟨⟨hB,hprime⟩,hA⟩
      exact ⟨⟨by have hn : ¬p < A+1:=fun h => hA ⟨h,hprime⟩; omega,by omega⟩,hprime⟩
    · rintro ⟨⟨hA,hB⟩,hprime⟩
      exact ⟨⟨by omega,hprime⟩,fun h => by have:=h.1; omega⟩
  rw [← hdiff]
  exact (eq_sub_iff_add_eq).2 (sum_sdiff hsub)
section
theorem exists_reciprocalPrimeInterval_log_error :
    ∃ C:ℝ,0 ≤ C ∧ ∀ A B:ℕ,2 ≤ A → A ≤ B →
      |(∑ p ∈ (Ioc A B).filter Nat.Prime,1/(p:ℝ)) -
        (log (log (B:ℝ))-log (log (A:ℝ)))| ≤ C/log (A:ℝ):=by
  obtain ⟨M,C,hM⟩:=mertens_second_theorem
  refine ⟨2*|C|, by positivity, ?_⟩
  intro A B hA hAB
  have hB:=hA.trans hAB
  have hA₁:1 < (A:ℝ):=by exact_mod_cast (by omega:1 < A)
  have hlogA:=log_pos hA₁
  have hlogAB:=log_le_log (zero_lt_one.trans hA₁) (by exact_mod_cast hAB:(A:ℝ) ≤ B)
  have hlogB:=hlogA.trans_le hlogAB
  let e (N:ℕ):=primeReciprocalSum N-(log (log (N:ℝ))+M)
  have hEA : |e A| ≤ |C|/log (A:ℝ):=(hM A hA).trans
    (div_le_div_of_nonneg_right (le_abs_self _) hlogA.le)
  have hEB : |e B| ≤ |C|/log (A:ℝ):=(hM B hB).trans
    ((div_le_div_of_nonneg_right (le_abs_self _) hlogB.le).trans
      (div_le_div_of_nonneg_left (abs_nonneg _) hlogA hlogAB))
  rw [reciprocalPrimeInterval_eq_sub hAB]
  have hdiff:primeReciprocalSum B-primeReciprocalSum A -
      (log (log (B:ℝ))-log (log (A:ℝ))) = e B-e A:=by
    dsimp only [e]
    ring
  rw [hdiff]
  calc
    _ ≤ |e B|+|e A| := by simpa only [sub_eq_add_neg,abs_neg] using abs_add_le (e B) (-e A)
    _ ≤ |C|/log (A:ℝ)+|C|/log (A:ℝ):=add_le_add hEB hEA
    _ = _ := by ring
end
theorem switchingPrimes_eq_ceil_interval {w z:ℝ} (hw:3 ≤ w) (hwz:w ≤ z) :
    switchingPrimes w z = (Ioc (⌈w⌉₊-1) (⌈z⌉₊-1)).filter Nat.Prime:=by
  have hwceil:0 < ⌈w⌉₊ := Nat.lt_ceil.mpr (by simp only [Nat.cast_zero]; linarith only [hw])
  have hzceil:0 < ⌈z⌉₊ := hwceil.trans_le (Nat.ceil_mono hwz)
  ext p
  rw [mem_switchingPrimes,mem_filter,mem_Ioc]
  constructor
  · rintro ⟨hp, _, hwp,hpz⟩
    have hwp' : ⌈w⌉₊ ≤ p:=Nat.ceil_le.mpr hwp
    have hpz':p < ⌈z⌉₊ := Nat.lt_ceil.mpr hpz
    exact ⟨⟨by omega,by omega⟩,hp⟩
  · rintro ⟨⟨hl,hu⟩,hp⟩
    have hwp:w ≤ (p:ℝ):=Nat.ceil_le.mp (by omega)
    have hpz:(p:ℝ) < z:=Nat.lt_ceil.mp (by omega)
    have h₂:2 < p:=by exact_mod_cast (by linarith:(2:ℝ) < (p:ℝ))
    exact ⟨hp,h₂,hwp,hpz⟩
section
theorem exists_switchingPrimes_reciprocal_log_error :
    ∃ C:ℝ,0 ≤ C ∧ ∀ w z:ℝ,3 ≤ w → w ≤ z →
      let A := ⌈w⌉₊-1
      let B := ⌈z⌉₊-1
      |(∑ p ∈ switchingPrimes w z,1/(p:ℝ)) -
        (log (log (B:ℝ))-log (log (A:ℝ)))| ≤ C/log (A:ℝ):=by
  obtain ⟨C,hC,h⟩:=exists_reciprocalPrimeInterval_log_error
  refine ⟨C,hC,?_⟩
  intro w z hw hwz
  dsimp only
  rw [switchingPrimes_eq_ceil_interval hw hwz]
  have hw':3 ≤ ⌈w⌉₊ := by exact_mod_cast hw.trans (Nat.le_ceil w)
  exact h _ _ (by omega) (Nat.sub_le_sub_right (Nat.ceil_mono hwz) 1)
end
private theorem log_log_ceil_sub_one_error (w:ℝ) (hw:3 ≤ w) :
    let A:ℝ:=((⌈w⌉₊-1:ℕ):ℝ)
    0 ≤ log (log w)-log (log A) ∧
      log (log w)-log (log A) ≤ 1/(2*log A):=by
  let A:ℝ:=((⌈w⌉₊-1:ℕ):ℝ)
  have hwn:3 ≤ ⌈w⌉₊ := by exact_mod_cast hw.trans (Nat.le_ceil w)
  have hA₂:2 ≤ A:=by
    dsimp only [A]
    exact_mod_cast (by omega:2 ≤ ⌈w⌉₊-1)
  have hAt:A < w:=Nat.lt_ceil.mp (by omega)
  have hAt':w ≤ A+1:=by
    have he:((⌈w⌉₊ : ℕ):ℝ) = A+1:=by
      dsimp [A]
      rw [Nat.cast_sub (by omega:1 ≤ ⌈w⌉₊),Nat.cast_one]
      ring
    rw [← he]
    exact Nat.le_ceil w
  have hA₀:0 < A:=by linarith
  have hw₀:0 < w:=by linarith
  have hlA:0 < log A:=log_pos (by linarith)
  have hlw:0 < log w:=log_pos (by linarith)
  have h₁:(log w-log A) ≤ (w-A)/A:=by
    rw [← log_div hw₀.ne' hA₀.ne', ← div_sub_one hA₀.ne']
    exact log_le_sub_one_of_pos (div_pos hw₀ hA₀)
  have h₂:log (log w)-log (log A) ≤ (log w-log A)/log A:=by
    rw [← log_div hlw.ne' hlA.ne', ← div_sub_one hlA.ne']
    exact log_le_sub_one_of_pos (div_pos hlw hlA)
  constructor
  · exact sub_nonneg.mpr (log_le_log hlA (log_le_log hA₀ hAt.le))
  · refine h₂.trans ?_
    calc
      _ ≤ (1/A)/log A:=div_le_div_of_nonneg_right
        (h₁.trans (div_le_div_of_nonneg_right (by linarith) hA₀.le)) hlA.le
      _ ≤ (1/2)/log A:=div_le_div_of_nonneg_right
        (one_div_le_one_div_of_le (by norm_num) hA₂) hlA.le
      _ = _ := by rw [div_div]
section
theorem eventually_switchingPrimes_reciprocal_rpow {η tolerance:ℝ}
    (hη:0 < η) (hTol:0 < tolerance) :
    ∀ᶠ x:ℝ in atTop, ∀ a b:ℝ,η ≤ a → a ≤ b →
      |(∑ p ∈ switchingPrimes (x^a) (x^b),1/(p:ℝ))-log (b/a)| ≤ tolerance:=by
  obtain ⟨C,hC,hCbound⟩:=exists_switchingPrimes_reciprocal_log_error
  let T:=exp ((C+1)/tolerance)
  have hT:0 < T:=exp_pos _
  filter_upwards [eventually_gt_atTop (1:ℝ),
    (tendsto_rpow_atTop hη).eventually_ge_atTop (max 3 (T+1))] with x hx hxη
  intro a b ha hab
  have hx₀:0 < x:=zero_lt_one.trans hx
  have hxlog:0 < log x:=log_pos hx
  have ha₀:0 < a:=hη.trans_le ha
  have hb₀:0 < b:=ha₀.trans_le hab
  let w:=x^a
  let z:=x^b
  have hwM:max 3 (T+1) ≤ w:=hxη.trans (rpow_le_rpow_of_exponent_le hx.le ha)
  have hw:3 ≤ w:=(le_max_left _ _).trans hwM
  have hwz:w ≤ z:=rpow_le_rpow_of_exponent_le hx.le hab
  let A:ℝ:=((⌈w⌉₊-1:ℕ):ℝ)
  let B:ℝ:=((⌈z⌉₊-1:ℕ):ℝ)
  have hwa:w ≤ A+1:=by
    have h3:3 ≤ ⌈w⌉₊ := by exact_mod_cast hw.trans (Nat.le_ceil w)
    have he:((⌈w⌉₊ : ℕ):ℝ) = A+1:=by
      dsimp [A]
      rw [Nat.cast_sub (by omega:1 ≤ ⌈w⌉₊),Nat.cast_one]
      ring
    rw [← he]
    exact Nat.le_ceil w
  have hTA:T ≤ A:=by linarith only [(le_max_right 3 (T+1)).trans hwM,hwa]
  have hAlog:0 < log A:=log_pos (by linarith)
  have hAB:A ≤ B:=by
    change ((⌈w⌉₊-1:ℕ):ℝ) ≤ ((⌈z⌉₊-1:ℕ):ℝ)
    exact_mod_cast Nat.sub_le_sub_right (Nat.ceil_mono hwz) 1
  have hAlogB:log A ≤ log B:=log_le_log (by linarith) hAB
  have hW:=log_log_ceil_sub_one_error w hw
  have hZ:=log_log_ceil_sub_one_error z (hw.trans hwz)
  have hE:=hCbound w z hw hwz
  let s := ∑ p ∈ switchingPrimes w z,1/(p:ℝ)
  have hE' : |s-(log (log B)-log (log A))| ≤ C/log A:=hE
  have hW' : |log (log w)-log (log A)| ≤ 1/(2*log A):=by
    rw [abs_of_nonneg hW.1]
    exact hW.2
  have hZ' : |log (log z)-log (log B)| ≤ 1/(2*log A):=by
    rw [abs_of_nonneg hZ.1]
    exact hZ.2.trans (one_div_le_one_div_of_le (by positivity)
      (mul_le_mul_of_nonneg_left hAlogB (by norm_num)))
  have hmain:log (log z)-log (log w) = log (b/a):=by
    dsimp [w,z]
    rw [log_rpow hx₀,log_rpow hx₀,log_mul hb₀.ne' hxlog.ne',log_mul ha₀.ne' hxlog.ne',
      log_div hb₀.ne' ha₀.ne']
    ring
  have hEq:s-log (b/a) = (s-(log (log B)-log (log A))) +
      (log (log w)-log (log A)) -(log (log z)-log (log B)):=by
    rw [← hmain]
    ring
  change |s-log (b/a)| ≤ tolerance
  rw [hEq]
  have hlogT:(C+1)/tolerance ≤ log A:=by
    have h:=log_le_log hT hTA
    simpa only [T,log_exp] using h
  calc
    _ ≤ |s-(log (log B)-log (log A))|+|log (log w)-log (log A)|+
        |log (log z)-log (log B)| := by
      calc
        _ ≤ |(s-(log (log B)-log (log A)))+(log (log w)-log (log A))|+
            |log (log z)-log (log B)| := by
          simpa only [sub_eq_add_neg,abs_neg] using abs_add_le
            ((s-(log (log B)-log (log A)))+(log (log w)-log (log A)))
            (-(log (log z)-log (log B)))
        _ ≤ _ := add_le_add (abs_add_le _ _) le_rfl
    _ ≤ C/log A+1/(2*log A)+1/(2*log A):=add_le_add (add_le_add hE' hW') hZ'
    _ = (C+1)/log A:=by field_simp [hAlog.ne']; ring
    _ ≤ _ := (div_le_iff₀ hAlog).2 (by
      have h:=(div_le_iff₀ hTol).mp hlogT
      linarith only [h])
end
end H1AWu
end
/- H1SquareExceptions -/
section
open Filter Finset Real H1ShellCounts
open scoped Topology Classical
namespace H1Transfer
noncomputable section
private theorem inv_sq_step {b:ℝ} (hb:1 ≤ b) :
    1/(b+1)^2 ≤ 1/b - 1/(b+1):=by
  have hb':0 < b:=by linarith
  have hs:0 < b+1:=by linarith
  rw [show 1/b - 1/(b+1) = 1/(b*(b+1)) by
    field_simp
    ring]
  exact one_div_le_one_div_of_le (mul_pos hb' hs) (by nlinarith)
theorem sum_inv_sq_le {k N:ℕ} (hk:0 < k) :
    (∑ q ∈ Ioc k N,1/(q:ℝ)^2) ≤ 1/(k:ℝ):=by
  by_cases h:k ≤ N
  · have hstrong:(∑ q ∈ Ioc k N,1/(q:ℝ)^2) ≤ 1/(k:ℝ)-1/(N:ℝ):=by
      induction N,h using Nat.le_induction with
      | base => simp
      | succ b hb ih =>
        rw [sum_Ioc_succ_top hb]
        push_cast
        have hb':(1:ℝ) ≤ b:=by exact_mod_cast (hk.trans_le hb)
        linarith [inv_sq_step hb']
    exact hstrong.trans (sub_le_self _ (by positivity))
  · have he:Ioc k N = ∅ := eq_empty_iff_forall_notMem.mpr fun q hq =>
      h ((mem_Ioc.mp hq).1.le.trans (mem_Ioc.mp hq).2)
    rw [he,sum_empty]
    positivity
end
end H1Transfer
end
/- H1EulerDensity -/
section
open Filter Finset Real AnalyticNumberTheory.Mertens
open scoped BigOperators Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
def twinFactor (p:ℕ):ℝ :=
  if p.Prime ∧ 2 < p then 1 - 1 / ((p:ℝ)-1)^2 else 1
def twinPartial (n:ℕ):ℝ := ∏ p ∈ range (n+1),twinFactor p
theorem twinFactor_bounds (p:ℕ):0 ≤ twinFactor p ∧ twinFactor p ≤ 1:=by
  unfold twinFactor
  split_ifs with h
  · have hp:(2:ℝ) < p:=by exact_mod_cast h.2
    have hpos:0 < (p:ℝ)-1:=by linarith
    have hden:1 ≤ ((p:ℝ)-1)^2:=by nlinarith [sq_nonneg ((p:ℝ)-2)]
    exact ⟨sub_nonneg.mpr ((div_le_one (sq_pos_of_pos hpos)).mpr hden),
      sub_le_self _ (div_nonneg (by norm_num) (sq_nonneg _))⟩
  · norm_num
theorem tendsto_twinPartial:Tendsto twinPartial atTop (𝓝 twinEulerConstant):=by
  let F:Finset ℕ → ℝ:=fun s => ∏ p ∈ s,twinFactor p
  have hmono:Antitone F:=fun _ _ h =>
    prod_le_prod_of_subset_of_le_one h
      (fun p _ => (twinFactor_bounds p).1) (fun p _ _ => (twinFactor_bounds p).2)
  have hbd:BddBelow (Set.range F):=by
    refine ⟨0, ?_⟩
    rintro _ ⟨s,rfl⟩
    exact prod_nonneg fun p _ => (twinFactor_bounds p).1
  have hp:HasProd twinFactor (⨅ s,F s):=tendsto_atTop_ciInf hmono hbd
  have hr:Tendsto (fun n:ℕ => range (n+1)) atTop atTop:=by
    apply tendsto_atTop.2
    intro s
    filter_upwards [eventually_ge_atTop (s.sup id)] with n hn
    intro p hps
    exact mem_range.mpr (Nat.lt_succ_of_le ((le_sup (f:=id) hps).trans hn))
  change Tendsto twinPartial atTop (𝓝 (∏' p,twinFactor p))
  rw [hp.tprod_eq]
  exact (tendsto_atTop_ciInf hmono hbd).comp hr
theorem twinPartial_eq_prime_product (n:ℕ) :
    twinPartial n = ∏ p ∈ (primesUpTo n).erase 2,(1 - 1 / ((p:ℝ)-1)^2):=by
  have hfilter:(range (n+1)).filter (fun p:ℕ => p.Prime ∧ 2 < p) =
      (primesUpTo n).erase 2:=by
    ext p
    simp only [mem_filter,mem_range,mem_erase,mem_primesUpTo]
    constructor
    · rintro ⟨h₁,hp,h₂⟩
      exact ⟨by omega,hp,by omega⟩
    · rintro ⟨h₂,hp,h₁⟩
      have htwo:=hp.two_le
      exact ⟨by omega,hp,by omega⟩
  unfold twinPartial twinFactor
  rw [← hfilter,prod_filter]
end
end TwinH2.Iwaniec
end
/- H1TwinConstantRefined -/
section
open Filter Finset TwinH2 AnalyticNumberTheory.Mertens
open scoped Topology Classical
namespace TwinH2.Iwaniec
noncomputable section
private theorem twinRefined_prefix:(66060418/100000000:ℝ) ≤ twinPartial 229:=by
  have hp:(primesUpTo 229).erase 2 =
      ({3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,
        67,71,73,79,83,89,97,101,103,107,109,113,127,131,137,
        139,149,151,157,163,167,173,179,181,191,193,197,199,211,
        223,227,229}:Finset ℕ):=by decide +kernel
  rw [twinPartial_eq_prime_product,hp]
  norm_num
private theorem twinRefined_sum_split {M:Type*} [AddCommMonoid M]
    {a b c:ℕ} (hab:a ≤ b) (hbc:b ≤ c) (f:ℕ → M) :
    (∑ p ∈ Ioc a c,f p) = (∑ p ∈ Ioc a b,f p) + (∑ p ∈ Ioc b c,f p):=by
  have hU:Ioc a b ∪ Ioc b c = Ioc a c:=by
    ext p
    simp only [mem_union,mem_Ioc]
    omega
  have hD:Disjoint (Ioc a b) (Ioc b c):=disjoint_left.mpr fun p hp hq =>
    (mem_Ioc.mp hq).1.not_ge (mem_Ioc.mp hp).2
  rw [← hU,sum_union hD]
private def twinRefinedTrialDivisors:List ℕ :=
  [2,3,5,7,11,13,17,19,23,29,31,37,41,43,47,53,59,61,67,71,73,79]
private def twinRefinedScaledDeficit (p:ℕ):ℕ :=
  let d:=(p-1)^2
  if twinRefinedTrialDivisors.all (fun q => decide (¬ q ∣ p)) then (100000000000+d-1)/d else 0
private theorem twinRefined_deficit_le_scaled {p:ℕ} (hp:229 < p) :
    1-twinFactor p ≤ (twinRefinedScaledDeficit p:ℝ)/100000000000:=by
  by_cases hprime:p.Prime
  · have htest:twinRefinedTrialDivisors.all (fun q => decide (¬ q ∣ p)) = true:=by
      simp only [List.all_eq_true,decide_eq_true_eq]
      intro q hq hqp
      have hq':1 < q ∧ q ≤ 79:=by
        simp only [twinRefinedTrialDivisors,List.mem_cons,List.not_mem_nil,or_false] at hq
        omega
      rcases (Nat.dvd_prime hprime).mp hqp with h₁ | h₂ <;> omega
    let d:=(p-1)^2
    have hd:0 < d:=pow_pos (by omega) 2
    let m:=(100000000000+d-1)/d
    have hscaled:100000000000 ≤ m*d:=by
      have h₁:=Nat.mod_add_div (100000000000+d-1) d
      have h₂:=Nat.mod_lt (100000000000+d-1) hd
      dsimp [m]
      rw [mul_comm]
      omega
    have hdR:(d:ℝ) = ((p:ℝ)-1)^2:=by
      dsimp [d]
      rw [Nat.cast_pow,Nat.cast_sub (by omega),Nat.cast_one]
    have hd₀:0 < (d:ℝ):=by exact_mod_cast hd
    have hnum:(100000000000:ℝ) ≤ (m:ℝ)*(d:ℝ):=by exact_mod_cast hscaled
    have hbound:=(div_le_div_iff₀ hd₀ (by norm_num:(0:ℝ) < 100000000000)).2
      (by simpa using hnum:(1:ℝ)*100000000000 ≤ (m:ℝ)*(d:ℝ))
    rw [twinFactor,if_pos ⟨hprime,by omega⟩,sub_sub_cancel, ← hdR,
      twinRefinedScaledDeficit,if_pos htest]
    exact hbound
  · simp [twinFactor,hprime]
    positivity
private theorem twinRefined_tail_residue {n a:ℕ} {S:Finset ℕ} (ha:1 ≤ a)
    (hS : ∀ p ∈ S,p ∈ Ioc 15000 n ∧ p%6 = a) :
    (∑ p ∈ S,1/((p:ℝ)-1)^2) ≤ 1/(36*2499:ℝ):=by
  let f (p:ℕ):=p/6
  have hUpper (p:ℕ) (hp:p ∈ S):2499 < f p ∧ f p ≤ n:=by
    obtain ⟨hlo,hhi⟩:=mem_Ioc.mp (hS p hp).1
    dsimp only [f]
    omega
  have hInj:Set.InjOn f (↑S:Set ℕ):=by
    intro p hp q hq he
    have h₁:=(hS p hp).2
    have h₂:=(hS q hq).2
    dsimp only [f] at he
    omega
  have hImage:S.image f ⊆ Ioc 2499 n:=by
    intro j hj
    obtain ⟨p,hp,rfl⟩:=mem_image.mp hj
    exact mem_Ioc.mpr (hUpper p hp)
  calc
    _ ≤ ∑ p ∈ S,(1/36:ℝ)*(1/(f p:ℝ)^2):=by
      apply sum_le_sum
      intro p hp
      have hrem:=(hS p hp).2
      have hfloor:6*f p ≤ p-1:=by dsimp only [f]; omega
      have hp₀:1 ≤ p:=by have h:=(mem_Ioc.mp (hS p hp).1).1; omega
      have hf₀:0 < (f p:ℝ):=Nat.cast_pos.mpr (by have h:=(hUpper p hp).1; omega)
      have hf:6*(f p:ℝ) ≤ (p:ℝ)-1:=by exact_mod_cast hfloor
      calc
        _ ≤ 1/(6*(f p:ℝ))^2:=div_le_div_of_nonneg_left zero_le_one
          (pow_pos (by positivity) _) (pow_le_pow_left₀ (by positivity) hf _)
        _ = _ := by field_simp [hf₀.ne'] <;> ring
    _ = (1/36:ℝ)*∑ j ∈ S.image f,1/(j:ℝ)^2:=by rw [mul_sum,sum_image hInj]
    _ ≤ (1/36:ℝ)*∑ j ∈ Ioc 2499 n,1/(j:ℝ)^2 :=
      mul_le_mul_of_nonneg_left (sum_le_sum_of_subset_of_nonneg hImage (fun _ _ _ => by positivity))
        (by norm_num)
    _ ≤ (1/36:ℝ)*(1/2499):=mul_le_mul_of_nonneg_left
      (H1Transfer.sum_inv_sq_le (k:=2499) (N:=n) (by decide)) (by norm_num)
    _ = _ := by norm_num
private theorem twinRefined_tail (n:ℕ) :
    (∑ p ∈ Ioc 15000 n,(1-twinFactor p)) ≤ 1/(18*2499:ℝ):=by
  let S:=(Ioc 15000 n).filter Nat.Prime
  let A:=S.filter (fun p => p%6 = 1)
  let B:=S.filter (fun p => p%6 = 5)
  have hmod (p:ℕ) (hp:p ∈ S):p%6 = 1 ∨ p%6 = 5:=by
    have hlo:=(mem_Ioc.mp (mem_filter.mp hp).1).1
    have hprime:=(mem_filter.mp hp).2
    have h₂:p%2 ≠ 0:=by
      intro h
      rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h) with hh | hh <;> omega
    have h₃:p%3 ≠ 0:=by
      intro h
      rcases (Nat.dvd_prime hprime).mp (Nat.dvd_of_mod_eq_zero h) with hh | hh <;> omega
    have hr₂:p%6%2 ≠ 0:=by rwa [Nat.mod_mod_of_dvd p (by decide:2 ∣ 6)]
    have hr₃:p%6%3 ≠ 0:=by rwa [Nat.mod_mod_of_dvd p (by decide:3 ∣ 6)]
    have hr:=Nat.mod_lt p (by decide:0 < 6)
    omega
  have hU:A ∪ B = S:=by
    ext p
    simp only [A,B,mem_union,mem_filter]
    exact ⟨fun h => h.elim And.left And.left,fun hp =>
      (hmod p hp).elim (fun h => Or.inl ⟨hp,h⟩) (fun h => Or.inr ⟨hp,h⟩)⟩
  have hD:Disjoint A B:=disjoint_left.mpr fun p hp hq => by
    have h₁:=(mem_filter.mp hp).2
    have h₂:=(mem_filter.mp hq).2
    omega
  calc
    _ = ∑ p ∈ S,1/((p:ℝ)-1)^2:=by
      rw [show S = (Ioc 15000 n).filter Nat.Prime from rfl,sum_filter]
      apply sum_congr rfl
      intro p hp
      have hlo:=(mem_Ioc.mp hp).1
      have htwo:2 < p:=by omega
      by_cases h:p.Prime <;> simp [twinFactor,h,htwo]
    _ = (∑ p ∈ A,1/((p:ℝ)-1)^2) + (∑ p ∈ B,1/((p:ℝ)-1)^2):=by
      rw [← hU,sum_union hD]
    _ ≤ 1/(36*2499:ℝ) + 1/(36*2499:ℝ):=add_le_add
      (twinRefined_tail_residue (a:=1) le_rfl (fun p hp =>
        ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩))
      (twinRefined_tail_residue (a:=5) (by decide) (fun p hp =>
        ⟨(mem_filter.mp (mem_filter.mp hp).1).1,(mem_filter.mp hp).2⟩))
    _ = _ := by norm_num
private theorem twinRefined_product_deficit (S:Finset ℕ) :
    1-(∑ p ∈ S,(1-twinFactor p)) ≤ ∏ p ∈ S,twinFactor p:=by
  induction S using Finset.induction_on with
  | empty => simp
  | insert p S hp ih =>
      rw [sum_insert hp,prod_insert hp]
      have hc:=twinFactor_bounds p
      have hsum:0 ≤ ∑ q ∈ S,(1-twinFactor q) :=
        sum_nonneg fun q _ => sub_nonneg.mpr (twinFactor_bounds q).2
      have h:=mul_le_mul_of_nonneg_left ih hc.1
      nlinarith only [h,mul_nonneg (sub_nonneg.mpr hc.2) hsum]
private theorem twinRefined_block_1000 :
    (∑ p ∈ Ioc 229 1000,twinRefinedScaledDeficit p) ≤ 54274714:=by decide +kernel
private theorem twinRefined_block_2000 :
    (∑ p ∈ Ioc 1000 2000,twinRefinedScaledDeficit p) ≤ 6878047:=by decide +kernel
private theorem twinRefined_block_3000 :
    (∑ p ∈ Ioc 2000 3000,twinRefinedScaledDeficit p) ≤ 2126866:=by decide +kernel
private theorem twinRefined_block_4000 :
    (∑ p ∈ Ioc 3000 4000,twinRefinedScaledDeficit p) ≤ 1000938:=by decide +kernel
private theorem twinRefined_block_5000 :
    (∑ p ∈ Ioc 4000 5000,twinRefinedScaledDeficit p) ≤ 597824:=by decide +kernel
private theorem twinRefined_block_6000 :
    (∑ p ∈ Ioc 5000 6000,twinRefinedScaledDeficit p) ≤ 380551:=by decide +kernel
private theorem twinRefined_block_7000 :
    (∑ p ∈ Ioc 6000 7000,twinRefinedScaledDeficit p) ≤ 280729:=by decide +kernel
private theorem twinRefined_block_8000 :
    (∑ p ∈ Ioc 7000 8000,twinRefinedScaledDeficit p) ≤ 194272:=by decide +kernel
private theorem twinRefined_block_9000 :
    (∑ p ∈ Ioc 8000 9000,twinRefinedScaledDeficit p) ≤ 160974:=by decide +kernel
private theorem twinRefined_block_10000 :
    (∑ p ∈ Ioc 9000 10000,twinRefinedScaledDeficit p) ≤ 133739:=by decide +kernel
private theorem twinRefined_block_11000 :
    (∑ p ∈ Ioc 10000 11000,twinRefinedScaledDeficit p) ≤ 105602:=by decide +kernel
private theorem twinRefined_block_12000 :
    (∑ p ∈ Ioc 11000 12000,twinRefinedScaledDeficit p) ≤ 87129:=by decide +kernel
private theorem twinRefined_block_13000 :
    (∑ p ∈ Ioc 12000 13000,twinRefinedScaledDeficit p) ≤ 76375:=by decide +kernel
private theorem twinRefined_block_14000 :
    (∑ p ∈ Ioc 13000 14000,twinRefinedScaledDeficit p) ≤ 65471:=by decide +kernel
private theorem twinRefined_block_15000 :
    (∑ p ∈ Ioc 14000 15000,twinRefinedScaledDeficit p) ≤ 56095:=by decide +kernel
set_option maxRecDepth 20000 in
set_option maxHeartbeats 4000000 in
private theorem twinRefined_certificate :
    (∑ p ∈ Ioc 229 15000,twinRefinedScaledDeficit p) ≤ 66419326:=by
  rw [
    twinRefined_sum_split (a:=229) (b:=1000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=1000) (b:=2000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=2000) (b:=3000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=3000) (b:=4000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=4000) (b:=5000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=5000) (b:=6000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=6000) (b:=7000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=7000) (b:=8000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=8000) (b:=9000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=9000) (b:=10000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=10000) (b:=11000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=11000) (b:=12000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=12000) (b:=13000) (c:=15000) (by decide) (by decide),
    twinRefined_sum_split (a:=13000) (b:=14000) (c:=15000) (by decide) (by decide)]
  let term:ℕ → ℕ→ℕ:=fun a b => ∑ p ∈ Ioc a b,twinRefinedScaledDeficit p
  have addBound {a b c:ℕ} (d e:ℕ) (h:term d e ≤ a) (j:b ≤ c):term d e+b≤a+c:=by omega
  have h15:term 14000 15000 ≤ 56095:=twinRefined_block_15000
  have h14:term 13000 14000+(term 14000 15000) ≤ 121566 :=
    @addBound 65471 (term 14000 15000) 56095 13000 14000 twinRefined_block_14000 h15
  have h13:term 12000 13000+(term 13000 14000+(term 14000 15000)) ≤ 197941 :=
    @addBound 76375 (term 13000 14000+(term 14000 15000)) 121566 12000 13000 twinRefined_block_13000 h14
  have h12:term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))) ≤ 285070 :=
    @addBound 87129 (term 12000 13000+(term 13000 14000+(term 14000 15000))) 197941 11000 12000 twinRefined_block_12000 h13
  have h11:term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))) ≤ 390672 :=
    @addBound 105602 (term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))) 285070 10000 11000 twinRefined_block_11000 h12
  have h10:term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))) ≤ 524411 :=
    @addBound 133739 (term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))) 390672 9000 10000 twinRefined_block_10000 h11
  have h9:term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))) ≤ 685385 :=
    @addBound 160974 (term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))) 524411 8000 9000 twinRefined_block_9000 h10
  have h8:term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))) ≤ 879657 :=
    @addBound 194272 (term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))) 685385 7000 8000 twinRefined_block_8000 h9
  have h7:term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))) ≤ 1160386 :=
    @addBound 280729 (term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))) 879657 6000 7000 twinRefined_block_7000 h8
  have h6:term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))) ≤ 1540937 :=
    @addBound 380551 (term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))) 1160386 5000 6000 twinRefined_block_6000 h7
  have h5:term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))) ≤ 2138761 :=
    @addBound 597824 (term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))) 1540937 4000 5000 twinRefined_block_5000 h6
  have h4:term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))) ≤ 3139699 :=
    @addBound 1000938 (term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))) 2138761 3000 4000 twinRefined_block_4000 h5
  have h3:term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))) ≤ 5266565 :=
    @addBound 2126866 (term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))) 3139699 2000 3000 twinRefined_block_3000 h4
  have h2:term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))))) ≤ 12144612 :=
    @addBound 6878047 (term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000))))))))))))) 5266565 1000 2000 twinRefined_block_2000 h3
  have h1:term 229 1000+(term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))))) ≤ 66419326 :=
    @addBound 54274714 (term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))))) 12144612 229 1000 twinRefined_block_1000 h2
  change (term 229 1000+(term 1000 2000+(term 2000 3000+(term 3000 4000+(term 4000 5000+(term 5000 6000+(term 6000 7000+(term 7000 8000+(term 8000 9000+(term 9000 10000+(term 10000 11000+(term 11000 12000+(term 12000 13000+(term 13000 14000+(term 14000 15000)))))))))))))))≤66419326
  exact h1
theorem twinEulerConstant_ge_66015:(66015/100000:ℝ) ≤ twinEulerConstant:=by
  refine le_of_tendsto_of_tendsto tendsto_const_nhds tendsto_twinPartial ?_
  filter_upwards [eventually_ge_atTop (15000:ℕ)] with n hn
  have hbounded:(∑ p ∈ Ioc 229 15000,(1-twinFactor p)) ≤ 66419326/100000000000:=by
    calc
      _ ≤ ∑ p ∈ Ioc 229 15000,(twinRefinedScaledDeficit p:ℝ)/100000000000 :=
        sum_le_sum fun p hp => twinRefined_deficit_le_scaled (mem_Ioc.mp hp).1
      _ ≤ _ := by
        rw [← sum_div, ← Nat.cast_sum]
        exact div_le_div_of_nonneg_right (Nat.cast_le.mpr twinRefined_certificate) (by norm_num)
  have hdef:(∑ p ∈ Ioc 229 n,(1-twinFactor p)) ≤
      66419326/100000000000 + 1/(18*2499:ℝ):=by
    rw [twinRefined_sum_split (b:=15000) (by decide) hn]
    exact add_le_add hbounded (twinRefined_tail n)
  have htail:=(sub_le_sub_left hdef 1).trans (twinRefined_product_deficit (Ioc 229 n))
  have hI:Ico 230 (n+1) = Ioc 229 n:=by
    ext p
    simp only [mem_Ioc,mem_Ico]
    omega
  have hprod:=prod_range_mul_prod_Ico twinFactor (show 230 ≤ n+1 by omega)
  rw [hI] at hprod
  change twinPartial 229 * (∏ p ∈ Ioc 229 n,twinFactor p) = twinPartial n at hprod
  rw [← hprod]
  calc
    _ ≤ (66060418/100000000:ℝ)*(1-(66419326/100000000000 + 1/(18*2499))):=by norm_num
    _ ≤ _ := mul_le_mul twinRefined_prefix htail (by norm_num)
      ((by norm_num:(0:ℝ) ≤ 66060418/100000000).trans twinRefined_prefix)
end
end TwinH2.Iwaniec
end

open Filter Finset Real H1Transfer
open scoped Classical Topology BigOperators
set_option maxRecDepth 6000 in
set_option maxHeartbeats 6000000 in
theorem OMA.solution:OMA.R_TwinPrimes_twin_primes_R2_H1_R4_H4_R1_H3_R1.H1:=by
  refine ⟨?_,TwinH2.Iwaniec.twinEulerConstant_ge_66015⟩
  intro η ε hη hε
  filter_upwards [H1AWu.eventually_switchingPrimes_reciprocal_rpow hη hε]
    with x hx
  intro u v hu hv
  have he :
      switchingPrimes (x^u) (x^v) =
        (Ico ⌈x^u⌉₊ ⌈x^v⌉₊).filter (fun p=>p.Prime∧2<p):=by
    ext p
    rw [mem_switchingPrimes,mem_filter,mem_Ico]
    rw [Nat.ceil_le,Nat.lt_ceil]
    tauto
  simpa only [he] using hx u v hu hv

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
