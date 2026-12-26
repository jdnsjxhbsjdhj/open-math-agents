import OMAReductions.R_mo_365621_R1_H2_R1_H2_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

/-!
Proof of mo-365621.R1.H2.R1.H2.R1.H3.R1.H1:
Quasi-GRH on Re(s) > 5/8 implies a uniform logarithmic vertical-strip bound on
  -(L'(s, chi) / L(s, chi)) - (if d = 1 then (s - 1)^(-1) else 0)
for all primitive Dirichlet characters chi of conductor d >= 1 and all s with Re(s) >= 21/32, s != 1.

Structure:
  1. Abel summation and analytic continuation of Mellin integrals on Re(s) > 0.
  2. Uniform upper bounds on regularized zeta (d = 1) and LFunction chi (d >= 2, chi != 1)
     on 1/2 <= Re(s) <= 4.
  3. Uniform lower bound 1/4 <= ||L(2 + it, chi)|| via telescoping tail of sum 1/n^2.
  4. Holomorphic logarithm on a ball, Borel-Caratheodory bound, and Cauchy circle derivative bound.
  5. Assembly for Re(s) >= 2 and 21/32 <= Re(s) <= 2.
-/

namespace OMA.P_mo_365621_R1_H2_R1_H2_R1_H3_R1_H1

open Complex MeasureTheory Set Filter Topology DirichletCharacter
open scoped ArithmeticFunction.vonMangoldt BigOperators

section AbelAndMellin

private noncomputable def stepSum (a : ℕ → ℂ) (x : ℝ) : ℂ :=
  ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n

private lemma stepSum_const_on_Ico (a : ℕ → ℂ) (k : ℕ) {t : ℝ} (ht1 : (k : ℝ) ≤ t)
    (ht2 : t < ((k + 1 : ℕ) : ℝ)) :
    stepSum a t = stepSum a (k : ℝ) := by
  unfold stepSum
  have hfl : ⌊t⌋₊ = k := (Nat.floor_eq_iff (le_trans (Nat.cast_nonneg k) ht1)).mpr
    ⟨ht1, by exact_mod_cast ht2⟩
  rw [hfl, Nat.floor_natCast]

private lemma measurable_stepSum (a : ℕ → ℂ) : Measurable (stepSum a) := by
  have h : stepSum a = (fun k : ℕ => ∑ n ∈ Finset.Icc 1 k, a n) ∘ Nat.floor := rfl
  rw [h]
  exact Measurable.comp (measurable_of_countable _) Nat.measurable_floor

private lemma intervalIntegral_stepSum_unit (a : ℕ → ℂ) (k : ℕ) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ), HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    ∫ t in (k : ℝ)..((k + 1 : ℕ) : ℝ), stepSum a t * φ' t =
      stepSum a (k : ℝ) * (φ ((k + 1 : ℕ) : ℝ) - φ (k : ℝ)) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (k : ℝ) ((k + 1 : ℕ) : ℝ) →
      stepSum a t * φ' t = stepSum a (k : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
      rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
    rw [stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne)]
  rw [intervalIntegral.integral_congr_ae hae, intervalIntegral.integral_const_mul,
    intervalIntegral.integral_eq_sub_of_hasDerivAt hd (hc.intervalIntegrable)]

private lemma intervalIntegrable_stepSum_mul_unit (a : ℕ → ℂ) (k : ℕ) {φ' : ℝ → ℂ}
    (hc : ContinuousOn φ' (Set.uIcc (k : ℝ) ((k + 1 : ℕ) : ℝ))) :
    IntervalIntegrable (fun t => stepSum a t * φ' t) volume (k : ℝ) ((k + 1 : ℕ) : ℝ) := by
  have hle : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by push_cast; linarith
  have hconst : IntervalIntegrable (fun t => stepSum a (k : ℝ) * φ' t) volume (k : ℝ)
      ((k + 1 : ℕ) : ℝ) :=
    (hc.intervalIntegrable).const_mul _
  refine hconst.congr_ae ?_
  refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
  have hne : ∀ᵐ t ∂volume, t ≠ ((k + 1 : ℕ) : ℝ) := by
    rw [ae_iff]; simp
  filter_upwards [hne] with t hne ht
  rw [Set.uIoc_of_le hle, Set.mem_Ioc] at ht
  rw [stepSum_const_on_Ico a k ht.1.le (lt_of_le_of_ne ht.2 hne)]

private lemma abel_summation_general (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) {φ φ' : ℝ → ℂ}
    (hd : ∀ t ∈ Set.Icc (1 : ℝ) x, HasDerivAt φ (φ' t) t)
    (hc : ContinuousOn φ' (Set.Icc (1 : ℝ) x)) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * φ (n : ℝ) =
      stepSum a x * φ x - ∫ t in (1 : ℝ)..x, stepSum a t * φ' t := by
  have hN1 : 1 ≤ ⌊x⌋₊ := Nat.le_floor (by exact_mod_cast hx)
  have hfl_le : (⌊x⌋₊ : ℝ) ≤ x := Nat.floor_le (zero_le_one.trans hx)
  have hint_nat : ∀ N : ℕ, 1 ≤ N → (N : ℝ) ≤ x →
      IntervalIntegrable (fun t => stepSum a t * φ' t) volume (1 : ℝ) (N : ℝ) ∧
      ∑ n ∈ Finset.Icc 1 N, a n * φ (n : ℝ) =
        stepSum a (N : ℝ) * φ (N : ℝ) - ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * φ' t := by
    intro N hN
    induction N, hN using Nat.le_induction with
    | base =>
      intro _
      simp [stepSum]
    | succ m hm ih =>
      intro hm1
      have hm_le : (m : ℝ) ≤ x := le_trans (by push_cast; linarith) hm1
      obtain ⟨hint_m, heq_m⟩ := ih hm_le
      have hsub_u : Set.uIcc (m : ℝ) ((m + 1 : ℕ) : ℝ) ⊆ Set.Icc (1 : ℝ) x := by
        rw [Set.uIcc_of_le (by push_cast; linarith)]
        intro t ht
        have hm1R : (1 : ℝ) ≤ (m : ℝ) := Nat.one_le_cast.mpr hm
        exact ⟨le_trans hm1R ht.1, le_trans ht.2 hm1⟩
      have hint_step := intervalIntegrable_stepSum_mul_unit a m (hc.mono hsub_u)
      have hval_step := intervalIntegral_stepSum_unit a m (fun t ht => hd t (hsub_u ht))
        (hc.mono hsub_u)
      refine ⟨hint_m.trans hint_step, ?_⟩
      rw [← intervalIntegral.integral_add_adjacent_intervals hint_m hint_step, hval_step]
      have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      have hnot : m + 1 ∉ Finset.Icc 1 m := by simp
      have hstep_succ : stepSum a ((m + 1 : ℕ) : ℝ) = stepSum a (m : ℝ) + a (m + 1) := by
        unfold stepSum
        rw [Nat.floor_natCast, Nat.floor_natCast, hIcc, Finset.sum_insert hnot]
        ring
      rw [hIcc, Finset.sum_insert hnot, heq_m, hstep_succ]
      ring
  obtain ⟨hint_N, heq_N⟩ := hint_nat ⌊x⌋₊ hN1 hfl_le
  have hsub_tail : Set.uIcc (⌊x⌋₊ : ℝ) x ⊆ Set.Icc (1 : ℝ) x := by
    rw [Set.uIcc_of_le hfl_le]
    intro t ht
    exact ⟨le_trans (Nat.one_le_cast.mpr hN1) ht.1, ht.2⟩
  have htail_ae : ∀ᵐ t ∂volume, t ∈ Set.uIoc (⌊x⌋₊ : ℝ) x →
      stepSum a t * φ' t = stepSum a (⌊x⌋₊ : ℝ) * φ' t := by
    have hne : ∀ᵐ t ∂volume, t ≠ x := by rw [ae_iff]; simp
    filter_upwards [hne] with t hne ht
    rw [Set.uIoc_of_le hfl_le, Set.mem_Ioc] at ht
    have hlt : t < ((⌊x⌋₊ + 1 : ℕ) : ℝ) := lt_trans (lt_of_le_of_ne ht.2 hne) (by
      push_cast; exact Nat.lt_floor_add_one x)
    rw [stepSum_const_on_Ico a ⌊x⌋₊ ht.1.le hlt]
  have hint_tail : IntervalIntegrable (fun t => stepSum a t * φ' t) volume (⌊x⌋₊ : ℝ) x := by
    refine ((hc.mono hsub_tail).intervalIntegrable.const_mul (stepSum a (⌊x⌋₊ : ℝ))).congr_ae ?_
    refine (ae_restrict_iff' measurableSet_uIoc).mpr ?_
    filter_upwards [htail_ae] with t ht hmem using (ht hmem).symm
  have hval_tail : ∫ t in (⌊x⌋₊ : ℝ)..x, stepSum a t * φ' t =
      stepSum a (⌊x⌋₊ : ℝ) * (φ x - φ (⌊x⌋₊ : ℝ)) := by
    rw [intervalIntegral.integral_congr_ae htail_ae, intervalIntegral.integral_const_mul,
      intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t ht => hd t (hsub_tail ht))
        (hc.mono hsub_tail).intervalIntegrable]
  have hstep_x : stepSum a x = stepSum a (⌊x⌋₊ : ℝ) := by
    unfold stepSum; rw [Nat.floor_natCast]
  rw [← intervalIntegral.integral_add_adjacent_intervals hint_N hint_tail, hval_tail, heq_N,
    hstep_x]
  ring

private lemma abel_summation_dirichlet (a : ℕ → ℂ) {x : ℝ} (hx : 1 ≤ x) (s : ℂ) :
    ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * (n : ℂ) ^ (-s) =
      stepSum a x * (x : ℂ) ^ (-s) + s * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have hd : ∀ t ∈ Set.Icc (1 : ℝ) x,
      HasDerivAt (fun u : ℝ => (u : ℂ) ^ (-s)) ((-s) * (t : ℂ) ^ (-s - 1)) t := by
    intro t ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun u : ℝ => (u : ℂ) ^ (-s)) =ᶠ[𝓝 t]
        fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)) := by
      filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
      have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
      rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu.le]
    have h1 : HasDerivAt (fun u : ℝ => cexp ((Real.log u : ℂ) * (-s)))
        (cexp ((Real.log t : ℂ) * (-s)) * (((t⁻¹ : ℝ) : ℂ) * (-s))) t :=
      (((Real.hasDerivAt_log ht0.ne').ofReal_comp).mul_const (-s)).cexp
    refine (h1.congr_of_eventuallyEq hfun).congr_deriv ?_
    have hcp : cexp ((Real.log t : ℂ) * (-s)) = (t : ℂ) ^ (-s) := by
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hcp, Complex.cpow_sub _ _ htC, Complex.cpow_one]
    push_cast; field_simp
  have hc : ContinuousOn (fun t : ℝ => (-s) * (t : ℂ) ^ (-s - 1)) (Set.Icc (1 : ℝ) x) := by
    refine continuousOn_const.mul ?_
    have hcont_exp : ContinuousOn (fun t : ℝ => cexp ((Real.log t : ℂ) * (-s - 1)))
        (Set.Icc (1 : ℝ) x) := by
      refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
      refine Complex.continuous_ofReal.comp_continuousOn ?_
      exact Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans_le ht.1).ne'
    refine hcont_exp.congr fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans_le ht.1
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    dsimp only
    rw [Complex.cpow_def_of_ne_zero htC, ← Complex.ofReal_log ht0.le]
  have hab := abel_summation_general a hx hd hc
  have hcast : ∀ n ∈ Finset.Icc 1 ⌊x⌋₊, a n * ((n : ℝ) : ℂ) ^ (-s) = a n * (n : ℂ) ^ (-s) := by
    intro n _; push_cast; rfl
  rw [Finset.sum_congr rfl hcast] at hab
  rw [hab]
  have hint : ∫ t in (1 : ℝ)..x, stepSum a t * ((-s) * (t : ℂ) ^ (-s - 1)) =
      (-s) * ∫ t in (1 : ℝ)..x, stepSum a t * (t : ℂ) ^ (-s - 1) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ => by ring
  rw [hint]
  ring

private lemma integrableOn_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    IntegrableOn (fun t : ℝ => E t * (t : ℂ) ^ (-s - 1)) (Ioi (1 : ℝ)) := by
  have hexp : θ - s.re - 1 < -1 := by linarith
  refine Integrable.mono' ((integrableOn_Ioi_rpow_of_lt hexp zero_lt_one).const_mul C) ?_ ?_
  · have hpow : Measurable (fun t : ℝ => (t : ℂ) ^ (-s - 1)) :=
      Complex.measurable_ofReal.pow_const (-s - 1)
    exact (hE.mul hpow).aestronglyMeasurable
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre : (-s - 1).re = -s.re - 1 := by simp
    rw [hre]
    calc ‖E t‖ * t ^ (-s.re - 1)
        ≤ (C * t ^ θ) * t ^ (-s.re - 1) :=
          mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.rpow_nonneg ht0.le _)
      _ = C * (t ^ θ * t ^ (-s.re - 1)) := by ring
      _ = C * t ^ (θ - s.re - 1) := by
          rw [← Real.rpow_add ht0]; congr 2; ring

private lemma hasDerivAt_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ}
    (hC : 0 ≤ C) (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re) :
    HasDerivAt (fun z : ℂ => ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-z - 1))
      (∫ t in Ioi (1 : ℝ), E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1))) s := by
  set δ : ℝ := (s.re - θ) / 2 with hδ_def
  have hδ0 : 0 < δ := by linarith
  set e : ℝ := δ / 2 with he_def
  have he0 : 0 < e := by linarith
  have hre : ∀ z ∈ Metric.ball s δ, θ + δ ≤ z.re := by
    intro z hz
    rw [Metric.mem_ball, dist_eq_norm] at hz
    have h1 := (abs_le.mp ((Complex.abs_re_le_norm (z - s)).trans hz.le)).1
    rw [Complex.sub_re] at h1
    linarith
  have hmeasF : ∀ z : ℂ, AEStronglyMeasurable (fun t : ℝ => E t * (t : ℂ) ^ (-z - 1))
      (volume.restrict (Ioi 1)) := fun z =>
    (hE.mul (Complex.measurable_ofReal.pow_const (-z - 1))).aestronglyMeasurable
  have hmeasF' : AEStronglyMeasurable
      (fun t : ℝ => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-s - 1)))
      (volume.restrict (Ioi 1)) :=
    (hE.mul (((Complex.measurable_ofReal.comp Real.measurable_log).neg).mul
      (Complex.measurable_ofReal.pow_const (-s - 1)))).aestronglyMeasurable
  have hint := integrableOn_mellin_of_rpow_bound hE hbd hs
  have hdom_int : Integrable (fun t : ℝ => C * e⁻¹ * t ^ (-1 - δ / 2))
      (volume.restrict (Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -1 - δ / 2 < -1) zero_lt_one).const_mul _
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := fun z t => E t * (t : ℂ) ^ (-z - 1))
    (F' := fun z t => E t * (-(Real.log t : ℂ) * (t : ℂ) ^ (-z - 1)))
    (Metric.ball_mem_nhds s hδ0)
    (Eventually.of_forall hmeasF) hint hmeasF' ?_ hdom_int ?_).2
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z hz => ?_)
    have ht1 : (1 : ℝ) < t := ht
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht1
    have hzr : θ + δ ≤ z.re := hre z hz
    have hlog : Real.log t ≤ e⁻¹ * t ^ e := by
      have := Real.log_le_rpow_div ht0.le he0
      linarith [show t ^ e / e = e⁻¹ * t ^ e by ring]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real,
      Real.norm_of_nonneg (Real.log_nonneg ht1.le),
      Complex.norm_cpow_eq_rpow_re_of_pos ht0]
    have hre_z : (-z - 1).re = -z.re - 1 := by simp
    rw [hre_z]
    have hz_pow : t ^ (-z.re - 1) ≤ t ^ (-(θ + δ) - 1) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hcomb : t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1)) = t ^ (-1 - δ / 2) := by
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1; linarith
    calc ‖E t‖ * (Real.log t * t ^ (-z.re - 1))
        ≤ (C * t ^ θ) * ((e⁻¹ * t ^ e) * t ^ (-(θ + δ) - 1)) := by
          refine mul_le_mul (hbd t ht1.le) ?_
            (mul_nonneg (Real.log_nonneg ht1.le) (Real.rpow_nonneg ht0.le _))
            (mul_nonneg hC (Real.rpow_nonneg ht0.le _))
          exact mul_le_mul hlog hz_pow (Real.rpow_nonneg ht0.le _) (by positivity)
      _ = C * e⁻¹ * (t ^ θ * (t ^ e * t ^ (-(θ + δ) - 1))) := by ring
      _ = C * e⁻¹ * t ^ (-1 - δ / 2) := by rw [hcomb]
  · refine (ae_restrict_iff' measurableSet_Ioi).mpr (Eventually.of_forall fun t ht z _ => ?_)
    have ht0 : (0 : ℝ) < t := zero_lt_one.trans ht
    have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
    have hfun : (fun w : ℂ => E t * (t : ℂ) ^ (-w - 1)) =
        fun w : ℂ => E t * cexp ((Real.log t : ℂ) * (-w - 1)) := by
      funext w
      rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    rw [hfun]
    have h1 : HasDerivAt (fun w : ℂ => (Real.log t : ℂ) * (-w - 1)) (-(Real.log t : ℂ)) z := by
      have h0 : HasDerivAt (fun w : ℂ => -w - 1) (-1 : ℂ) z := by
        simpa using (hasDerivAt_id' z).neg.sub_const (1 : ℂ)
      simpa using h0.const_mul (Real.log t : ℂ)
    refine (h1.cexp.const_mul (E t)).congr_deriv ?_
    rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
    ring

private lemma analyticOnNhd_mul_mellin_of_rpow_bound {E : ℝ → ℂ} (hE : Measurable E) {C θ : ℝ}
    (hC : 0 ≤ C) (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ θ) :
    AnalyticOnNhd ℂ (fun s : ℂ => s * ∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-s - 1))
      {s : ℂ | θ < s.re} := by
  have hopen : IsOpen {s : ℂ | θ < s.re} := isOpen_lt continuous_const Complex.continuous_re
  refine DifferentiableOn.analyticOnNhd (fun s hs => ?_) hopen
  exact (differentiableAt_id.mul
    (hasDerivAt_mellin_of_rpow_bound hE hC hbd hs).differentiableAt).differentiableWithinAt

private lemma LSeries_eq_mul_mellin_stepSum {a : ℕ → ℂ} {C θ : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum a t‖ ≤ C * t ^ θ) {s : ℂ} (hs : θ < s.re)
    (hsum : LSeriesSummable a s) :
    LSeries a s = s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1) := by
  have hLHS : Tendsto (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) atTop
      (𝓝 (LSeries a s)) := by
    have h1 := hsum.hasSum.tendsto_sum_nat
    have h2 : Tendsto (fun N : ℕ => ∑ n ∈ Finset.range (N + 1), LSeries.term a s n) atTop
        (𝓝 (LSeries a s)) :=
      h1.comp (tendsto_add_atTop_nat 1)
    refine h2.congr fun N => ?_
    have hset : Finset.range (N + 1) = insert 0 (Finset.Icc 1 N) := by
      ext n; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]; omega
    rw [hset, Finset.sum_insert (by simp : (0 : ℕ) ∉ Finset.Icc 1 N), LSeries.term_zero, zero_add]
    refine Finset.sum_congr rfl fun n hn => ?_
    have hn0 : n ≠ 0 := Nat.ne_of_gt (Finset.mem_Icc.mp hn).1
    rw [LSeries.term_of_ne_zero hn0, Complex.cpow_neg, div_eq_mul_inv]
  have hBdry : Tendsto (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s)) atTop (𝓝 0) := by
    have hpow : Tendsto (fun N : ℕ => C * ((N : ℝ) ^ (-(s.re - θ)))) atTop (𝓝 0) := by
      have h := ((tendsto_rpow_neg_atTop (sub_pos.mpr hs)).comp
        tendsto_natCast_atTop_atTop).const_mul C
      simpa using h
    refine squeeze_zero_norm' ?_ hpow
    filter_upwards [eventually_ge_atTop 1] with N hN
    have hN1 : (1 : ℝ) ≤ (N : ℝ) := Nat.one_le_cast.mpr hN
    have hN0 : (0 : ℝ) < (N : ℝ) := zero_lt_one.trans_le hN1
    rw [norm_mul, Complex.norm_natCast_cpow_of_pos hN, neg_re]
    calc ‖stepSum a (N : ℝ)‖ * (N : ℝ) ^ (-s.re)
        ≤ (C * (N : ℝ) ^ θ) * (N : ℝ) ^ (-s.re) :=
          mul_le_mul_of_nonneg_right (hbd (N : ℝ) hN1) (Real.rpow_nonneg hN0.le _)
      _ = C * ((N : ℝ) ^ θ * (N : ℝ) ^ (-s.re)) := by ring
      _ = C * (N : ℝ) ^ (-(s.re - θ)) := by
          rw [← Real.rpow_add hN0]; congr 2; ring
  have hint := integrableOn_mellin_of_rpow_bound (measurable_stepSum a) hbd hs
  have hInt : Tendsto (fun N : ℕ => ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    (intervalIntegral_tendsto_integral_Ioi 1 hint tendsto_id).comp tendsto_natCast_atTop_atTop
  have hRHS : Tendsto (fun N : ℕ =>
      stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))
      atTop (𝓝 (0 + s * ∫ t in Ioi (1 : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1))) :=
    hBdry.add (hInt.const_mul s)
  have hEq : (fun N : ℕ => ∑ n ∈ Finset.Icc 1 N, a n * (n : ℂ) ^ (-s)) =ᶠ[atTop]
      (fun N : ℕ => stepSum a (N : ℝ) * (N : ℂ) ^ (-s) +
        s * ∫ t in (1 : ℝ)..(N : ℝ), stepSum a t * (t : ℂ) ^ (-s - 1)) := by
    filter_upwards [eventually_ge_atTop 1] with N hN
    have h := abel_summation_dirichlet a (Nat.one_le_cast.mpr hN) s
    simpa [Nat.floor_natCast] using h
  simpa using tendsto_nhds_unique (hLHS.congr' hEq) hRHS

end AbelAndMellin

section UpperBounds

private noncomputable def fractNat (t : ℝ) : ℝ := t - (⌊t⌋₊ : ℝ)

private lemma fractNat_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ fractNat t :=
  sub_nonneg.mpr (Nat.floor_le ht)

private lemma fractNat_lt_one (t : ℝ) : fractNat t < 1 := by
  unfold fractNat
  linarith [Nat.lt_floor_add_one t]

private lemma norm_fractNat_le_one {t : ℝ} (ht : 0 ≤ t) :
    ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 := by
  rw [Complex.norm_real, Real.norm_of_nonneg (fractNat_nonneg ht)]
  exact (fractNat_lt_one t).le

private lemma measurable_fractNat : Measurable fractNat :=
  measurable_id.sub ((measurable_of_countable _).comp Nat.measurable_floor)

private noncomputable def zetaReg (z : ℂ) : ℂ :=
  1 + (z - 1) *
    (1 - z * ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))

private lemma zetaReg_one : zetaReg 1 = 1 := by
  simp [zetaReg]

private lemma differentiableOn_zetaReg : DifferentiableOn ℂ zetaReg {z : ℂ | 0 < z.re} := by
  have hE_meas : Measurable (fun t : ℝ => ((fractNat t : ℝ) : ℂ)) :=
    Complex.measurable_ofReal.comp measurable_fractNat
  have hE_bd : ∀ t : ℝ, 1 ≤ t → ‖((fractNat t : ℝ) : ℂ)‖ ≤ 1 * t ^ (0 : ℝ) := by
    intro t ht
    rw [Real.rpow_zero, mul_one]
    exact norm_fractNat_le_one (zero_le_one.trans ht)
  have hH_an := analyticOnNhd_mul_mellin_of_rpow_bound hE_meas zero_le_one hE_bd
  unfold zetaReg
  exact (differentiableOn_const 1).add
    ((differentiableOn_id.sub (differentiableOn_const 1)).mul
      ((differentiableOn_const 1).sub hH_an.differentiableOn))

private lemma zetaReg_eq_mul_riemannZeta {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1) :
    zetaReg z = (z - 1) * riemannZeta z := by
  set U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    show 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp; exact hy
    · nlinarith [show (0 : ℝ) < x.re from hx, show (0 : ℝ) < y.re from hy]
  have hLHS_an : AnalyticOnNhd ℂ zetaReg U := differentiableOn_zetaReg.analyticOnNhd hU_open
  have hRHS_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunctionTrivChar₁ 1) U :=
    (DirichletCharacter.differentiable_LFunctionTrivChar₁ 1).differentiableOn.analyticOnNhd hU_open
  have hEq_gt1 : ∀ w : ℂ, 1 < w.re → zetaReg w = (w - 1) * riemannZeta w := by
    intro w hw
    have hw0 : 0 < w.re := by linarith
    have hw1 : w ≠ 1 := by
      intro h; rw [h, Complex.one_re] at hw; linarith
    have hL_eq : LSeries (fun _ : ℕ => (1 : ℂ)) w = riemannZeta w := by
      have h1 := ArithmeticFunction.LSeries_zeta_eq_riemannZeta hw
      rw [ArithmeticFunction.LSeries_zeta_eq] at h1
      exact h1
    have hsum : LSeriesSummable (fun _ : ℕ => (1 : ℂ)) w := by
      have h1 := ArithmeticFunction.LSeriesSummable_zeta_iff.mpr hw
      refine h1.congr fun n => ?_
      rcases eq_or_ne n 0 with rfl | hn
      · simp [LSeries.term]
      · simp [LSeries.term, hn, ArithmeticFunction.zeta_apply]
    have hstep1 : ∀ t : ℝ, stepSum (fun _ : ℕ => (1 : ℂ)) t = (⌊t⌋₊ : ℂ) := by
      intro t; unfold stepSum; simp
    have hbd_step : ∀ t : ℝ, 1 ≤ t → ‖stepSum (fun _ : ℕ => (1 : ℂ)) t‖ ≤ 1 * t ^ (1 : ℝ) := by
      intro t ht
      rw [hstep1, Real.rpow_one, one_mul, Complex.norm_natCast]
      exact Nat.floor_le (zero_le_one.trans ht)
    have hmel := LSeries_eq_mul_mellin_stepSum hbd_step hw hsum
    rw [hL_eq] at hmel
    have hint_t : IntegrableOn (fun t : ℝ => (t : ℂ) ^ (-w)) (Ioi (1 : ℝ)) := by
      refine Integrable.mono' (integrableOn_Ioi_rpow_of_lt (by linarith : -w.re < -1) zero_lt_one)
        (Complex.measurable_ofReal.pow_const (-w)).aestronglyMeasurable ?_
      refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      rw [Complex.norm_cpow_eq_rpow_re_of_pos ht0, neg_re]
    have hval_t : ∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-w) = 1 / (w - 1) := by
      have hlim : Tendsto (fun M : ℝ => ∫ t in (1 : ℝ)..M, (t : ℂ) ^ (-w)) atTop
          (𝓝 (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-w))) :=
        intervalIntegral_tendsto_integral_Ioi 1 hint_t tendsto_id
      have hlim2 : Tendsto (fun M : ℝ => ((M : ℂ) ^ (1 - w) - 1) / (1 - w)) atTop
          (𝓝 (1 / (w - 1))) := by
        have hpow : Tendsto (fun M : ℝ => (M : ℂ) ^ (1 - w)) atTop (𝓝 0) := by
          refine squeeze_zero_norm' ?_ (tendsto_rpow_neg_atTop (sub_pos.mpr hw))
          filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
          have hM0 : 0 < M := zero_lt_one.trans_le hM
          rw [Complex.norm_cpow_eq_rpow_re_of_pos hM0]
          have : (1 - w).re = -(w.re - 1) := by simp
          rw [this]
        have hsub := (hpow.sub (tendsto_const_nhds (x := (1 : ℂ)))).div_const (1 - w)
        have hlim_eq : ((0 : ℂ) - 1) / (1 - w) = 1 / (w - 1) := by
          have hne1 : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
          have hne2 : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
          field_simp [hne1, hne2]
          ring
        rwa [hlim_eq] at hsub
      have hEv : (fun M : ℝ => ∫ t in (1 : ℝ)..M, (t : ℂ) ^ (-w)) =ᶠ[atTop]
          (fun M : ℝ => ((M : ℂ) ^ (1 - w) - 1) / (1 - w)) := by
        filter_upwards [eventually_ge_atTop (1 : ℝ)] with M hM
        have hd : ∀ t ∈ Set.uIcc (1 : ℝ) M,
            HasDerivAt (fun u : ℝ => (u : ℂ) ^ (1 - w) / (1 - w)) ((t : ℂ) ^ (-w)) t := by
          intro t ht
          rw [Set.uIcc_of_le hM] at ht
          have ht0 : 0 < t := zero_lt_one.trans_le ht.1
          have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
          have hne : 1 - w ≠ 0 := sub_ne_zero.mpr hw1.symm
          have hfun : (fun u : ℝ => (u : ℂ) ^ (1 - w)) =ᶠ[𝓝 t]
              fun u : ℝ => cexp ((Real.log u : ℂ) * (1 - w)) := by
            filter_upwards [isOpen_Ioi.mem_nhds ht0] with u hu
            have huC : (u : ℂ) ≠ 0 := by exact_mod_cast hu.ne'
            rw [Complex.cpow_def_of_ne_zero huC, Complex.ofReal_log hu.le]
          have h1 : HasDerivAt (fun u : ℝ => cexp ((Real.log u : ℂ) * (1 - w)))
              (cexp ((Real.log t : ℂ) * (1 - w)) * (((t⁻¹ : ℝ) : ℂ) * (1 - w))) t :=
            (((Real.hasDerivAt_log ht0.ne').ofReal_comp).mul_const (1 - w)).cexp
          have h2 := (h1.congr_of_eventuallyEq hfun).div_const (1 - w)
          refine h2.congr_deriv ?_
          have hcp : cexp ((Real.log t : ℂ) * (1 - w)) = (t : ℂ) ^ (1 - w) := by
            rw [Complex.cpow_def_of_ne_zero htC, Complex.ofReal_log ht0.le]
          have hcp2 : (t : ℂ) ^ (1 - w) = (t : ℂ) * (t : ℂ) ^ (-w) := by
            rw [sub_eq_add_neg, Complex.cpow_add _ _ htC, Complex.cpow_one]
          rw [hcp, hcp2]
          push_cast
          field_simp [htC, hne]
        have hc : ContinuousOn (fun t : ℝ => (t : ℂ) ^ (-w)) (Set.uIcc (1 : ℝ) M) := by
          rw [Set.uIcc_of_le hM]
          have hcont_exp : ContinuousOn (fun t : ℝ => cexp ((Real.log t : ℂ) * (-w)))
              (Set.Icc (1 : ℝ) M) := by
            refine ContinuousOn.cexp (ContinuousOn.mul ?_ continuousOn_const)
            refine Complex.continuous_ofReal.comp_continuousOn ?_
            exact Real.continuousOn_log.mono fun t ht => (zero_lt_one.trans_le ht.1).ne'
          refine hcont_exp.congr fun t ht => ?_
          have ht0 : 0 < t := zero_lt_one.trans_le ht.1
          have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
          dsimp only
          rw [Complex.cpow_def_of_ne_zero htC, ← Complex.ofReal_log ht0.le]
        rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd hc.intervalIntegrable]
        simp [sub_div]
      exact tendsto_nhds_unique (hlim.congr' hEv) hlim2
    have hint_fr : IntegrableOn (fun t : ℝ => ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1))
        (Ioi (1 : ℝ)) :=
      integrableOn_mellin_of_rpow_bound (Complex.measurable_ofReal.comp measurable_fractNat)
        (fun t ht => by
          rw [Real.rpow_zero, mul_one]
          exact norm_fractNat_le_one (zero_le_one.trans ht)) hw0
    have hsplit : ∫ t in Ioi (1 : ℝ), stepSum (fun _ : ℕ => (1 : ℂ)) t * (t : ℂ) ^ (-w - 1) =
        (∫ t in Ioi (1 : ℝ), (t : ℂ) ^ (-w)) -
          ∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-w - 1) := by
      rw [← integral_sub hint_t hint_fr]
      refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
      have ht0 : 0 < t := zero_lt_one.trans ht
      have htC : (t : ℂ) ≠ 0 := by exact_mod_cast ht0.ne'
      have hpow_eq : (t : ℂ) * (t : ℂ) ^ (-w - 1) = (t : ℂ) ^ (-w) := by
        rw [Complex.cpow_sub _ _ htC, Complex.cpow_one]
        field_simp [htC]
      rw [hstep1]
      unfold fractNat
      push_cast
      linear_combination hpow_eq
    rw [hsplit, hval_t] at hmel
    unfold zetaReg
    rw [hmel]
    have hne : w - 1 ≠ 0 := sub_ne_zero.mpr hw1
    field_simp [hne]
    ring
  have hRHS_eq : ∀ w : ℂ, w ≠ 1 →
      DirichletCharacter.LFunctionTrivChar₁ 1 w = (w - 1) * riemannZeta w := by
    intro w hw1
    unfold DirichletCharacter.LFunctionTrivChar₁
    rw [Function.update_of_ne hw1, DirichletCharacter.LFunctionTrivChar,
      DirichletCharacter.LFunction_modOne_eq]
  have hEv : zetaReg =ᶠ[𝓝 (2 : ℂ)] DirichletCharacter.LFunctionTrivChar₁ 1 := by
    have hopen1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    have hw1 : w ≠ 1 := by intro h; rw [h, Complex.one_re] at hw; linarith
    rw [hEq_gt1 w hw, hRHS_eq w hw1]
  have hEqU := hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an
    hU_conv.isPreconnected (show (2 : ℂ) ∈ U by simp [U]) hEv
  rw [hEqU hz, hRHS_eq z hz1]

private lemma norm_mellin_le_of_const_bound {E : ℝ → ℂ} (hE : Measurable E) {C : ℝ}
    (hbd : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C) {s : ℂ} (hs : 0 < s.re) :
    ‖∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-s - 1)‖ ≤ C / s.re := by
  have hbd' : ∀ t : ℝ, 1 ≤ t → ‖E t‖ ≤ C * t ^ (0 : ℝ) := by
    intro t ht; simpa using hbd t ht
  have hint := integrableOn_mellin_of_rpow_bound hE hbd' hs
  have hint_dom : IntegrableOn (fun t : ℝ => C * t ^ (-s.re - 1)) (Ioi (1 : ℝ)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one).const_mul C
  have hint_val : ∫ t in Ioi (1 : ℝ), C * t ^ (-s.re - 1) = C / s.re := by
    rw [integral_const_mul, integral_Ioi_rpow_of_lt (by linarith : -s.re - 1 < -1) zero_lt_one]
    have h1 : -s.re - 1 + 1 = -s.re := by ring
    rw [h1, Real.one_rpow]
    field_simp [hs.ne']
  calc ‖∫ t in Ioi (1 : ℝ), E t * (t : ℂ) ^ (-s - 1)‖
      ≤ ∫ t in Ioi (1 : ℝ), ‖E t * (t : ℂ) ^ (-s - 1)‖ := norm_integral_le_integral_norm _
    _ ≤ ∫ t in Ioi (1 : ℝ), C * t ^ (-s.re - 1) := by
        refine setIntegral_mono_on hint.norm hint_dom measurableSet_Ioi fun t ht => ?_
        have ht0 : 0 < t := zero_lt_one.trans ht
        rw [norm_mul, Complex.norm_cpow_eq_rpow_re_of_pos ht0]
        have hre' : (-s - 1).re = -s.re - 1 := by simp
        rw [hre']
        exact mul_le_mul_of_nonneg_right (hbd t ht.le) (Real.rpow_nonneg ht0.le _)
    _ = C / s.re := hint_val

private lemma norm_zetaReg_le {z : ℂ} (hlo : (1 : ℝ) / 2 ≤ z.re) :
    ‖zetaReg z‖ ≤ 1 + ‖z - 1‖ * (1 + 2 * ‖z‖) := by
  have hz0 : 0 < z.re := by linarith
  have htail : ‖∫ t in Ioi (1 : ℝ), ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ ≤ 1 / z.re :=
    norm_mellin_le_of_const_bound (Complex.measurable_ofReal.comp measurable_fractNat)
      (fun t ht => norm_fractNat_le_one (zero_le_one.trans ht)) hz0
  have hinv : 1 / z.re ≤ 2 := by
    rw [div_le_iff₀ hz0]; linarith
  unfold zetaReg
  calc ‖1 + (z - 1) * (1 - z * ∫ t in Ioi (1 : ℝ),
          ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))‖
      ≤ ‖(1 : ℂ)‖ + ‖(z - 1) * (1 - z * ∫ t in Ioi (1 : ℝ),
          ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1))‖ := norm_add_le _ _
    _ = 1 + ‖z - 1‖ * ‖1 - z * ∫ t in Ioi (1 : ℝ),
          ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by rw [norm_one, norm_mul]
    _ ≤ 1 + ‖z - 1‖ * (1 + 2 * ‖z‖) := by
        gcongr
        calc ‖1 - z * ∫ t in Ioi (1 : ℝ),
                ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖
            ≤ ‖(1 : ℂ)‖ + ‖z * ∫ t in Ioi (1 : ℝ),
                ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := norm_sub_le _ _
          _ = 1 + ‖z‖ * ‖∫ t in Ioi (1 : ℝ),
                ((fractNat t : ℝ) : ℂ) * (t : ℂ) ^ (-z - 1)‖ := by rw [norm_one, norm_mul]
          _ ≤ 1 + ‖z‖ * 2 := by
              gcongr; exact htail.trans hinv
          _ = 1 + 2 * ‖z‖ := by ring

private lemma sum_char_block_eq_zero {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ ≠ 1) (k : ℕ) :
    ∑ m ∈ Finset.Icc (k + 1) (k + d), χ (m : ZMod d) = 0 := by
  have hrange : ∑ m ∈ Finset.Icc (k + 1) (k + d), χ (m : ZMod d) =
      ∑ j ∈ Finset.range d, χ (((k + 1 + j : ℕ) : ZMod d)) := by
    refine Finset.sum_bij (fun m _ => m - (k + 1)) ?_ ?_ ?_ ?_
    · intro m hm
      rw [Finset.mem_Icc] at hm
      rw [Finset.mem_range]; omega
    · intro m₁ hm₁ m₂ hm₂ h
      rw [Finset.mem_Icc] at hm₁ hm₂; omega
    · intro j hj
      rw [Finset.mem_range] at hj
      refine ⟨k + 1 + j, ?_, by omega⟩
      rw [Finset.mem_Icc]; omega
    · intro m hm
      rw [Finset.mem_Icc] at hm
      congr 2; omega
  rw [hrange]
  have hfin : ∑ j ∈ Finset.range d, χ (((k + 1 + j : ℕ) : ZMod d)) =
      ∑ a : ZMod d, χ ((k + 1 : ZMod d) + a) := by
    refine Finset.sum_bij (fun j _ => (j : ZMod d)) ?_ ?_ ?_ ?_
    · intro _ _; exact Finset.mem_univ _
    · intro j₁ hj₁ j₂ hj₂ heq
      rw [Finset.mem_range] at hj₁ hj₂
      have hv := congrArg ZMod.val heq
      rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hj₁, Nat.mod_eq_of_lt hj₂] at hv
      exact hv
    · intro a _
      exact ⟨a.val, Finset.mem_range.mpr (ZMod.val_lt a), ZMod.natCast_zmod_val a⟩
    · intro j _
      simp [Nat.cast_add]
  rw [hfin]
  have hshift : ∑ a : ZMod d, χ ((k + 1 : ZMod d) + a) = ∑ a : ZMod d, χ a :=
    Equiv.sum_comp (Equiv.addLeft ((k + 1 : ZMod d))) (fun a => χ a)
  rw [hshift]
  exact MulChar.sum_eq_zero_of_ne_one hχ

private lemma norm_stepSum_char_le {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ ≠ 1) (t : ℝ) :
    ‖stepSum (fun n => χ (n : ZMod d)) t‖ ≤ (d : ℝ) := by
  unfold stepSum
  set N := ⌊t⌋₊
  have hd_pos : 0 < d := Nat.pos_of_ne_zero (NeZero.ne d)
  have hred : ∀ q r : ℕ, ∑ m ∈ Finset.Icc 1 (q * d + r), χ (m : ZMod d) =
      ∑ m ∈ Finset.Icc 1 r, χ (m : ZMod d) := by
    intro q r
    induction q with
    | zero => simp
    | succ q ih =>
      have hsplit : Finset.Icc 1 ((q + 1) * d + r) =
          Finset.Icc 1 (q * d + r) ∪ Finset.Icc (q * d + r + 1) (q * d + r + d) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]
        have : (q + 1) * d + r = q * d + r + d := by ring
        omega
      have hdisj : Disjoint (Finset.Icc 1 (q * d + r))
          (Finset.Icc (q * d + r + 1) (q * d + r + d)) := by
        rw [Finset.disjoint_left]
        intro m hm1 hm2
        rw [Finset.mem_Icc] at hm1 hm2; omega
      rw [hsplit, Finset.sum_union hdisj, sum_char_block_eq_zero χ hχ (q * d + r), add_zero, ih]
  have hdiv : N / d * d + N % d = N := by
    have := Nat.div_add_mod N d
    linarith
  rw [← hdiv, hred]
  have hrem_lt : N % d < d := Nat.mod_lt N hd_pos
  calc ‖∑ m ∈ Finset.Icc 1 (N % d), χ (m : ZMod d)‖
      ≤ ∑ m ∈ Finset.Icc 1 (N % d), ‖χ (m : ZMod d)‖ := norm_sum_le _ _
    _ ≤ ∑ _m ∈ Finset.Icc 1 (N % d), (1 : ℝ) :=
        Finset.sum_le_sum fun m _ => DirichletCharacter.norm_le_one χ _
    _ = ((N % d : ℕ) : ℝ) := by rw [Finset.sum_const, Nat.card_Icc]; simp
    _ ≤ (d : ℝ) := by exact_mod_cast hrem_lt.le

private lemma LFunction_eq_mellin_of_ne_one {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    DirichletCharacter.LFunction χ s =
      s * ∫ t in Ioi (1 : ℝ), stepSum (fun n => χ (n : ZMod d)) t * (t : ℂ) ^ (-s - 1) := by
  set U : Set ℂ := {w : ℂ | 0 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hU_conv : Convex ℝ U := by
    intro x hx y hy a b ha hb hab
    show 0 < (a • x + b • y).re
    simp only [Complex.add_re, Complex.real_smul, Complex.mul_re, Complex.ofReal_re,
      Complex.ofReal_im, zero_mul, sub_zero]
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp; exact hy
    · nlinarith [show (0 : ℝ) < x.re from hx, show (0 : ℝ) < y.re from hy]
  have hLHS_an : AnalyticOnNhd ℂ (DirichletCharacter.LFunction χ) U :=
    (DirichletCharacter.differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU_open
  have hbd : ∀ t : ℝ, 1 ≤ t → ‖stepSum (fun n => χ (n : ZMod d)) t‖ ≤ (d : ℝ) * t ^ (0 : ℝ) := by
    intro t _; simpa using norm_stepSum_char_le χ hχ t
  have hRHS_an : AnalyticOnNhd ℂ
      (fun w : ℂ => w * ∫ t in Ioi (1 : ℝ),
        stepSum (fun n => χ (n : ZMod d)) t * (t : ℂ) ^ (-w - 1)) U :=
    analyticOnNhd_mul_mellin_of_rpow_bound (measurable_stepSum _) (Nat.cast_nonneg d) hbd
  have hEv : DirichletCharacter.LFunction χ =ᶠ[𝓝 (2 : ℂ)]
      (fun w : ℂ => w * ∫ t in Ioi (1 : ℝ),
        stepSum (fun n => χ (n : ZMod d)) t * (t : ℂ) ^ (-w - 1)) := by
    have hopen1 : IsOpen {w : ℂ | 1 < w.re} := isOpen_lt continuous_const Complex.continuous_re
    filter_upwards [hopen1.mem_nhds (by norm_num : (1 : ℝ) < (2 : ℂ).re)] with w hw
    rw [DirichletCharacter.LFunction_eq_LSeries χ hw]
    exact LSeries_eq_mul_mellin_stepSum hbd (by linarith)
      (DirichletCharacter.LSeriesSummable_of_one_lt_re χ hw)
  exact hLHS_an.eqOn_of_preconnected_of_eventuallyEq hRHS_an
    hU_conv.isPreconnected (show (2 : ℂ) ∈ U by simp [U]) hEv hs

private lemma norm_LFunction_le_of_ne_one {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    (hχ : χ ≠ 1) {s : ℂ} (hlo : (1 : ℝ) / 2 ≤ s.re) :
    ‖DirichletCharacter.LFunction χ s‖ ≤ 2 * (d : ℝ) * ‖s‖ := by
  have hs0 : 0 < s.re := by linarith
  rw [LFunction_eq_mellin_of_ne_one χ hχ hs0, norm_mul]
  have htail := norm_mellin_le_of_const_bound (measurable_stepSum _)
    (fun t _ => norm_stepSum_char_le χ hχ t) hs0
  have hdiv : (d : ℝ) / s.re ≤ 2 * (d : ℝ) := by
    rw [div_le_iff₀ hs0]; nlinarith [Nat.cast_nonneg (α := ℝ) d]
  calc ‖s‖ * ‖∫ t in Ioi (1 : ℝ), stepSum (fun n => χ (n : ZMod d)) t * (t : ℂ) ^ (-s - 1)‖
      ≤ ‖s‖ * (2 * (d : ℝ)) := mul_le_mul_of_nonneg_left (htail.trans hdiv) (norm_nonneg s)
    _ = 2 * (d : ℝ) * ‖s‖ := by ring

end UpperBounds

section LowerBoundReTwo

private lemma tsum_inv_sq_shift_two_le :
    (∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) ≤ 3 / 4 := by
  have hsum0 : Summable (fun n : ℕ => (1 : ℝ) / ((n : ℝ) ^ 2)) :=
    Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2)
  have hsum2 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr hsum0
  have hsum3 : Summable (fun n : ℕ => (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 3).mpr hsum0
  have htele : HasSum (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) - (1 : ℝ) / ((n + 3 : ℕ) : ℝ))
      (1 / 2) := by
    rw [hasSum_iff_tendsto_nat_of_nonneg]
    · have hpart : ∀ N : ℕ,
          ∑ n ∈ Finset.range N, ((1 : ℝ) / ((n + 2 : ℕ) : ℝ) - (1 : ℝ) / ((n + 3 : ℕ) : ℝ)) =
            1 / 2 - 1 / ((N + 2 : ℕ) : ℝ) := by
        intro N
        induction N with
        | zero => norm_num
        | succ N ih =>
          rw [Finset.sum_range_succ, ih]
          push_cast; ring
      simp_rw [hpart]
      have h0 : Tendsto (fun N : ℕ => (1 : ℝ) / ((N + 2 : ℕ) : ℝ)) atTop (𝓝 0) := by
        refine tendsto_const_nhds.div_atTop ?_
        exact tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 2)
      simpa using tendsto_const_nhds.sub h0
    · intro n
      have h1 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
      have h2 : ((n + 2 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ n + 3)
      exact sub_nonneg.mpr (one_div_le_one_div_of_le h1 h2)
  have hsplit := hsum2.tsum_eq_zero_add
  have hle3 : (∑' n : ℕ, (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ^ 2) ≤ 1 / 2 := by
    rw [← htele.tsum_eq]
    refine hsum3.tsum_le_tsum (fun n => ?_) htele.summable
    have h2 : (0 : ℝ) < ((n + 2 : ℕ) : ℝ) := by positivity
    have h3 : (0 : ℝ) < ((n + 3 : ℕ) : ℝ) := by positivity
    have hdiff : (1 : ℝ) / ((n + 2 : ℕ) : ℝ) - (1 : ℝ) / ((n + 3 : ℕ) : ℝ) =
        1 / (((n + 2 : ℕ) : ℝ) * ((n + 3 : ℕ) : ℝ)) := by
      field_simp [h2.ne', h3.ne']
      push_cast; ring
    rw [hdiff]
    refine one_div_le_one_div_of_le (by positivity) ?_
    have : ((n + 2 : ℕ) : ℝ) ≤ ((n + 3 : ℕ) : ℝ) := by exact_mod_cast (by omega : n + 2 ≤ n + 3)
    nlinarith
  have hfirst : (1 : ℝ) / ((0 + 2 : ℕ) : ℝ) ^ 2 = 1 / 4 := by norm_num
  have hshift : (fun n : ℕ => (1 : ℝ) / ((n + 1 + 2 : ℕ) : ℝ) ^ 2) =
      fun n : ℕ => (1 : ℝ) / ((n + 3 : ℕ) : ℝ) ^ 2 := by
    funext n; congr 2
  rw [hsplit, hfirst, hshift]
  linarith

private lemma norm_LFunction_re_two_ge {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d) (t : ℝ) :
    (1 : ℝ) / 4 ≤ ‖DirichletCharacter.LFunction χ (2 + (t : ℂ) * I)‖ := by
  set s : ℂ := 2 + (t : ℂ) * I
  have hs_re : s.re = 2 := by simp [s]
  have hs1 : 1 < s.re := by linarith
  rw [DirichletCharacter.LFunction_eq_LSeries χ hs1]
  set f : ℕ → ℂ := fun n => LSeries.term (fun k => χ (k : ZMod d)) s n
  have hsum : Summable f := DirichletCharacter.LSeriesSummable_of_one_lt_re χ hs1
  have h0 : f 0 = 0 := LSeries.term_zero _ _
  have h1 : f 1 = 1 := by
    dsimp only [f]
    rw [LSeries.term_of_ne_zero one_ne_zero]
    simp
  have hsum1 : Summable (fun n : ℕ => f (n + 1)) := (summable_nat_add_iff 1).mpr hsum
  have hsum_tail : Summable (fun n : ℕ => f (n + 2)) := (summable_nat_add_iff 2).mpr hsum
  have hsplit : LSeries (fun n => χ (n : ZMod d)) s = 1 + ∑' n : ℕ, f (n + 2) := by
    change ∑' n : ℕ, f n = 1 + ∑' n : ℕ, f (n + 2)
    rw [hsum.tsum_eq_zero_add, h0, zero_add, hsum1.tsum_eq_zero_add, h1]
  have hsum_dom : Summable (fun n : ℕ => (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2) :=
    (summable_nat_add_iff 2).mpr (Real.summable_one_div_nat_pow.mpr (by norm_num : 1 < 2))
  have htail_le : ‖∑' n : ℕ, f (n + 2)‖ ≤ 3 / 4 := by
    calc ‖∑' n : ℕ, f (n + 2)‖
        ≤ ∑' n : ℕ, ‖f (n + 2)‖ := norm_tsum_le_tsum_norm hsum_tail.norm
      _ ≤ ∑' n : ℕ, (1 : ℝ) / ((n + 2 : ℕ) : ℝ) ^ 2 := by
          refine hsum_tail.norm.tsum_le_tsum (fun n => ?_) hsum_dom
          have hn0 : n + 2 ≠ 0 := by omega
          dsimp only [f]
          rw [LSeries.term_of_ne_zero hn0, norm_div,
            Complex.norm_natCast_cpow_of_pos (by omega), hs_re, Real.rpow_two]
          exact div_le_div_of_nonneg_right (DirichletCharacter.norm_le_one χ _) (by positivity)
      _ ≤ 3 / 4 := tsum_inv_sq_shift_two_le
  rw [hsplit]
  have hrev := norm_sub_norm_le (1 : ℂ) (-(∑' n : ℕ, f (n + 2)))
  rw [sub_neg_eq_add, norm_one, norm_neg] at hrev
  linarith

end LowerBoundReTwo

section ComplexAnalysisTools

private lemma borelCaratheodory_sub_center {f : ℂ → ℂ} {z₀ z : ℂ} {M R r : ℝ}
    (hR : 0 < R) (hrR : r < R)
    (hf : DifferentiableOn ℂ f (Metric.ball z₀ R))
    (hre : ∀ w ∈ Metric.ball z₀ R, (f w).re ≤ M)
    (hz : ‖z - z₀‖ ≤ r) :
    ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re) := by
  have hz_ball : z - z₀ ∈ Metric.ball (0 : ℂ) R := by
    rw [Metric.mem_ball, dist_zero_right]
    exact lt_of_le_of_lt hz hrR
  have hz₀_mem : z₀ ∈ Metric.ball z₀ R := Metric.mem_ball_self hR
  set g : ℂ → ℂ := fun w => f (z₀ + w) - f z₀
  have hg_diff : DifferentiableOn ℂ g (Metric.ball (0 : ℂ) R) := by
    refine (hf.comp (differentiableOn_const z₀ |>.fun_add differentiableOn_id) ?_).sub
      (differentiableOn_const (f z₀))
    intro w hw
    simpa [Metric.mem_ball, dist_eq_norm] using hw
  have hg0 : g 0 = 0 := by simp [g]
  have hε : ∀ ε : ℝ, 0 < ε →
      ‖f z - f z₀‖ ≤ (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
    intro ε hε0
    have hM' : 0 < M - (f z₀).re + ε := by linarith [hre z₀ hz₀_mem]
    have hmaps : Set.MapsTo g (Metric.ball (0 : ℂ) R) {w : ℂ | w.re ≤ M - (f z₀).re + ε} := by
      intro w hw
      have hw' : z₀ + w ∈ Metric.ball z₀ R := by
        rw [Metric.mem_ball, dist_zero_right] at hw
        rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left]
        exact hw
      show (f (z₀ + w) - f z₀).re ≤ M - (f z₀).re + ε
      rw [Complex.sub_re]
      linarith [hre (z₀ + w) hw']
    have hbc := Complex.borelCaratheodory_zero hM' hg_diff hmaps hR hz_ball hg0
    have hgz : g (z - z₀) = f z - f z₀ := by simp [g]
    rw [hgz] at hbc
    have hmono : 2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) ≤
        (2 * r / (R - r)) * (M - (f z₀).re + ε) := by
      have hden1 : 0 < R - ‖z - z₀‖ := by linarith
      have hden2 : 0 < R - r := by linarith
      have h1 : ‖z - z₀‖ / (R - ‖z - z₀‖) ≤ r / (R - r) := by
        rw [div_le_div_iff₀ hden1 hden2]
        nlinarith [norm_nonneg (z - z₀)]
      have h2 := mul_le_mul_of_nonneg_left h1 (by linarith : 0 ≤ 2 * (M - (f z₀).re + ε))
      linarith [show 2 * (M - (f z₀).re + ε) * (‖z - z₀‖ / (R - ‖z - z₀‖)) =
          2 * (M - (f z₀).re + ε) * ‖z - z₀‖ / (R - ‖z - z₀‖) by ring,
        show 2 * (M - (f z₀).re + ε) * (r / (R - r)) =
          (2 * r / (R - r)) * (M - (f z₀).re + ε) by ring]
    exact hbc.trans hmono
  by_contra hlt
  push Not at hlt
  set gap : ℝ := ‖f z - f z₀‖ - (2 * r / (R - r)) * (M - (f z₀).re)
  have hgap : 0 < gap := sub_pos.mpr hlt
  have hr_nonneg : 0 ≤ r := le_trans (norm_nonneg (z - z₀)) hz
  have hcoeff_nonneg : 0 ≤ 2 * r / (R - r) := div_nonneg (by linarith) (by linarith)
  set ε : ℝ := gap / (2 * (2 * r / (R - r) + 1))
  have hε0 : 0 < ε := by positivity
  have hbd := hε ε hε0
  have hmul : (2 * r / (R - r)) * ε ≤ gap / 2 := by
    dsimp only [ε]
    have hden : 0 < 2 * (2 * r / (R - r) + 1) := by positivity
    rw [mul_div_assoc', div_le_div_iff₀ hden two_pos]
    nlinarith
  linarith [show (2 * r / (R - r)) * (M - (f z₀).re + ε) =
      (2 * r / (R - r)) * (M - (f z₀).re) + (2 * r / (R - r)) * ε by ring]

private lemma hasDerivAt_radial_primitive_ball {H : ℂ → ℂ} {s₀ z : ℂ} {r : ℝ}
    (hH : DifferentiableOn ℂ H (Metric.ball s₀ r)) (hz : z ∈ Metric.ball s₀ r) :
    HasDerivAt (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))) (H z) z := by
  have hH_an : AnalyticOnNhd ℂ H (Metric.ball s₀ r) := hH.analyticOnNhd Metric.isOpen_ball
  have hH_cont : ContinuousOn H (Metric.ball s₀ r) := hH_an.continuousOn
  have hH'_an : AnalyticOnNhd ℂ (deriv H) (Metric.ball s₀ r) := fun w hw => (hH_an w hw).deriv
  have hH'_cont : ContinuousOn (deriv H) (Metric.ball s₀ r) := hH'_an.continuousOn
  set δ : ℝ := (r - ‖z - s₀‖) / 2 with hδ_def
  have hδ0 : 0 < δ := by
    rw [Metric.mem_ball, dist_eq_norm] at hz
    linarith
  have hmem_ball : ∀ w ∈ Metric.closedBall z δ, ∀ u ∈ Set.Icc (0 : ℝ) 1,
      s₀ + (u : ℂ) * (w - s₀) ∈ Metric.ball s₀ r := by
    intro w hw u hu
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_mul, Complex.norm_real,
      Real.norm_of_nonneg hu.1]
    have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
      have htri := norm_add_le (w - z) (z - s₀)
      rw [sub_add_sub_cancel] at htri
      linarith
    have hlt : ‖z - s₀‖ + δ < r := by
      rw [Metric.mem_ball, dist_eq_norm] at hz; linarith
    calc u * ‖w - s₀‖ ≤ 1 * ‖w - s₀‖ := mul_le_mul_of_nonneg_right hu.2 (norm_nonneg _)
      _ = ‖w - s₀‖ := one_mul _
      _ ≤ ‖z - s₀‖ + δ := hws
      _ < r := hlt
  set Φ : ℂ × ℝ → ℂ := fun p => s₀ + (p.2 : ℂ) * (p.1 - s₀)
  have hΦ_cont : Continuous Φ := by fun_prop
  set K : Set ℂ := Φ '' (Metric.closedBall z δ ×ˢ Set.Icc (0 : ℝ) 1)
  have hK_comp : IsCompact K := ((isCompact_closedBall z δ).prod isCompact_Icc).image hΦ_cont
  have hK_sub : K ⊆ Metric.ball s₀ r := by
    rintro _ ⟨⟨w, u⟩, ⟨hw, hu⟩, rfl⟩
    exact hmem_ball w hw u hu
  obtain ⟨M₁, hM₁⟩ := hK_comp.exists_bound_of_continuousOn (hH_cont.mono hK_sub)
  obtain ⟨M₂, hM₂⟩ := hK_comp.exists_bound_of_continuousOn (hH'_cont.mono hK_sub)
  set B : ℝ := |M₁| + (‖z - s₀‖ + δ) * |M₂|
  have hstep : HasDerivAt
      (fun w : ℂ => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (∫ u in (0 : ℝ)..1,
        (H (s₀ + (u : ℂ) * (z - s₀)) +
          (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))) z := by
    refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun w u => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
      (F' := fun w u => H (s₀ + (u : ℂ) * (w - s₀)) +
        (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀))))
      (bound := fun _ : ℝ => B)
      (Metric.ball_mem_nhds z hδ0) ?_ ?_ ?_ ?_ (intervalIntegrable_const (c := B)) ?_).2
    · filter_upwards [Metric.ball_mem_nhds z hδ0] with w hw
      have hcw : ContinuousOn (fun u : ℝ => (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀)))
          (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball w (Metric.ball_subset_closedBall hw) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hcw.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · have hcz : ContinuousOn (fun u : ℝ => (z - s₀) * H (s₀ + (u : ℂ) * (z - s₀)))
          (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        refine continuousOn_const.mul (hH_cont.comp ?_ fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)
        exact continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact hcz.intervalIntegrable
    · have hcz' : ContinuousOn (fun u : ℝ =>
          H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) (Set.uIcc 0 1) := by
        rw [Set.uIcc_of_le zero_le_one]
        have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
          continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
        exact (hH_cont.comp hcomp fun u hu =>
            hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
          (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
            (hH'_cont.comp hcomp fun u hu =>
              hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
      exact (hcz'.mono Set.uIoc_subset_uIcc).aestronglyMeasurable measurableSet_uIoc
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hw_cb : w ∈ Metric.closedBall z δ := Metric.ball_subset_closedBall hw
      have hKmem : s₀ + (u : ℂ) * (w - s₀) ∈ K := ⟨(w, u), ⟨hw_cb, hu_cc⟩, rfl⟩
      have h1 : ‖H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₁| :=
        (hM₁ _ hKmem).trans (le_abs_self M₁)
      have h2 : ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ |M₂| :=
        (hM₂ _ hKmem).trans (le_abs_self M₂)
      have hws : ‖w - s₀‖ ≤ ‖z - s₀‖ + δ := by
        have htri := norm_add_le (w - z) (z - s₀)
        rw [sub_add_sub_cancel] at htri
        rw [Metric.mem_closedBall, dist_eq_norm] at hw_cb
        linarith
      have huM2 : u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖ ≤ 1 * |M₂| :=
        mul_le_mul hu_cc.2 h2 (norm_nonneg _) zero_le_one
      calc ‖H (s₀ + (u : ℂ) * (w - s₀)) +
              (w - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (w - s₀)))‖
          ≤ ‖H (s₀ + (u : ℂ) * (w - s₀))‖ +
            ‖w - s₀‖ * (u * ‖deriv H (s₀ + (u : ℂ) * (w - s₀))‖) := by
            refine (norm_add_le _ _).trans ?_
            rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_of_nonneg hu_cc.1]
        _ ≤ |M₁| + (‖z - s₀‖ + δ) * (1 * |M₂|) := by
            gcongr
            exact mul_nonneg hu_cc.1 (norm_nonneg _)
        _ = B := by dsimp only [B]; ring
    · refine Eventually.of_forall fun u hu w hw => ?_
      rw [Set.uIoc_of_le zero_le_one] at hu
      have hu_cc : u ∈ Set.Icc (0 : ℝ) 1 := ⟨hu.1.le, hu.2⟩
      have hmem := hmem_ball w (Metric.ball_subset_closedBall hw) u hu_cc
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (w - s₀))) (s₀ + (u : ℂ) * (w - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun x : ℂ => s₀ + (u : ℂ) * (x - s₀)) (u : ℂ) w := by
        simpa using (hasDerivAt_const w s₀).fun_add
          (((hasDerivAt_id w).sub_const s₀).const_mul (u : ℂ))
      have hcomp := hH_at.comp w hlin
      have hmul := ((hasDerivAt_id w).sub_const s₀).fun_mul hcomp
      refine hmul.congr_deriv ?_
      dsimp [Function.comp]
      ring
  have hftc : ∫ u in (0 : ℝ)..1,
      (H (s₀ + (u : ℂ) * (z - s₀)) +
        (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) =
      H z := by
    have hderiv_u : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun t : ℝ => (t : ℂ) * H (s₀ + (t : ℂ) * (z - s₀)))
          (H (s₀ + (u : ℂ) * (z - s₀)) +
            (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀)))) u := by
      intro u hu
      rw [Set.uIcc_of_le zero_le_one] at hu
      have hmem := hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu
      have hH_at : HasDerivAt H (deriv H (s₀ + (u : ℂ) * (z - s₀))) (s₀ + (u : ℂ) * (z - s₀)) :=
        (hH.differentiableAt (Metric.isOpen_ball.mem_nhds hmem)).hasDerivAt
      have hlin : HasDerivAt (fun t : ℝ => s₀ + (t : ℂ) * (z - s₀)) (z - s₀) u := by
        have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
        simpa using (hasDerivAt_const u s₀).fun_add (hof.mul_const (z - s₀))
      have hcomp : HasDerivAt (fun t : ℝ => H (s₀ + (t : ℂ) * (z - s₀)))
          (deriv H (s₀ + (u : ℂ) * (z - s₀)) * (z - s₀)) u :=
        HasDerivAt.comp u hH_at hlin
      have hof : HasDerivAt (fun t : ℝ => (t : ℂ)) 1 u := (hasDerivAt_id u).ofReal_comp
      refine (hof.fun_mul hcomp).congr_deriv ?_
      ring
    have hcont_u : ContinuousOn (fun u : ℝ =>
        H (s₀ + (u : ℂ) * (z - s₀)) +
          (z - s₀) * ((u : ℂ) * deriv H (s₀ + (u : ℂ) * (z - s₀))))
        (Set.uIcc 0 1) := by
      rw [Set.uIcc_of_le zero_le_one]
      have hcomp : ContinuousOn (fun u : ℝ => s₀ + (u : ℂ) * (z - s₀)) (Set.Icc 0 1) :=
        continuousOn_const.add (Complex.continuous_ofReal.continuousOn.mul continuousOn_const)
      exact (hH_cont.comp hcomp fun u hu =>
          hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu).add
        (continuousOn_const.mul (Complex.continuous_ofReal.continuousOn.mul
          (hH'_cont.comp hcomp fun u hu =>
            hmem_ball z (Metric.mem_closedBall_self hδ0.le) u hu)))
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv_u hcont_u.intervalIntegrable
    simpa using h
  rwa [hftc] at hstep

private lemma exists_holomorphic_log_ball {h : ℂ → ℂ} {s₀ : ℂ} {r : ℝ} (hr : 0 < r)
    (hh : DifferentiableOn ℂ h (Metric.ball s₀ r))
    (hnz : ∀ z ∈ Metric.ball s₀ r, h z ≠ 0) :
    ∃ L : ℂ → ℂ, L s₀ = 0 ∧
      (∀ z ∈ Metric.ball s₀ r, HasDerivAt L (deriv h z / h z) z) ∧
      (∀ z ∈ Metric.ball s₀ r, cexp (L z) = h z / h s₀) := by
  set H : ℂ → ℂ := fun z => deriv h z / h z
  have hH_diff : DifferentiableOn ℂ H (Metric.ball s₀ r) :=
    (hh.deriv Metric.isOpen_ball).div hh hnz
  set L : ℂ → ℂ := fun w => ∫ u in (0 : ℝ)..1, (w - s₀) * H (s₀ + (u : ℂ) * (w - s₀))
  have hL0 : L s₀ = 0 := by simp [L]
  have hL_deriv : ∀ z ∈ Metric.ball s₀ r, HasDerivAt L (H z) z :=
    fun z hz => hasDerivAt_radial_primitive_ball hH_diff hz
  refine ⟨L, hL0, hL_deriv, fun z hz => ?_⟩
  set q : ℂ → ℂ := fun w => h w * cexp (-L w)
  have hq_deriv : ∀ w ∈ Metric.ball s₀ r, HasDerivAt q 0 w := by
    intro w hw
    have hh_at : HasDerivAt h (deriv h w) w :=
      (hh.differentiableAt (Metric.isOpen_ball.mem_nhds hw)).hasDerivAt
    have hL_at : HasDerivAt L (deriv h w / h w) w := hL_deriv w hw
    have hexp : HasDerivAt (fun x => cexp (-L x)) (cexp (-L w) * -(deriv h w / h w)) w :=
      hL_at.neg.cexp
    refine (hh_at.mul hexp).congr_deriv ?_
    have hne := hnz w hw
    field_simp [hne]
    ring
  have hq_const : q z = q s₀ := by
    have hconv : Convex ℝ (Metric.ball s₀ r) := convex_ball s₀ r
    refine hconv.is_const_of_fderivWithin_eq_zero
      (fun w hw => ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).differentiableAt.differentiableWithinAt)
      ?_ hz (Metric.mem_ball_self hr)
    intro w hw
    rw [fderivWithin_of_isOpen Metric.isOpen_ball hw,
      ((hq_deriv w hw).hasFDerivAt.restrictScalars ℝ).fderiv]
    simp
  have hqs₀ : q s₀ = h s₀ := by simp [q, hL0]
  have hhz₀ : h s₀ ≠ 0 := hnz s₀ (Metric.mem_ball_self hr)
  rw [hqs₀] at hq_const
  dsimp only [q] at hq_const
  have hmul : h z = h s₀ * cexp (L z) := by
    calc h z = (h z * cexp (-L z)) * cexp (L z) := by
          rw [mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
      _ = h s₀ * cexp (L z) := by rw [hq_const]
  rw [hmul, mul_div_cancel_left₀ _ hhz₀]

private lemma norm_logDeriv_le_of_ball_bounds {F : ℂ → ℂ} {s₀ s : ℂ} {B : ℝ}
    (hB : 1 ≤ B)
    (hF_diff : DifferentiableOn ℂ F (Metric.ball s₀ ((87 : ℝ) / 64)))
    (hF_nz : ∀ w ∈ Metric.ball s₀ ((87 : ℝ) / 64), F w ≠ 0)
    (hF_lo : (1 : ℝ) / 4 ≤ ‖F s₀‖)
    (hF_hi : ∀ w ∈ Metric.ball s₀ ((87 : ℝ) / 64), ‖F w‖ ≤ B)
    (hs : ‖s - s₀‖ ≤ (43 : ℝ) / 32) :
    ‖deriv F s / F s‖ ≤ 44288 * Real.log (4 * B) := by
  have hR : (0 : ℝ) < (87 : ℝ) / 64 := by norm_num
  obtain ⟨L, hL0, hL_deriv, hL_exp⟩ := exists_holomorphic_log_ball hR hF_diff hF_nz
  have hL_diff : DifferentiableOn ℂ L (Metric.ball s₀ ((87 : ℝ) / 64)) :=
    fun w hw => (hL_deriv w hw).differentiableAt.differentiableWithinAt
  have hL_re : ∀ w ∈ Metric.ball s₀ ((87 : ℝ) / 64), (L w).re ≤ Real.log (4 * B) := by
    intro w hw
    have hexp : Real.exp (L w).re = ‖F w‖ / ‖F s₀‖ := by
      rw [← Complex.norm_exp, hL_exp w hw, norm_div]
    have hle : ‖F w‖ / ‖F s₀‖ ≤ 4 * B := by
      have hpos : (0 : ℝ) < ‖F s₀‖ := by linarith
      rw [div_le_iff₀ hpos]
      have h1 := hF_hi w hw
      nlinarith
    have hlog := Real.log_le_log (Real.exp_pos (L w).re) (hexp.symm ▸ hle)
    simpa [Real.log_exp] using hlog
  have hL_norm : ∀ w ∈ Metric.closedBall s₀ ((173 : ℝ) / 128),
      ‖L w‖ ≤ 346 * Real.log (4 * B) := by
    intro w hw
    rw [Metric.mem_closedBall, dist_eq_norm] at hw
    have hbc := borelCaratheodory_sub_center hR (by norm_num : (173 : ℝ) / 128 < 87 / 64)
      hL_diff hL_re hw
    rw [hL0, sub_zero, Complex.zero_re, sub_zero] at hbc
    have hcoeff : 2 * ((173 : ℝ) / 128) / ((87 : ℝ) / 64 - (173 : ℝ) / 128) = 346 := by norm_num
    rwa [hcoeff] at hbc
  have hsub_cb : Metric.closedBall s ((1 : ℝ) / 128) ⊆ Metric.closedBall s₀ ((173 : ℝ) / 128) := by
    intro z hz
    rw [Metric.mem_closedBall, dist_eq_norm] at hz ⊢
    have htri := norm_add_le (z - s) (s - s₀)
    rw [sub_add_sub_cancel] at htri
    linarith
  have hsub_ball : Metric.closedBall s ((1 : ℝ) / 128) ⊆ Metric.ball s₀ ((87 : ℝ) / 64) := by
    intro z hz
    have h1 := hsub_cb hz
    rw [Metric.mem_closedBall, dist_eq_norm] at h1
    rw [Metric.mem_ball, dist_eq_norm]
    linarith
  have hδ : (0 : ℝ) < (1 : ℝ) / 128 := by norm_num
  have hL_dc : DiffContOnCl ℂ L (Metric.ball s ((1 : ℝ) / 128)) := by
    refine ⟨hL_diff.mono (Metric.ball_subset_closedBall.trans hsub_ball), ?_⟩
    rw [closure_ball s hδ.ne']
    exact (hL_diff.mono hsub_ball).continuousOn
  have hcauchy := hL_dc.deriv_eq_smul_circleIntegral hδ
  have h2pi_ne : (2 * (Real.pi : ℂ) * I) ≠ 0 := by
    simp [Real.pi_ne_zero, Complex.I_ne_zero]
  have hderiv_eq : deriv L s =
      (2 * (Real.pi : ℂ) * I)⁻¹ • ∮ z in C(s, (1 : ℝ) / 128), (1 / (z - s) ^ 2) • L z := by
    rw [hcauchy, inv_smul_smul₀ h2pi_ne]
  have hs_ball : s ∈ Metric.ball s₀ ((87 : ℝ) / 64) := by
    rw [Metric.mem_ball, dist_eq_norm]; linarith
  have hL_deriv_s : deriv L s = deriv F s / F s := (hL_deriv s hs_ball).deriv
  rw [← hL_deriv_s, hderiv_eq]
  have hbd_sph : ∀ z ∈ Metric.sphere s ((1 : ℝ) / 128),
      ‖(1 / (z - s) ^ 2) • L z‖ ≤ 128 ^ 2 * (346 * Real.log (4 * B)) := by
    intro z hz
    have hz_cb : z ∈ Metric.closedBall s₀ ((173 : ℝ) / 128) :=
      hsub_cb (Metric.sphere_subset_closedBall hz)
    rw [Metric.mem_sphere, dist_eq_norm] at hz
    rw [smul_eq_mul, norm_mul, norm_div, norm_one, norm_pow, hz]
    have hsq : (1 : ℝ) / ((1 : ℝ) / 128) ^ 2 = 128 ^ 2 := by norm_num
    rw [hsq]
    exact mul_le_mul_of_nonneg_left (hL_norm z hz_cb) (by norm_num)
  have hci := circleIntegral.norm_two_pi_i_inv_smul_integral_le_of_norm_le_const hδ.le hbd_sph
  calc ‖(2 * (Real.pi : ℂ) * I)⁻¹ •
          ∮ z in C(s, (1 : ℝ) / 128), (1 / (z - s) ^ 2) • L z‖
      ≤ ((1 : ℝ) / 128) * (128 ^ 2 * (346 * Real.log (4 * B))) := hci
    _ = 44288 * Real.log (4 * B) := by ring

end ComplexAnalysisTools

section Assembly

private lemma norm_negLogDeriv_re_ge_two {d : ℕ} [NeZero d] (χ : DirichletCharacter ℂ d)
    {s : ℂ} (hs : 2 ≤ s.re) :
    ‖-(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s)‖ ≤
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
  have hs1 : 1 < s.re := by linarith
  have hL_eq : -(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) =
      LSeries (fun n => χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) s := by
    rw [DirichletCharacter.LFunction_eq_LSeries χ hs1,
      DirichletCharacter.deriv_LFunction_eq_deriv_LSeries χ hs1]
    have h := DirichletCharacter.LSeries_twist_vonMangoldt_eq χ hs1
    rw [neg_div] at h
    exact h.symm
  rw [hL_eq]
  have hsum_chi : LSeriesSummable
      (fun n => χ (n : ZMod d) * (ArithmeticFunction.vonMangoldt n : ℂ)) s :=
    DirichletCharacter.LSeriesSummable_twist_vonMangoldt χ hs1
  have hsum_vm : Summable (fun n : ℕ => ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2) := by
    have h2 : LSeriesSummable (fun n => (ArithmeticFunction.vonMangoldt n : ℂ)) (2 : ℂ) :=
      ArithmeticFunction.LSeriesSummable_vonMangoldt (by norm_num)
    refine h2.norm.congr fun n => ?_
    rcases eq_or_ne n 0 with rfl | hn
    · simp [LSeries.term]
    · rw [LSeries.term_of_ne_zero hn, norm_div, Complex.norm_real,
        Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
        Complex.norm_natCast_cpow_of_pos (Nat.pos_of_ne_zero hn)]
      simp
  unfold LSeries
  calc ‖∑' n : ℕ, LSeries.term
          (fun k => χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖
      ≤ ∑' n : ℕ, ‖LSeries.term
          (fun k => χ (k : ZMod d) * (ArithmeticFunction.vonMangoldt k : ℂ)) s n‖ :=
        norm_tsum_le_tsum_norm hsum_chi.norm
    _ ≤ ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2 := by
        refine hsum_chi.norm.tsum_le_tsum (fun n => ?_) hsum_vm
        rcases eq_or_ne n 0 with rfl | hn
        · simp [LSeries.term]
        · have hn_pos : 0 < n := Nat.pos_of_ne_zero hn
          have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn_pos
          rw [LSeries.term_of_ne_zero hn, norm_div, norm_mul, Complex.norm_real,
            Real.norm_of_nonneg ArithmeticFunction.vonMangoldt_nonneg,
            Complex.norm_natCast_cpow_of_pos hn_pos]
          have hpow_ge : (n : ℝ) ^ 2 ≤ (n : ℝ) ^ s.re := by
            rw [← Real.rpow_two]
            exact Real.rpow_le_rpow_of_exponent_le hn1 hs
          have hnum : ‖χ (n : ZMod d)‖ * ArithmeticFunction.vonMangoldt n ≤
              ArithmeticFunction.vonMangoldt n :=
            mul_le_of_le_one_left ArithmeticFunction.vonMangoldt_nonneg
              (DirichletCharacter.norm_le_one χ _)
          exact div_le_div₀ ArithmeticFunction.vonMangoldt_nonneg hnum (by positivity) hpow_ge

private lemma one_le_log_four_le {A : ℝ} (hA : 4 ≤ A) : 1 ≤ Real.log A := by
  have hexp : Real.exp 1 ≤ A := by
    have hlt := Real.exp_one_lt_d9
    linarith
  have := Real.log_le_log (Real.exp_pos 1) hexp
  rwa [Real.log_exp] at this

private lemma deriv_zetaReg_div_eq {z : ℂ} (hz : 0 < z.re) (hz1 : z ≠ 1)
    (hnz : riemannZeta z ≠ 0) :
    deriv zetaReg z / zetaReg z = (z - 1)⁻¹ + deriv riemannZeta z / riemannZeta z := by
  have hopen : IsOpen ({w : ℂ | 0 < w.re} \ {(1 : ℂ)}) :=
    (isOpen_lt continuous_const Complex.continuous_re).sdiff isClosed_singleton
  have hev : zetaReg =ᶠ[𝓝 z] fun w : ℂ => (w - 1) * riemannZeta w := by
    filter_upwards [hopen.mem_nhds ⟨hz, hz1⟩] with w hw
    exact zetaReg_eq_mul_riemannZeta hw.1 hw.2
  have hdz : HasDerivAt (fun w : ℂ => (w - 1) * riemannZeta w)
      (1 * riemannZeta z + (z - 1) * deriv riemannZeta z) z :=
    ((hasDerivAt_id z).sub_const 1).mul (differentiableAt_riemannZeta hz1).hasDerivAt
  have hderiv_eq : deriv zetaReg z = riemannZeta z + (z - 1) * deriv riemannZeta z := by
    rw [hev.deriv_eq, hdz.deriv, one_mul]
  rw [hderiv_eq, zetaReg_eq_mul_riemannZeta hz hz1]
  have hsub_ne : z - 1 ≠ 0 := sub_ne_zero.mpr hz1
  field_simp [hsub_ne, hnz]

end Assembly

end OMA.P_mo_365621_R1_H2_R1_H2_R1_H3_R1_H1

open OMA.P_mo_365621_R1_H2_R1_H2_R1_H3_R1_H1 Complex

theorem OMA.solution : OMA.R_mo_365621_R1_H2_R1_H2_R1_H3_R1.H1 := by
  intro hGRH
  set K₂ : ℝ := ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ 2
  have hK₂_nn : 0 ≤ K₂ :=
    tsum_nonneg fun n => div_nonneg ArithmeticFunction.vonMangoldt_nonneg (sq_nonneg _)
  set C : ℝ := max 265728 (K₂ + 1)
  have hC_pos : 0 < C := lt_of_lt_of_le (by norm_num : (0 : ℝ) < 265728) (le_max_left _ _)
  refine ⟨C, hC_pos, ?_⟩
  intro d hd χ hprim s hs_re hs1
  have hd1 : (1 : ℝ) ≤ (d : ℝ) := by
    exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne d)
  set A : ℝ := (d : ℝ) * (|s.im| + 2) + 2
  have hA4 : 4 ≤ A := by
    dsimp only [A]
    nlinarith [abs_nonneg s.im]
  have hlogA1 : 1 ≤ Real.log A := one_le_log_four_le hA4
  by_cases hre2 : 2 ≤ s.re
  · have h1 := norm_negLogDeriv_re_ge_two χ hre2
    have h2 : ‖if d = 1 then (s - 1)⁻¹ else 0‖ ≤ 1 := by
      split_ifs
      · rw [norm_inv]
        have hge : 1 ≤ ‖s - 1‖ := by
          have := Complex.re_le_norm (s - 1)
          simp only [Complex.sub_re, Complex.one_re] at this
          linarith
        exact inv_le_one_of_one_le₀ hge
      · simp
    have htri := norm_sub_le
      (-(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s))
      (if d = 1 then (s - 1)⁻¹ else 0)
    have hle_K : K₂ + 1 ≤ C := le_max_right _ _
    calc ‖-(deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s) -
            (if d = 1 then (s - 1)⁻¹ else 0)‖
        ≤ K₂ + 1 := by linarith
      _ ≤ C := hle_K
      _ ≤ C * Real.log A := le_mul_of_one_le_right hC_pos.le hlogA1
  · push Not at hre2
    set s₀ : ℂ := 2 + (s.im : ℂ) * I
    have hs_dist : ‖s - s₀‖ ≤ (43 : ℝ) / 32 := by
      have hsub : s - s₀ = ((s.re - 2 : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [s₀]
      rw [hsub, Complex.norm_real, Real.norm_eq_abs, abs_of_nonpos (by linarith)]
      linarith
    have hball_bounds : ∀ w ∈ Metric.ball s₀ ((87 : ℝ) / 64),
        (5 : ℝ) / 8 < w.re ∧ (1 : ℝ) / 2 ≤ w.re ∧ ‖w‖ ≤ 3 * A ∧ ‖w - 1‖ ≤ 3 * A := by
      intro w hw
      rw [Metric.mem_ball, dist_eq_norm] at hw
      have hre_diff : |w.re - 2| ≤ 87 / 64 := by
        have := (Complex.abs_re_le_norm (w - s₀)).trans hw.le
        simpa [s₀] using this
      have him_diff : |w.im - s.im| ≤ 87 / 64 := by
        have := (Complex.abs_im_le_norm (w - s₀)).trans hw.le
        simpa [s₀] using this
      have hw_re_lo : (41 : ℝ) / 64 ≤ w.re := by linarith [(abs_le.mp hre_diff).1]
      have hw_re_hi : w.re ≤ 4 := by linarith [(abs_le.mp hre_diff).2]
      have hw_im : |w.im| ≤ |s.im| + 2 := by
        have h1 := (abs_le.mp him_diff).1
        have h2 := (abs_le.mp him_diff).2
        rw [abs_le]
        constructor <;> linarith [neg_abs_le s.im, le_abs_self s.im]
      have hsim_le : |s.im| + 2 ≤ A := by
        dsimp only [A]; nlinarith [abs_nonneg s.im]
      have hw_norm : ‖w‖ ≤ 3 * A := by
        have h1 := Complex.norm_le_abs_re_add_abs_im w
        rw [abs_of_pos (by linarith : 0 < w.re)] at h1
        linarith
      have hw1_norm : ‖w - 1‖ ≤ 3 * A := by
        have h1 := Complex.norm_le_abs_re_add_abs_im (w - 1)
        simp only [Complex.sub_re, Complex.one_re, Complex.sub_im, Complex.one_im, sub_zero] at h1
        have habs : |w.re - 1| ≤ 3 := by rw [abs_le]; constructor <;> linarith
        linarith
      exact ⟨by linarith, by linarith, hw_norm, hw1_norm⟩
    set B : ℝ := 25 * A ^ 2
    have hB1 : 1 ≤ B := by dsimp only [B]; nlinarith
    have hlog4B : Real.log (4 * B) ≤ 6 * Real.log A := by
      have hpow : 4 * B ≤ A ^ 6 := by
        dsimp only [B]
        have hA2 : 16 ≤ A ^ 2 := by nlinarith
        have hA4_pow : 100 ≤ A ^ 4 := by
          rw [show A ^ 4 = (A ^ 2) ^ 2 by ring]
          nlinarith
        rw [show A ^ 6 = A ^ 4 * A ^ 2 by ring]
        nlinarith [sq_nonneg A]
      have hle := Real.log_le_log (by positivity : 0 < 4 * B) hpow
      rwa [Real.log_pow] at hle
    have hC_ge : 265728 ≤ C := le_max_left _ _
    by_cases hd_eq1 : d = 1
    · subst hd_eq1
      rw [if_pos rfl]
      have hL_eq_zeta : DirichletCharacter.LFunction χ = riemannZeta :=
        DirichletCharacter.LFunction_modOne_eq
      rw [hL_eq_zeta]
      have hF_diff : DifferentiableOn ℂ zetaReg (Metric.ball s₀ ((87 : ℝ) / 64)) :=
        differentiableOn_zetaReg.mono fun w hw => show 0 < w.re by linarith [(hball_bounds w hw).1]
      have hF_nz : ∀ w ∈ Metric.ball s₀ ((87 : ℝ) / 64), zetaReg w ≠ 0 := by
        intro w hw
        by_cases hw1 : w = 1
        · subst hw1; rw [zetaReg_one]; exact one_ne_zero
        · rw [zetaReg_eq_mul_riemannZeta (by linarith [(hball_bounds w hw).1]) hw1]
          have hz_ne : riemannZeta w ≠ 0 := by
            rw [← hL_eq_zeta]
            exact hGRH 1 χ hprim w (hball_bounds w hw).1 hw1
          exact mul_ne_zero (sub_ne_zero.mpr hw1) hz_ne
      have hF_lo : (1 : ℝ) / 4 ≤ ‖zetaReg s₀‖ := by
        have hs0_ne1 : s₀ ≠ 1 := by
          intro h; have := congrArg Complex.re h; simp [s₀] at this
        rw [zetaReg_eq_mul_riemannZeta (by simp [s₀]) hs0_ne1, norm_mul]
        have hsub1 : (1 : ℝ) ≤ ‖s₀ - 1‖ := by
          have := Complex.re_le_norm (s₀ - 1)
          simp [s₀] at this; linarith
        have hzeta_lo : (1 : ℝ) / 4 ≤ ‖riemannZeta s₀‖ := by
          rw [← hL_eq_zeta]; exact norm_LFunction_re_two_ge χ s.im
        calc (1 : ℝ) / 4 = 1 * (1 / 4) := by ring
          _ ≤ ‖s₀ - 1‖ * ‖riemannZeta s₀‖ :=
            mul_le_mul hsub1 hzeta_lo (by norm_num) (norm_nonneg _)
      have hF_hi : ∀ w ∈ Metric.ball s₀ ((87 : ℝ) / 64), ‖zetaReg w‖ ≤ B := by
        intro w hw
        obtain ⟨_, hlo, hwn, hw1n⟩ := hball_bounds w hw
        have h1 := norm_zetaReg_le hlo
        dsimp only [B]
        nlinarith [norm_nonneg w, norm_nonneg (w - 1)]
      have hbound := norm_logDeriv_le_of_ball_bounds hB1 hF_diff hF_nz hF_lo hF_hi hs_dist
      have hs_zeta_ne : riemannZeta s ≠ 0 := by
        rw [← hL_eq_zeta]
        exact hGRH 1 χ hprim s (by linarith) hs1
      have hrew : -(deriv riemannZeta s / riemannZeta s) - (s - 1)⁻¹ =
          -(deriv zetaReg s / zetaReg s) := by
        rw [deriv_zetaReg_div_eq (by linarith) hs1 hs_zeta_ne]
        ring
      rw [hrew, norm_neg]
      have hlogA_nn : 0 ≤ Real.log A := by linarith
      calc ‖deriv zetaReg s / zetaReg s‖
          ≤ 44288 * Real.log (4 * B) := hbound
        _ ≤ 44288 * (6 * Real.log A) := by nlinarith
        _ = 265728 * Real.log A := by ring
        _ ≤ C * Real.log A := mul_le_mul_of_nonneg_right hC_ge hlogA_nn
    · rw [if_neg hd_eq1, sub_zero, norm_neg]
      have hχ_ne1 : χ ≠ 1 := by
        intro h1
        have hcond : χ.conductor = 1 := h1 ▸ DirichletCharacter.conductor_one
        have hprim_eq : χ.conductor = d := hprim
        exact hd_eq1 (hprim_eq.symm.trans hcond)
      have hF_diff : DifferentiableOn ℂ (DirichletCharacter.LFunction χ)
          (Metric.ball s₀ ((87 : ℝ) / 64)) :=
        (DirichletCharacter.differentiable_LFunction hχ_ne1).differentiableOn
      have hF_nz : ∀ w ∈ Metric.ball s₀ ((87 : ℝ) / 64),
          DirichletCharacter.LFunction χ w ≠ 0 := by
        intro w hw
        by_cases hw1 : w = 1
        · subst hw1; exact DirichletCharacter.LFunction_apply_one_ne_zero hχ_ne1
        · exact hGRH d χ hprim w (hball_bounds w hw).1 hw1
      have hF_lo : (1 : ℝ) / 4 ≤ ‖DirichletCharacter.LFunction χ s₀‖ :=
        norm_LFunction_re_two_ge χ s.im
      have hF_hi : ∀ w ∈ Metric.ball s₀ ((87 : ℝ) / 64),
          ‖DirichletCharacter.LFunction χ w‖ ≤ B := by
        intro w hw
        obtain ⟨_, hlo, hwn, _⟩ := hball_bounds w hw
        have h1 := norm_LFunction_le_of_ne_one χ hχ_ne1 hlo
        have hd_le_A : (d : ℝ) ≤ A := by
          dsimp only [A]; nlinarith [abs_nonneg s.im]
        dsimp only [B]
        nlinarith [norm_nonneg w]
      have hbound := norm_logDeriv_le_of_ball_bounds hB1 hF_diff hF_nz hF_lo hF_hi hs_dist
      have hlogA_nn : 0 ≤ Real.log A := by linarith
      calc ‖deriv (DirichletCharacter.LFunction χ) s / DirichletCharacter.LFunction χ s‖
          ≤ 44288 * Real.log (4 * B) := hbound
        _ ≤ 44288 * (6 * Real.log A) := by nlinarith
        _ = 265728 * Real.log A := by ring
        _ ≤ C * Real.log A := mul_le_mul_of_nonneg_right hC_ge hlogA_nn
