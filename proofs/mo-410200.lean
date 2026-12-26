import OMAStatements.S_mo_410200
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ParametricIntervalIntegral
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Geometry.Manifold.Algebra.SmoothFunctions
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
import Mathlib.Topology.Instances.AddCircle.Defs

open Bundle
open scoped Manifold ContDiff Bundle Real

namespace MO410200Disproof
/-! ### Part 1: Smooth area-preserving mushroom metric on `ℝ²` -/

private noncomputable abbrev smoothStep (x : ℝ) : ℝ :=
  Real.smoothTransition x

private lemma contDiff_smoothStep : ContDiff ℝ ∞ smoothStep :=
  Real.smoothTransition.contDiff

private lemma smoothStep_of_nonpos {x : ℝ} (hx : x ≤ 0) : smoothStep x = 0 :=
  Real.smoothTransition.zero_of_nonpos hx

private lemma smoothStep_of_one_le {x : ℝ} (hx : 1 ≤ x) : smoothStep x = 1 :=
  Real.smoothTransition.one_of_one_le hx

private lemma smoothStep_nonneg (x : ℝ) : 0 ≤ smoothStep x :=
  Real.smoothTransition.nonneg x

private lemma smoothStep_le_one (x : ℝ) : smoothStep x ≤ 1 :=
  Real.smoothTransition.le_one x

private noncomputable def r0 : ℝ := 1 / 1000
private noncomputable def rw : ℝ := 2 / 1000
private noncomputable def bulbA : ℝ := 200

private noncomputable def beta1 (u : ℝ) : ℝ :=
  smoothStep ((rw ^ 2 - u) / (rw ^ 2 - r0 ^ 2))

private noncomputable def beta2 (u : ℝ) : ℝ :=
  smoothStep ((u - 1 / 16) / (9 / 64 - 1 / 16)) *
    smoothStep ((9 / 16 - u) / (9 / 16 - 25 / 64))

private lemma contDiff_beta1 : ContDiff ℝ ∞ beta1 :=
  contDiff_smoothStep.comp ((contDiff_const.sub contDiff_id).div_const _)

private lemma contDiff_beta2 : ContDiff ℝ ∞ beta2 :=
  (contDiff_smoothStep.comp ((contDiff_id.sub contDiff_const).div_const _)).mul
    (contDiff_smoothStep.comp ((contDiff_const.sub contDiff_id).div_const _))

private lemma beta1_bounds (u : ℝ) : 0 ≤ beta1 u ∧ beta1 u ≤ 1 :=
  ⟨smoothStep_nonneg _, smoothStep_le_one _⟩

private lemma beta1_eq_one {u : ℝ} (hu : u ≤ r0 ^ 2) : beta1 u = 1 := by
  refine smoothStep_of_one_le ?_
  unfold r0 rw at *
  norm_num at *
  linarith

private lemma beta1_eq_zero {u : ℝ} (hu : rw ^ 2 ≤ u) : beta1 u = 0 := by
  refine smoothStep_of_nonpos ?_
  unfold r0 rw at *
  norm_num at *
  linarith

private lemma beta2_bounds (u : ℝ) : 0 ≤ beta2 u ∧ beta2 u ≤ 1 := by
  refine ⟨mul_nonneg (smoothStep_nonneg _) (smoothStep_nonneg _), ?_⟩
  exact mul_le_one₀ (smoothStep_le_one _) (smoothStep_nonneg _) (smoothStep_le_one _)

private lemma beta2_eq_zero_left {u : ℝ} (hu : u ≤ 1 / 16) : beta2 u = 0 := by
  unfold beta2
  rw [smoothStep_of_nonpos (by norm_num; linarith), zero_mul]

private lemma beta2_eq_zero_right {u : ℝ} (hu : 9 / 16 ≤ u) : beta2 u = 0 := by
  unfold beta2
  have h0 : smoothStep ((9 / 16 - u) / (9 / 16 - 25 / 64)) = 0 :=
    smoothStep_of_nonpos (by norm_num; linarith)
  rw [h0, mul_zero]

private lemma beta2_eq_one {u : ℝ} (h1 : 9 / 64 ≤ u) (h2 : u ≤ 25 / 64) : beta2 u = 1 := by
  unfold beta2
  rw [smoothStep_of_one_le (by norm_num; linarith), smoothStep_of_one_le (by norm_num; linarith), one_mul]

private noncomputable def int1 : ℝ :=
  (bulbA ^ 2 - 1) * ∫ u in (0 : ℝ)..(9 / 16), beta1 u

private noncomputable def int2 : ℝ :=
  ∫ u in (0 : ℝ)..(9 / 16), beta2 u

private noncomputable def cBal : ℝ := int1 / int2

private lemma int1_bounds : 0 ≤ int1 ∧ int1 ≤ 4 / 25 := by
  have hcont : Continuous beta1 := contDiff_beta1.continuous
  have hnonneg : 0 ≤ ∫ u in (0 : ℝ)..(9 / 16), beta1 u :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => (beta1_bounds u).1)
  have hsplit : (∫ u in (0 : ℝ)..(9 / 16), beta1 u) =
      (∫ u in (0 : ℝ)..rw ^ 2, beta1 u) + ∫ u in rw ^ 2..(9 / 16), beta1 u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have htail : (∫ u in rw ^ 2..(9 / 16), beta1 u) = 0 := by
    have hle : rw ^ 2 ≤ 9 / 16 := by unfold rw; norm_num
    calc (∫ u in rw ^ 2..(9 / 16), beta1 u)
        = ∫ u in rw ^ 2..(9 / 16), (0 : ℝ) := by
          refine intervalIntegral.integral_congr (fun u hu => ?_)
          rw [Set.uIcc_of_le hle] at hu
          exact beta1_eq_zero hu.1
      _ = 0 := by simp
  have hhead : (∫ u in (0 : ℝ)..rw ^ 2, beta1 u) ≤ rw ^ 2 := by
    have hle : (0 : ℝ) ≤ rw ^ 2 := by unfold rw; norm_num
    calc (∫ u in (0 : ℝ)..rw ^ 2, beta1 u)
        ≤ ∫ _ in (0 : ℝ)..rw ^ 2, (1 : ℝ) :=
          intervalIntegral.integral_mono_on hle (hcont.intervalIntegrable _ _)
            intervalIntegrable_const (fun u _ => (beta1_bounds u).2)
      _ = rw ^ 2 := by simp
  refine ⟨mul_nonneg (by unfold bulbA; norm_num) hnonneg, ?_⟩
  unfold int1 bulbA rw at *
  nlinarith

private lemma int2_lower : 1 / 4 ≤ int2 := by
  have hcont : Continuous beta2 := contDiff_beta2.continuous
  have h1 : (∫ u in (0 : ℝ)..(9 / 16), beta2 u) =
      (∫ u in (0 : ℝ)..(9 / 64), beta2 u) + ∫ u in (9 / 64 : ℝ)..(9 / 16), beta2 u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have h2 : (∫ u in (9 / 64 : ℝ)..(9 / 16), beta2 u) =
      (∫ u in (9 / 64 : ℝ)..(25 / 64), beta2 u) + ∫ u in (25 / 64 : ℝ)..(9 / 16), beta2 u :=
    (intervalIntegral.integral_add_adjacent_intervals
      (hcont.intervalIntegrable _ _) (hcont.intervalIntegrable _ _)).symm
  have ha : 0 ≤ ∫ u in (0 : ℝ)..(9 / 64), beta2 u :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => (beta2_bounds u).1)
  have hc : 0 ≤ ∫ u in (25 / 64 : ℝ)..(9 / 16), beta2 u :=
    intervalIntegral.integral_nonneg (by norm_num) (fun u _ => (beta2_bounds u).1)
  have hb : (∫ u in (9 / 64 : ℝ)..(25 / 64), beta2 u) = 1 / 4 := by
    calc (∫ u in (9 / 64 : ℝ)..(25 / 64), beta2 u)
        = ∫ _ in (9 / 64 : ℝ)..(25 / 64), (1 : ℝ) := by
          refine intervalIntegral.integral_congr (fun u hu => ?_)
          rw [Set.uIcc_of_le (by norm_num)] at hu
          exact beta2_eq_one hu.1 hu.2
      _ = 1 / 4 := by norm_num
  unfold int2
  linarith

private lemma cBal_bounds : 0 ≤ cBal ∧ cBal ≤ 16 / 25 := by
  have hi1 := int1_bounds
  have hi2 := int2_lower
  have hi2_pos : 0 < int2 := by linarith
  refine ⟨div_nonneg hi1.1 (le_of_lt hi2_pos), ?_⟩
  rw [show cBal = int1 / int2 from rfl, div_le_iff₀ hi2_pos]
  nlinarith

private noncomputable def confF (u : ℝ) : ℝ :=
  1 + (bulbA ^ 2 - 1) * beta1 u - cBal * beta2 u

private lemma contDiff_confF : ContDiff ℝ ∞ confF :=
  (contDiff_const.add (contDiff_const.mul contDiff_beta1)).sub
    (contDiff_const.mul contDiff_beta2)

private lemma confF_lower (u : ℝ) : 9 / 25 ≤ confF u := by
  have hb1 := (beta1_bounds u).1
  have hb2 := beta2_bounds u
  have hc := cBal_bounds
  have hA : (0 : ℝ) ≤ bulbA ^ 2 - 1 := by unfold bulbA; norm_num
  unfold confF
  nlinarith

private lemma confF_upper (u : ℝ) : confF u ≤ bulbA ^ 2 := by
  have hb1 := (beta1_bounds u).2
  have hb2 := (beta2_bounds u).1
  have hc := cBal_bounds.1
  have hA : (0 : ℝ) ≤ bulbA ^ 2 - 1 := by unfold bulbA; norm_num
  unfold confF
  nlinarith

private lemma confF_bulb {u : ℝ} (hu : u ≤ r0 ^ 2) : confF u = bulbA ^ 2 := by
  have h2 : u ≤ 1 / 16 := le_trans hu (by unfold r0; norm_num)
  unfold confF
  rw [beta1_eq_one hu, beta2_eq_zero_left h2]
  ring

private lemma confF_waist : confF (rw ^ 2) = 1 := by
  unfold confF
  rw [beta1_eq_zero le_rfl, beta2_eq_zero_left (by unfold rw; norm_num)]
  ring

private lemma confF_outer {u : ℝ} (hu : 9 / 16 ≤ u) : confF u = 1 := by
  have h1 : rw ^ 2 ≤ u := le_trans (by unfold rw; norm_num) hu
  unfold confF
  rw [beta1_eq_zero h1, beta2_eq_zero_right hu]
  ring

private lemma integral_confF_bal : (∫ u in (0 : ℝ)..(9 / 16), confF u) = 9 / 16 := by
  have h1 : IntervalIntegrable (fun u => (bulbA ^ 2 - 1) * beta1 u) MeasureTheory.volume 0 (9 / 16) :=
    (contDiff_beta1.continuous.const_mul _).intervalIntegrable _ _
  have h2 : IntervalIntegrable (fun u => cBal * beta2 u) MeasureTheory.volume 0 (9 / 16) :=
    (contDiff_beta2.continuous.const_mul _).intervalIntegrable _ _
  have heq : (∫ u in (0 : ℝ)..(9 / 16), confF u) =
      (∫ _ in (0 : ℝ)..(9 / 16), (1 : ℝ)) + int1 - cBal * int2 := by
    unfold confF int1 int2
    rw [intervalIntegral.integral_sub (intervalIntegrable_const.add h1) h2,
      intervalIntegral.integral_add intervalIntegrable_const h1,
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
  have hi2 : int2 ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) int2_lower)
  have hcb : cBal * int2 = int1 := div_mul_cancel₀ int1 hi2
  rw [heq, hcb]
  norm_num

private noncomputable def areaG (u : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..u, confF s

private lemma hasDerivAt_areaG (u : ℝ) : HasDerivAt areaG (confF u) u :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_confF.continuous.intervalIntegrable _ _)
    (contDiff_confF.continuous.stronglyMeasurableAtFilter _ _)
    contDiff_confF.continuous.continuousAt

private lemma contDiff_areaG : ContDiff ℝ ∞ areaG := by
  rw [contDiff_infty]
  intro m
  induction m with
  | zero =>
    exact contDiff_zero.2 (continuous_iff_continuousAt.2 fun u => (hasDerivAt_areaG u).continuousAt)
  | succ k _ =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun u => (hasDerivAt_areaG u).differentiableAt, by simp, ?_⟩
    have hd : deriv areaG = confF := funext fun u => (hasDerivAt_areaG u).deriv
    rw [hd]
    exact contDiff_confF.of_le (by exact_mod_cast le_top)

private lemma areaG_sub_lower {u₁ u₂ : ℝ} (h : u₁ ≤ u₂) :
    (9 / 25) * (u₂ - u₁) ≤ areaG u₂ - areaG u₁ := by
  have hc := contDiff_confF.continuous
  have hsub : areaG u₂ - areaG u₁ = ∫ s in u₁..u₂, confF s := by
    unfold areaG
    exact (intervalIntegral.integral_interval_sub_left
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _))
  rw [hsub]
  calc (9 / 25 : ℝ) * (u₂ - u₁)
      = ∫ _ in u₁..u₂, (9 / 25 : ℝ) := by simp; ring
    _ ≤ ∫ s in u₁..u₂, confF s :=
        intervalIntegral.integral_mono_on h intervalIntegrable_const
          (hc.intervalIntegrable _ _) (fun s _ => confF_lower s)

private lemma strictMono_areaG : StrictMono areaG := by
  intro u₁ u₂ h
  have := areaG_sub_lower (le_of_lt h)
  linarith

private lemma surjective_areaG : Function.Surjective areaG := by
  intro v
  have h0 : areaG 0 = 0 := by unfold areaG; simp
  set R : ℝ := (25 / 9) * |v| + 1
  have hR : 0 ≤ R := by positivity
  have hhi : v ≤ areaG R := by
    have := areaG_sub_lower hR
    have habs : v ≤ |v| := le_abs_self v
    rw [h0] at this
    dsimp [R] at this
    linarith
  have hlo : areaG (-R) ≤ v := by
    have := areaG_sub_lower (neg_nonpos.2 hR)
    have habs : -|v| ≤ v := neg_abs_le v
    rw [h0] at this
    dsimp [R] at this
    linarith
  obtain ⟨u, _, hu⟩ := intermediate_value_Icc (by linarith : -R ≤ R)
    contDiff_areaG.continuous.continuousOn ⟨hlo, hhi⟩
  exact ⟨u, hu⟩

private lemma areaG_bulb {u : ℝ} (hu : u ≤ r0 ^ 2) : areaG u = bulbA ^ 2 * u := by
  unfold areaG
  calc (∫ s in (0 : ℝ)..u, confF s)
      = ∫ _ in (0 : ℝ)..u, bulbA ^ 2 := by
        refine intervalIntegral.integral_congr (fun s hs => ?_)
        have hsu : s ≤ r0 ^ 2 := by
          rcases Set.mem_uIcc.1 hs with ⟨_, h2⟩ | ⟨_, h2⟩
          · exact le_trans h2 hu
          · exact le_trans h2 (by unfold r0; norm_num)
        exact confF_bulb hsu
    _ = bulbA ^ 2 * u := by simp [mul_comm]

private lemma areaG_outer {u : ℝ} (hu : 9 / 16 ≤ u) : areaG u = u := by
  have hc := contDiff_confF.continuous
  have hsp : areaG u = (∫ s in (0 : ℝ)..(9 / 16), confF s) + ∫ s in (9 / 16 : ℝ)..u, confF s := by
    unfold areaG
    exact (intervalIntegral.integral_add_adjacent_intervals
      (hc.intervalIntegrable _ _) (hc.intervalIntegrable _ _)).symm
  have htl : (∫ s in (9 / 16 : ℝ)..u, confF s) = u - 9 / 16 := by
    calc (∫ s in (9 / 16 : ℝ)..u, confF s)
        = ∫ _ in (9 / 16 : ℝ)..u, (1 : ℝ) := by
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          rw [Set.uIcc_of_le hu] at hs
          exact confF_outer hs.1
      _ = u - 9 / 16 := by simp
  rw [hsp, integral_confF_bal, htl]
  ring

private noncomputable def areaH (v : ℝ) : ℝ :=
  Function.surjInv surjective_areaG v

private lemma areaG_areaH (v : ℝ) : areaG (areaH v) = v :=
  Function.surjInv_eq surjective_areaG v

private lemma areaH_areaG (u : ℝ) : areaH (areaG u) = u :=
  strictMono_areaG.injective (areaG_areaH (areaG u))

private lemma areaH_lipschitz (v₁ v₂ : ℝ) :
    |areaH v₁ - areaH v₂| ≤ (25 / 9) * |v₁ - v₂| := by
  rcases le_total (areaH v₁) (areaH v₂) with h | h
  · have h1 := areaG_sub_lower h
    rw [areaG_areaH, areaG_areaH] at h1
    have hv : 0 ≤ v₂ - v₁ := by linarith
    rw [abs_of_nonpos (by linarith), abs_of_nonpos (by linarith)]
    linarith
  · have h1 := areaG_sub_lower h
    rw [areaG_areaH, areaG_areaH] at h1
    have hv : 0 ≤ v₁ - v₂ := by linarith
    rw [abs_of_nonneg (by linarith), abs_of_nonneg hv]
    linarith

private lemma continuous_areaH : Continuous areaH := by
  rw [Metric.continuous_iff]
  intro v ε hε
  refine ⟨(9 / 25) * ε, by positivity, fun w hw => ?_⟩
  rw [Real.dist_eq] at hw ⊢
  have := areaH_lipschitz w v
  linarith

private lemma hasDerivAt_areaH (v : ℝ) : HasDerivAt areaH (confF (areaH v))⁻¹ v := by
  have hd : HasDerivAt areaG (confF (areaH v)) (areaH v) := hasDerivAt_areaG (areaH v)
  have hne : confF (areaH v) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (confF_lower _))
  exact hd.of_local_left_inverse continuous_areaH.continuousAt hne
    (Filter.Eventually.of_forall areaG_areaH)

private lemma contDiff_areaH : ContDiff ℝ ∞ areaH := by
  rw [contDiff_infty]
  intro m
  induction m with
  | zero => exact contDiff_zero.2 continuous_areaH
  | succ k ih =>
    rw [show ((k + 1 : ℕ) : WithTop ℕ∞) = (k : ℕ) + 1 from rfl, contDiff_succ_iff_deriv]
    refine ⟨fun v => (hasDerivAt_areaH v).differentiableAt, by simp, ?_⟩
    have hd : deriv areaH = fun v => (confF (areaH v))⁻¹ :=
      funext fun v => (hasDerivAt_areaH v).deriv
    rw [hd]
    exact ((contDiff_confF.of_le (by exact_mod_cast le_top)).comp ih).inv
      (fun v => ne_of_gt (lt_of_lt_of_le (by norm_num) (confF_lower _)))

private lemma areaH_bulb {v : ℝ} (hv : v ≤ 1 / 25) : areaH v = v / bulbA ^ 2 := by
  have hu : v / bulbA ^ 2 ≤ r0 ^ 2 := by unfold bulbA r0; norm_num; linarith
  have hg : areaG (v / bulbA ^ 2) = v := by
    rw [areaG_bulb hu]
    unfold bulbA; ring
  simpa [areaH_areaG] using congrArg areaH hg.symm

private lemma areaH_outer {v : ℝ} (hv : 9 / 16 ≤ v) : areaH v = v := by
  simpa [areaH_areaG] using congrArg areaH (areaG_outer hv).symm

private lemma areaH_pos {v : ℝ} (hv : 0 < v) : 0 < areaH v := by
  have _ : 0 < v := hv
  by_contra hle
  push Not at hle
  have := strictMono_areaG.monotone hle
  rw [areaG_areaH, show areaG 0 = 0 by unfold areaG; simp] at this
  linarith

private noncomputable def radScale (v : ℝ) : ℝ :=
  if v ≤ 1 / 50 then 1 / bulbA else Real.sqrt (areaH v / v)

private lemma radScale_eq_const {v : ℝ} (hv : v < 1 / 25) : radScale v = 1 / bulbA := by
  unfold radScale
  split_ifs with h
  · rfl
  · push Not at h
    have hv_pos : 0 < v := by linarith
    rw [areaH_bulb (le_of_lt hv), div_div, mul_comm (bulbA ^ 2) v, ← div_div,
      div_self (ne_of_gt hv_pos)]
    unfold bulbA
    rw [show (1 : ℝ) / 200 ^ 2 = (1 / 200 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]

private lemma radScale_eq_sqrt {v : ℝ} (hv : 1 / 100 < v) :
    radScale v = Real.sqrt (areaH v / v) := by
  unfold radScale
  split_ifs with h
  · have hv_pos : 0 < v := by linarith
    rw [areaH_bulb (by linarith), div_div, mul_comm (bulbA ^ 2) v, ← div_div,
      div_self (ne_of_gt hv_pos)]
    unfold bulbA
    rw [show (1 : ℝ) / 200 ^ 2 = (1 / 200 : ℝ) ^ 2 by norm_num,
      Real.sqrt_sq (by norm_num)]
  · rfl

private lemma contDiff_radScale : ContDiff ℝ ∞ radScale := by
  rw [contDiff_iff_contDiffAt]
  intro v
  by_cases hv : v < 1 / 25
  · have hev : radScale =ᶠ[nhds v] fun _ => 1 / bulbA :=
      Filter.eventually_of_mem (isOpen_Iio.mem_nhds hv) (fun w hw => radScale_eq_const hw)
    exact contDiffAt_const.congr_of_eventuallyEq hev
  · have hv' : 1 / 100 < v := by linarith
    have hev : radScale =ᶠ[nhds v] fun w => Real.sqrt (areaH w / w) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hv') (fun w hw => radScale_eq_sqrt hw)
    have hpos : 0 < v := by linarith
    have hquot : ContDiffAt ℝ ∞ (fun w => areaH w / w) v :=
      contDiff_areaH.contDiffAt.div contDiffAt_id (ne_of_gt hpos)
    have hqpos : areaH v / v ≠ 0 := ne_of_gt (div_pos (areaH_pos hpos) hpos)
    exact (hquot.sqrt hqpos).congr_of_eventuallyEq hev

private lemma radScale_pos (v : ℝ) : 0 < radScale v := by
  unfold radScale
  split_ifs with h
  · unfold bulbA; norm_num
  · push Not at h
    have hv : 0 < v := by linarith
    exact Real.sqrt_pos.2 (div_pos (areaH_pos hv) hv)

private lemma radScale_outer {v : ℝ} (hv : 9 / 16 ≤ v) : radScale v = 1 := by
  rw [radScale_eq_sqrt (by linarith), areaH_outer hv, div_self (by linarith), Real.sqrt_one]

private lemma contDiff_deriv_radScale : ContDiff ℝ ∞ (deriv radScale) := by
  rw [contDiff_infty]
  intro m
  exact (contDiff_radScale.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'

private lemma deriv_radScale_outer {v : ℝ} (hv : 9 / 16 ≤ v) : deriv radScale v = 0 := by
  have hgt : ∀ w : ℝ, 9 / 16 < w → deriv radScale w = 0 := by
    intro w hw
    have hev : radScale =ᶠ[nhds w] fun _ => (1 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hw) (fun z hz => radScale_outer (le_of_lt hz))
    rw [hev.deriv_eq, deriv_const]
  rcases lt_or_eq_of_le hv with hlt | rfl
  · exact hgt v hlt
  · have hcont : Continuous (deriv radScale) :=
      contDiff_deriv_radScale.continuous
    have htend : Filter.Tendsto (fun k : ℕ => (9 / 16 : ℝ) + 1 / ((k : ℝ) + 1))
        Filter.atTop (nhds (9 / 16)) := by
      simpa using (tendsto_const_nhds (x := (9 / 16 : ℝ))).add tendsto_one_div_add_atTop_nhds_zero_nat
    have h1 := hcont.continuousAt.tendsto.comp htend
    have h2 : (deriv radScale ∘ fun k : ℕ => (9 / 16 : ℝ) + 1 / ((k : ℝ) + 1)) = fun _ => 0 := by
      ext k; exact hgt _ (lt_add_of_pos_right _ (by positivity))
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds

private lemma radScale_sq_mul {v : ℝ} (_hv : 0 ≤ v) : v * radScale v ^ 2 = areaH v := by
  by_cases h : v < 1 / 25
  · rw [radScale_eq_const h, areaH_bulb (le_of_lt h)]
    ring
  · have hv_pos : 0 < v := by linarith
    rw [radScale_eq_sqrt (by linarith),
      Real.sq_sqrt (le_of_lt (div_pos (areaH_pos hv_pos) hv_pos)),
      mul_div_cancel₀ _ (ne_of_gt hv_pos)]

private lemma radScale_det_id {v : ℝ} (hv : 0 ≤ v) :
    radScale v * (radScale v + 2 * v * deriv radScale v) = (confF (areaH v))⁻¹ := by
  rcases eq_or_lt_of_le hv with rfl | hpos
  · have h0 : areaH 0 = 0 := by simpa using areaH_bulb (show (0 : ℝ) ≤ 1 / 25 by norm_num)
    rw [radScale_eq_const (by norm_num), h0, confF_bulb (by unfold r0; norm_num)]
    unfold bulbA; norm_num
  · have hd1 : HasDerivAt (fun w => w * radScale w ^ 2)
        (1 * radScale v ^ 2 + v * (2 * radScale v ^ (2 - 1) * deriv radScale v)) v :=
      (hasDerivAt_id v).mul ((contDiff_radScale.differentiable (by simp) v).hasDerivAt.pow 2)
    have hev : (fun w => w * radScale w ^ 2) =ᶠ[nhds v] areaH :=
      Filter.eventually_of_mem (isOpen_Ioi.mem_nhds hpos) (fun w hw => radScale_sq_mul (le_of_lt hw))
    have hd2 : HasDerivAt (fun w => w * radScale w ^ 2) (confF (areaH v))⁻¹ v :=
      (hasDerivAt_areaH v).congr_of_eventuallyEq hev
    have heq := hd1.unique hd2
    linarith

private noncomputable def psiMap (y : ℝ × ℝ) : ℝ × ℝ :=
  let v := y.1 ^ 2 + y.2 ^ 2
  (radScale v * y.1, radScale v * y.2)

private noncomputable def j11 (y : ℝ × ℝ) : ℝ :=
  let v := y.1 ^ 2 + y.2 ^ 2
  radScale v + 2 * deriv radScale v * y.1 ^ 2

private noncomputable def j12 (y : ℝ × ℝ) : ℝ :=
  let v := y.1 ^ 2 + y.2 ^ 2
  2 * deriv radScale v * y.1 * y.2

private noncomputable def j22 (y : ℝ × ℝ) : ℝ :=
  let v := y.1 ^ 2 + y.2 ^ 2
  radScale v + 2 * deriv radScale v * y.2 ^ 2

private noncomputable def h11 (y : ℝ × ℝ) : ℝ :=
  confF (areaH (y.1 ^ 2 + y.2 ^ 2)) * (j11 y ^ 2 + j12 y ^ 2)

private noncomputable def h12 (y : ℝ × ℝ) : ℝ :=
  confF (areaH (y.1 ^ 2 + y.2 ^ 2)) * (j11 y * j12 y + j12 y * j22 y)

private noncomputable def h22 (y : ℝ × ℝ) : ℝ :=
  confF (areaH (y.1 ^ 2 + y.2 ^ 2)) * (j12 y ^ 2 + j22 y ^ 2)

private lemma contDiff_h11 : ContDiff ℝ ∞ h11 := by
  have hv : ContDiff ℝ ∞ (fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2) :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hdr : ContDiff ℝ ∞ (deriv radScale) := contDiff_deriv_radScale
  have hj11 : ContDiff ℝ ∞ j11 :=
    (contDiff_radScale.comp hv).add
      ((contDiff_const.mul (hdr.comp hv)).mul (contDiff_fst.pow 2))
  have hj12 : ContDiff ℝ ∞ j12 :=
    ((contDiff_const.mul (hdr.comp hv)).mul contDiff_fst).mul contDiff_snd
  exact (contDiff_confF.comp (contDiff_areaH.comp hv)).mul ((hj11.pow 2).add (hj12.pow 2))

private lemma contDiff_h12 : ContDiff ℝ ∞ h12 := by
  have hv : ContDiff ℝ ∞ (fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2) :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hdr : ContDiff ℝ ∞ (deriv radScale) := contDiff_deriv_radScale
  have hj11 : ContDiff ℝ ∞ j11 :=
    (contDiff_radScale.comp hv).add
      ((contDiff_const.mul (hdr.comp hv)).mul (contDiff_fst.pow 2))
  have hj12 : ContDiff ℝ ∞ j12 :=
    ((contDiff_const.mul (hdr.comp hv)).mul contDiff_fst).mul contDiff_snd
  have hj22 : ContDiff ℝ ∞ j22 :=
    (contDiff_radScale.comp hv).add
      ((contDiff_const.mul (hdr.comp hv)).mul (contDiff_snd.pow 2))
  exact (contDiff_confF.comp (contDiff_areaH.comp hv)).mul
    ((hj11.mul hj12).add (hj12.mul hj22))

private lemma contDiff_h22 : ContDiff ℝ ∞ h22 := by
  have hv : ContDiff ℝ ∞ (fun y : ℝ × ℝ => y.1 ^ 2 + y.2 ^ 2) :=
    (contDiff_fst.pow 2).add (contDiff_snd.pow 2)
  have hdr : ContDiff ℝ ∞ (deriv radScale) := contDiff_deriv_radScale
  have hj12 : ContDiff ℝ ∞ j12 :=
    ((contDiff_const.mul (hdr.comp hv)).mul contDiff_fst).mul contDiff_snd
  have hj22 : ContDiff ℝ ∞ j22 :=
    (contDiff_radScale.comp hv).add
      ((contDiff_const.mul (hdr.comp hv)).mul (contDiff_snd.pow 2))
  exact (contDiff_confF.comp (contDiff_areaH.comp hv)).mul ((hj12.pow 2).add (hj22.pow 2))

private lemma h_det_eq_one (y : ℝ × ℝ) : h11 y * h22 y - h12 y ^ 2 = 1 := by
  set v := y.1 ^ 2 + y.2 ^ 2
  have hv : 0 ≤ v := by positivity
  have hjdet : j11 y * j22 y - j12 y ^ 2 = (confF (areaH v))⁻¹ := by
    calc j11 y * j22 y - j12 y ^ 2
        = radScale v * (radScale v + 2 * v * deriv radScale v) := by
          unfold j11 j12 j22; dsimp [v]; ring
      _ = (confF (areaH v))⁻¹ := radScale_det_id hv
  have hf : confF (areaH v) ≠ 0 := ne_of_gt (lt_of_lt_of_le (by norm_num) (confF_lower _))
  calc h11 y * h22 y - h12 y ^ 2
      = confF (areaH v) ^ 2 * (j11 y * j22 y - j12 y ^ 2) ^ 2 := by
        unfold h11 h12 h22; dsimp [v]; ring
    _ = confF (areaH v) ^ 2 * ((confF (areaH v))⁻¹) ^ 2 := by rw [hjdet]
    _ = 1 := by field_simp

private lemma h_outer {y : ℝ × ℝ} (hy : 9 / 16 ≤ y.1 ^ 2 + y.2 ^ 2) :
    h11 y = 1 ∧ h12 y = 0 ∧ h22 y = 1 := by
  have hr := radScale_outer hy
  have hdr := deriv_radScale_outer hy
  have hf : confF (areaH (y.1 ^ 2 + y.2 ^ 2)) = 1 := by
    rw [areaH_outer hy, confF_outer hy]
  unfold h11 h12 h22 j11 j12 j22
  simp [hr, hdr, hf]

private noncomputable def hQuad (y u : ℝ × ℝ) : ℝ :=
  h11 y * u.1 ^ 2 + 2 * h12 y * u.1 * u.2 + h22 y * u.2 ^ 2

private lemma hQuad_eq_pullback (y u : ℝ × ℝ) :
    hQuad y u = confF ((psiMap y).1 ^ 2 + (psiMap y).2 ^ 2) *
      ((j11 y * u.1 + j12 y * u.2) ^ 2 + (j12 y * u.1 + j22 y * u.2) ^ 2) := by
  have hnorm : (psiMap y).1 ^ 2 + (psiMap y).2 ^ 2 = areaH (y.1 ^ 2 + y.2 ^ 2) := by
    unfold psiMap
    calc (radScale (y.1 ^ 2 + y.2 ^ 2) * y.1) ^ 2 + (radScale (y.1 ^ 2 + y.2 ^ 2) * y.2) ^ 2
        = (y.1 ^ 2 + y.2 ^ 2) * radScale (y.1 ^ 2 + y.2 ^ 2) ^ 2 := by ring
      _ = areaH (y.1 ^ 2 + y.2 ^ 2) := radScale_sq_mul (by positivity)
  rw [hnorm]
  unfold hQuad h11 h12 h22
  ring

private lemma h22_pos (y : ℝ × ℝ) : 0 < h22 y := by
  have h1 := h_det_eq_one y
  have hf : 0 < confF (areaH (y.1 ^ 2 + y.2 ^ 2)) :=
    lt_of_lt_of_le (by norm_num) (confF_lower _)
  have hnn : 0 ≤ h22 y := by unfold h22; positivity
  rcases eq_or_lt_of_le hnn with h0 | hpos
  · exfalso; rw [← h0] at h1; nlinarith [sq_nonneg (h12 y)]
  · exact hpos

private lemma h_uniform_bounds :
    ∃ Mh : ℝ, 2 ≤ Mh ∧ ∀ y u : ℝ × ℝ,
      Mh⁻¹ * (u.1 ^ 2 + u.2 ^ 2) ≤ hQuad y u ∧ hQuad y u ≤ Mh * (u.1 ^ 2 + u.2 ^ 2) := by
  have hcont : Continuous (fun y : ℝ × ℝ => h11 y + h22 y) :=
    contDiff_h11.continuous.add contDiff_h22.continuous
  obtain ⟨y₀, _, hy₀⟩ := (isCompact_closedBall (0 : ℝ × ℝ) 1).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self zero_le_one⟩ hcont.continuousOn
  set Mh : ℝ := max 2 (h11 y₀ + h22 y₀)
  refine ⟨Mh, le_max_left _ _, fun y u => ?_⟩
  have htr : h11 y + h22 y ≤ Mh := by
    by_cases hy : y.1 ^ 2 + y.2 ^ 2 < 9 / 16
    · have hmem : y ∈ Metric.closedBall (0 : ℝ × ℝ) 1 := by
        rw [Metric.mem_closedBall, Prod.dist_eq, max_le_iff]
        simp only [Prod.fst_zero, Prod.snd_zero, Real.dist_eq, sub_zero]
        exact ⟨by nlinarith [sq_abs y.1, sq_nonneg y.2, abs_nonneg y.1],
          by nlinarith [sq_abs y.2, sq_nonneg y.1, abs_nonneg y.2]⟩
      exact le_trans (hy₀ hmem) (le_max_right _ _)
    · obtain ⟨ha, _, hd⟩ := h_outer (le_of_not_gt hy)
      rw [ha, hd]; norm_num [Mh]
  have hdet := h_det_eq_one y
  have hdpos := h22_pos y
  have htr_pos : 0 < h11 y + h22 y := by
    have : 0 ≤ h11 y := by
      have hf : 0 < confF (areaH (y.1 ^ 2 + y.2 ^ 2)) :=
        lt_of_lt_of_le (by norm_num) (confF_lower _)
      unfold h11; positivity
    linarith
  have hMh_pos : 0 < Mh := lt_of_lt_of_le (by norm_num) (le_max_left 2 (h11 y₀ + h22 y₀))
  have hup : hQuad y u ≤ (h11 y + h22 y) * (u.1 ^ 2 + u.2 ^ 2) := by
    have : 0 ≤ h22 y * ((h11 y + h22 y) * (u.1 ^ 2 + u.2 ^ 2) - hQuad y u) := by
      calc h22 y * ((h11 y + h22 y) * (u.1 ^ 2 + u.2 ^ 2) - hQuad y u)
          = (h22 y * u.1 - h12 y * u.2) ^ 2 + (h11 y * h22 y - h12 y ^ 2) * u.2 ^ 2 := by
            unfold hQuad; ring
        _ = (h22 y * u.1 - h12 y * u.2) ^ 2 + u.2 ^ 2 := by rw [hdet]; ring
        _ ≥ 0 := by positivity
    nlinarith
  have hlo : u.1 ^ 2 + u.2 ^ 2 ≤ (h11 y + h22 y) * hQuad y u := by
    have : 0 ≤ (h11 y + h22 y) * hQuad y u - (u.1 ^ 2 + u.2 ^ 2) := by
      calc (h11 y + h22 y) * hQuad y u - (u.1 ^ 2 + u.2 ^ 2)
          = (h11 y + h22 y) * hQuad y u - (h11 y * h22 y - h12 y ^ 2) * (u.1 ^ 2 + u.2 ^ 2) := by
            rw [hdet, one_mul]
        _ = (h11 y * u.1 + h12 y * u.2) ^ 2 + (h12 y * u.1 + h22 y * u.2) ^ 2 := by
            unfold hQuad; ring
        _ ≥ 0 := by positivity
    linarith
  have hq_nn : 0 ≤ hQuad y u := by nlinarith [sq_nonneg u.1, sq_nonneg u.2]
  refine ⟨?_, le_trans hup (mul_le_mul_of_nonneg_right htr (by positivity))⟩
  rw [inv_mul_le_iff₀ hMh_pos]
  exact le_trans hlo (mul_le_mul_of_nonneg_right htr hq_nn)

private lemma curve_psi_deriv {γ : ℝ → ℝ × ℝ} {t : ℝ}
    (h1 : DifferentiableAt ℝ (fun τ => (γ τ).1) t)
    (h2 : DifferentiableAt ℝ (fun τ => (γ τ).2) t) :
    HasDerivAt (fun τ => (psiMap (γ τ)).1)
      (j11 (γ t) * deriv (fun τ => (γ τ).1) t + j12 (γ t) * deriv (fun τ => (γ τ).2) t) t ∧
    HasDerivAt (fun τ => (psiMap (γ τ)).2)
      (j12 (γ t) * deriv (fun τ => (γ τ).1) t + j22 (γ t) * deriv (fun τ => (γ τ).2) t) t := by
  set a := deriv (fun τ => (γ τ).1) t
  set b := deriv (fun τ => (γ τ).2) t
  have hv : HasDerivAt (fun τ => (γ τ).1 ^ 2 + (γ τ).2 ^ 2)
      (2 * (γ t).1 * a + 2 * (γ t).2 * b) t := by
    have hsum := (h1.hasDerivAt.pow 2).add (h2.hasDerivAt.pow 2)
    exact hsum.congr_deriv (by dsimp [a, b]; ring)
  have hr : HasDerivAt (fun τ => radScale ((γ τ).1 ^ 2 + (γ τ).2 ^ 2))
      (deriv radScale ((γ t).1 ^ 2 + (γ t).2 ^ 2) * (2 * (γ t).1 * a + 2 * (γ t).2 * b)) t :=
    (contDiff_radScale.differentiable (by simp) _).hasDerivAt.comp t hv
  refine ⟨?_, ?_⟩
  · exact (hr.mul h1.hasDerivAt).congr_deriv (by dsimp [j11, j12, a, b]; ring)
  · exact (hr.mul h2.hasDerivAt).congr_deriv (by dsimp [j12, j22, a, b]; ring)

private noncomputable def waistR : ℝ := Real.sqrt (areaG (rw ^ 2))

private lemma waistR_bounds : 0 < waistR ∧ waistR < 3 / 4 := by
  have hpos : 0 < areaG (rw ^ 2) := by
    have := strictMono_areaG (show (0 : ℝ) < rw ^ 2 by unfold rw; norm_num)
    simpa [show areaG 0 = 0 by unfold areaG; simp] using this
  have hlt : areaG (rw ^ 2) < (3 / 4) ^ 2 := by
    have := strictMono_areaG (show rw ^ 2 < 9 / 16 by unfold rw; norm_num)
    rw [areaG_outer le_rfl] at this
    linarith
  refine ⟨Real.sqrt_pos.2 hpos, ?_⟩
  calc waistR < Real.sqrt ((3 / 4 : ℝ) ^ 2) := Real.sqrt_lt_sqrt (le_of_lt hpos) hlt
    _ = 3 / 4 := Real.sqrt_sq (by norm_num)

private lemma waistR_sq : waistR ^ 2 = areaG (rw ^ 2) :=
  Real.sq_sqrt (le_of_lt (Real.sqrt_pos.1 waistR_bounds.1))

private lemma psiMap_norm_sq (y : ℝ × ℝ) :
    (psiMap y).1 ^ 2 + (psiMap y).2 ^ 2 = areaH (y.1 ^ 2 + y.2 ^ 2) := by
  unfold psiMap
  calc (radScale (y.1 ^ 2 + y.2 ^ 2) * y.1) ^ 2 + (radScale (y.1 ^ 2 + y.2 ^ 2) * y.2) ^ 2
      = (y.1 ^ 2 + y.2 ^ 2) * radScale (y.1 ^ 2 + y.2 ^ 2) ^ 2 := by ring
    _ = areaH (y.1 ^ 2 + y.2 ^ 2) := radScale_sq_mul (by positivity)

/-- Semicircle along the waist circle `{‖y‖ = waistR}` has `h`-length `< 7 / 1000`. -/
private lemma waist_semicircle_length (s : ℝ) :
    let γ : ℝ → ℝ × ℝ := fun t => (waistR * Real.cos (s + π * t), waistR * Real.sin (s + π * t))
    (∫ t in (0 : ℝ)..1, Real.sqrt (hQuad (γ t)
      (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t))) < 7 / 1000 := by
  intro γ
  have hscale : radScale (waistR ^ 2) * waistR = rw := by
    have h1 : waistR ^ 2 * radScale (waistR ^ 2) ^ 2 = rw ^ 2 := by
      rw [radScale_sq_mul (by positivity), waistR_sq, areaH_areaG]
    have hnn : 0 ≤ radScale (waistR ^ 2) * waistR :=
      mul_nonneg (le_of_lt (radScale_pos _)) (le_of_lt waistR_bounds.1)
    have hrw : 0 ≤ rw := by unfold rw; norm_num
    nlinarith
  have heq : ∀ t : ℝ, Real.sqrt (hQuad (γ t)
      (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t)) = π * rw := by
    intro t
    have hd1 : DifferentiableAt ℝ (fun τ => (γ τ).1) t := by dsimp [γ]; fun_prop
    have hd2 : DifferentiableAt ℝ (fun τ => (γ τ).2) t := by dsimp [γ]; fun_prop
    obtain ⟨hp1, hp2⟩ := curve_psi_deriv hd1 hd2
    have hnorm : (γ t).1 ^ 2 + (γ t).2 ^ 2 = waistR ^ 2 := by
      dsimp [γ]
      calc (waistR * Real.cos (s + π * t)) ^ 2 + (waistR * Real.sin (s + π * t)) ^ 2
          = waistR ^ 2 * (Real.cos (s + π * t) ^ 2 + Real.sin (s + π * t) ^ 2) := by ring
        _ = waistR ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
    have hpsi1 : (fun τ => (psiMap (γ τ)).1) = fun τ => rw * Real.cos (s + π * τ) := by
      ext τ
      have hn : (γ τ).1 ^ 2 + (γ τ).2 ^ 2 = waistR ^ 2 := by
        dsimp [γ]
        calc (waistR * Real.cos (s + π * τ)) ^ 2 + (waistR * Real.sin (s + π * τ)) ^ 2
            = waistR ^ 2 * (Real.cos (s + π * τ) ^ 2 + Real.sin (s + π * τ) ^ 2) := by ring
          _ = waistR ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      dsimp [psiMap]; rw [hn]; dsimp [γ]; rw [← mul_assoc, hscale]
    have hpsi2 : (fun τ => (psiMap (γ τ)).2) = fun τ => rw * Real.sin (s + π * τ) := by
      ext τ
      have hn : (γ τ).1 ^ 2 + (γ τ).2 ^ 2 = waistR ^ 2 := by
        dsimp [γ]
        calc (waistR * Real.cos (s + π * τ)) ^ 2 + (waistR * Real.sin (s + π * τ)) ^ 2
            = waistR ^ 2 * (Real.cos (s + π * τ) ^ 2 + Real.sin (s + π * τ) ^ 2) := by ring
          _ = waistR ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
      dsimp [psiMap]; rw [hn]; dsimp [γ]; rw [← mul_assoc, hscale]
    have hq1 : j11 (γ t) * deriv (fun τ => (γ τ).1) t + j12 (γ t) * deriv (fun τ => (γ τ).2) t =
        -(rw * π * Real.sin (s + π * t)) := by
      rw [hpsi1] at hp1
      have hstd : HasDerivAt (fun τ => rw * Real.cos (s + π * τ))
          (rw * (-Real.sin (s + π * t) * π)) t := by
        have := ((hasDerivAt_id t).const_mul π).const_add s
        simpa using (this.cos).const_mul rw
      linarith [hp1.unique hstd]
    have hq2 : j12 (γ t) * deriv (fun τ => (γ τ).1) t + j22 (γ t) * deriv (fun τ => (γ τ).2) t =
        rw * π * Real.cos (s + π * t) := by
      rw [hpsi2] at hp2
      have hstd : HasDerivAt (fun τ => rw * Real.sin (s + π * τ))
          (rw * (Real.cos (s + π * t) * π)) t := by
        have := ((hasDerivAt_id t).const_mul π).const_add s
        simpa using (this.sin).const_mul rw
      linarith [hp2.unique hstd]
    have hpnorm : (psiMap (γ t)).1 ^ 2 + (psiMap (γ t)).2 ^ 2 = rw ^ 2 := by
      rw [psiMap_norm_sq, hnorm, waistR_sq, areaH_areaG]
    rw [hQuad_eq_pullback, hpnorm, confF_waist, one_mul, hq1, hq2]
    have hsq : (-(rw * π * Real.sin (s + π * t))) ^ 2 + (rw * π * Real.cos (s + π * t)) ^ 2 =
        (π * rw) ^ 2 := by
      calc (-(rw * π * Real.sin (s + π * t))) ^ 2 + (rw * π * Real.cos (s + π * t)) ^ 2
          = (π * rw) ^ 2 * (Real.sin (s + π * t) ^ 2 + Real.cos (s + π * t) ^ 2) := by ring
        _ = (π * rw) ^ 2 := by rw [Real.sin_sq_add_cos_sq, mul_one]
    rw [hsq, Real.sqrt_sq (by unfold rw; positivity)]
  simp_rw [heq]
  simp only [intervalIntegral.integral_const, sub_zero, smul_eq_mul, one_mul]
  have hpi : π < 3.15 := Real.pi_lt_d2
  unfold rw
  linarith

/-- Every `C¹` curve from `{‖y‖ = waistR}` to `(0, 0)` has `h`-length `≥ 1 / 10`. -/
private lemma bulb_curve_length_lower {γ : ℝ → ℝ × ℝ}
    (hc1 : ContDiff ℝ 1 γ)
    (h0 : (γ 0).1 ^ 2 + (γ 0).2 ^ 2 = waistR ^ 2)
    (h1 : γ 1 = (0, 0)) :
    (1 / 10 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (hQuad (γ t)
      (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t)) := by
  set η : ℝ → ℝ × ℝ := fun t => psiMap (γ t)
  have hη0 : (η 0).1 ^ 2 + (η 0).2 ^ 2 = rw ^ 2 := by
    dsimp [η]; rw [psiMap_norm_sq, h0, waistR_sq, areaH_areaG]
  have hη1 : (η 1).1 ^ 2 + (η 1).2 ^ 2 = 0 := by
    dsimp [η, psiMap]; rw [h1]; norm_num
  set ε : ℝ := 1 / 10000
  set rad : ℝ → ℝ := fun t => Real.sqrt ((η t).1 ^ 2 + (η t).2 ^ 2 + ε ^ 2)
  -- Simpler: use `t ↦ ∫ s in 0..rad t, g(s)` with `g(s) = bulbA` on `s ≤ r0`, smooth & `0 ≤ g(s) ≤ √(confF(s²))`!
  set g : ℝ → ℝ := fun s => bulbA * smoothStep ((r0 - s) / (r0 / 4))
  have hg_cont : Continuous g :=
    continuous_const.mul (contDiff_smoothStep.continuous.comp
      ((continuous_const.sub continuous_id).div_const _))
  have hg_le : ∀ t : ℝ, g (rad t) ≤ Real.sqrt (confF ((η t).1 ^ 2 + (η t).2 ^ 2)) := by
    intro t
    by_cases hs : r0 ≤ rad t
    · have hz : g (rad t) = 0 := by
        dsimp [g]; rw [smoothStep_of_nonpos (by unfold r0 at *; norm_num at *; linarith), mul_zero]
      rw [hz]; exact Real.sqrt_nonneg _
    · push Not at hs
      have hu : (η t).1 ^ 2 + (η t).2 ^ 2 ≤ r0 ^ 2 := by
        have hsq : (η t).1 ^ 2 + (η t).2 ^ 2 + ε ^ 2 < r0 ^ 2 := by
          have := Real.sq_sqrt (show 0 ≤ (η t).1 ^ 2 + (η t).2 ^ 2 + ε ^ 2 by positivity)
          nlinarith [Real.sqrt_nonneg ((η t).1 ^ 2 + (η t).2 ^ 2 + ε ^ 2)]
        nlinarith [sq_nonneg ε]
      rw [confF_bulb hu, Real.sqrt_sq (by unfold bulbA; norm_num)]
      dsimp [g]
      exact mul_le_of_le_one_right (by unfold bulbA; norm_num) (smoothStep_le_one _)
  have hg_nn : ∀ s : ℝ, 0 ≤ g s := fun s =>
    mul_nonneg (by unfold bulbA; norm_num) (smoothStep_nonneg _)
  set Φ : ℝ → ℝ := fun r => ∫ s in (0 : ℝ)..r, g s
  have hγ1 : ContDiff ℝ 1 (fun τ => (γ τ).1) := contDiff_fst.comp hc1
  have hγ2 : ContDiff ℝ 1 (fun τ => (γ τ).2) := contDiff_snd.comp hc1
  have hderiv : ∀ t : ℝ, HasDerivAt (fun τ => -(Φ (rad τ)))
      (-(g (rad t) * (((η t).1 * (j11 (γ t) * deriv (fun τ => (γ τ).1) t +
          j12 (γ t) * deriv (fun τ => (γ τ).2) t) +
        (η t).2 * (j12 (γ t) * deriv (fun τ => (γ τ).1) t +
          j22 (γ t) * deriv (fun τ => (γ τ).2) t)) / rad t))) t := by
    intro t
    obtain ⟨hp1, hp2⟩ := curve_psi_deriv (hγ1.differentiable one_ne_zero t) (hγ2.differentiable one_ne_zero t)
    set q1 := j11 (γ t) * deriv (fun τ => (γ τ).1) t + j12 (γ t) * deriv (fun τ => (γ τ).2) t
    set q2 := j12 (γ t) * deriv (fun τ => (γ τ).1) t + j22 (γ t) * deriv (fun τ => (γ τ).2) t
    have hsum : HasDerivAt (fun τ => (η τ).1 ^ 2 + (η τ).2 ^ 2 + ε ^ 2)
        (2 * ((η t).1 * q1 + (η t).2 * q2)) t := by
      exact (((hp1.pow 2).add (hp2.pow 2)).add_const (ε ^ 2)).congr_deriv (by dsimp [η, q1, q2]; ring)
    have hne : (η t).1 ^ 2 + (η t).2 ^ 2 + ε ^ 2 ≠ 0 := ne_of_gt (by dsimp [ε]; positivity)
    have hrad : HasDerivAt rad (((η t).1 * q1 + (η t).2 * q2) / rad t) t := by
      convert hsum.sqrt hne using 1; dsimp [rad]; ring
    have hΦ : HasDerivAt Φ (g (rad t)) (rad t) :=
      intervalIntegral.integral_hasDerivAt_right (hg_cont.intervalIntegrable _ _)
        (hg_cont.stronglyMeasurableAtFilter _ _) hg_cont.continuousAt
    exact (hΦ.comp t hrad).neg
  have hdom : ∀ t : ℝ,
      -(g (rad t) * (((η t).1 * (j11 (γ t) * deriv (fun τ => (γ τ).1) t +
          j12 (γ t) * deriv (fun τ => (γ τ).2) t) +
        (η t).2 * (j12 (γ t) * deriv (fun τ => (γ τ).1) t +
          j22 (γ t) * deriv (fun τ => (γ τ).2) t)) / rad t)) ≤
      Real.sqrt (hQuad (γ t) (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t)) := by
    intro t
    set q1 := j11 (γ t) * deriv (fun τ => (γ τ).1) t + j12 (γ t) * deriv (fun τ => (γ τ).2) t
    set q2 := j12 (γ t) * deriv (fun τ => (γ τ).1) t + j22 (γ t) * deriv (fun τ => (γ τ).2) t
    have hrpos : 0 < rad t := Real.sqrt_pos.2 (by dsimp [ε]; positivity)
    have hcs : |((η t).1 * q1 + (η t).2 * q2)| ≤ rad t * Real.sqrt (q1 ^ 2 + q2 ^ 2) := by
      have hsq : ((η t).1 * q1 + (η t).2 * q2) ^ 2 ≤
          ((η t).1 ^ 2 + (η t).2 ^ 2 + ε ^ 2) * (q1 ^ 2 + q2 ^ 2) := by
        nlinarith [sq_nonneg ((η t).1 * q2 - (η t).2 * q1), sq_nonneg (ε * q1), sq_nonneg (ε * q2)]
      have hrsq : rad t ^ 2 = (η t).1 ^ 2 + (η t).2 ^ 2 + ε ^ 2 :=
        Real.sq_sqrt (by dsimp [ε]; positivity)
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hrpos), ← Real.sqrt_mul (by positivity)]
      exact Real.sqrt_le_sqrt (by rwa [hrsq])
    have hdiv : -(((η t).1 * q1 + (η t).2 * q2) / rad t) ≤ Real.sqrt (q1 ^ 2 + q2 ^ 2) := by
      rw [← neg_div, div_le_iff₀ hrpos]
      exact le_trans (neg_le_abs _) (by linarith [hcs])
    calc -(g (rad t) * (((η t).1 * q1 + (η t).2 * q2) / rad t))
        = g (rad t) * (-(((η t).1 * q1 + (η t).2 * q2) / rad t)) := by ring
      _ ≤ g (rad t) * Real.sqrt (q1 ^ 2 + q2 ^ 2) :=
          mul_le_mul_of_nonneg_left hdiv (hg_nn _)
      _ ≤ Real.sqrt (confF ((η t).1 ^ 2 + (η t).2 ^ 2)) * Real.sqrt (q1 ^ 2 + q2 ^ 2) :=
          mul_le_mul_of_nonneg_right (hg_le t) (Real.sqrt_nonneg _)
      _ = Real.sqrt (hQuad (γ t) (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t)) := by
          rw [← Real.sqrt_mul (le_of_lt (lt_of_lt_of_le (by norm_num) (confF_lower _))),
            hQuad_eq_pullback]
  have hcont_d1 : Continuous (fun τ => deriv (fun s => (γ s).1) τ) :=
    (hγ1.continuous_deriv le_rfl)
  have hcont_d2 : Continuous (fun τ => deriv (fun s => (γ s).2) τ) :=
    (hγ2.continuous_deriv le_rfl)
  have hint_lhs : IntervalIntegrable (fun t => deriv (fun τ => -(Φ (rad τ))) t)
      MeasureTheory.volume 0 1 := by
    have hfun : (fun t => deriv (fun τ => -(Φ (rad τ))) t) = fun t =>
        -(g (rad t) * (((η t).1 * (j11 (γ t) * deriv (fun τ => (γ τ).1) t +
            j12 (γ t) * deriv (fun τ => (γ τ).2) t) +
          (η t).2 * (j12 (γ t) * deriv (fun τ => (γ τ).1) t +
            j22 (γ t) * deriv (fun τ => (γ τ).2) t)) / rad t)) :=
      funext fun t => (hderiv t).deriv
    rw [hfun]
    have hcont_η : Continuous η := by
      dsimp [η, psiMap]
      have hv : Continuous (fun t => (γ t).1 ^ 2 + (γ t).2 ^ 2) :=
        (hγ1.continuous.pow 2).add (hγ2.continuous.pow 2)
      exact ((contDiff_radScale.continuous.comp hv).mul hγ1.continuous).prodMk
        ((contDiff_radScale.continuous.comp hv).mul hγ2.continuous)
    have hcont_rad : Continuous rad :=
      (((hcont_η.fst.pow 2).add (hcont_η.snd.pow 2)).add continuous_const).sqrt
    have hrad_ne : ∀ t, rad t ≠ 0 := fun t => ne_of_gt (Real.sqrt_pos.2 (by dsimp [ε]; positivity))
    have hv : Continuous (fun t => (γ t).1 ^ 2 + (γ t).2 ^ 2) :=
      (hγ1.continuous.pow 2).add (hγ2.continuous.pow 2)
    have hdr : Continuous (deriv radScale) := contDiff_deriv_radScale.continuous
    have hcj11 : Continuous (fun t => j11 (γ t)) :=
      (contDiff_radScale.continuous.comp hv).add
        ((continuous_const.mul (hdr.comp hv)).mul (hγ1.continuous.pow 2))
    have hcj12 : Continuous (fun t => j12 (γ t)) :=
      ((continuous_const.mul (hdr.comp hv)).mul hγ1.continuous).mul hγ2.continuous
    have hcj22 : Continuous (fun t => j22 (γ t)) :=
      (contDiff_radScale.continuous.comp hv).add
        ((continuous_const.mul (hdr.comp hv)).mul (hγ2.continuous.pow 2))
    refine (((hg_cont.comp hcont_rad).mul ?_).neg).intervalIntegrable _ _
    exact ((hcont_η.fst.mul ((hcj11.mul hcont_d1).add (hcj12.mul hcont_d2))).add
      (hcont_η.snd.mul ((hcj12.mul hcont_d1).add (hcj22.mul hcont_d2)))).div hcont_rad hrad_ne
  have hint_rhs : IntervalIntegrable (fun t => Real.sqrt (hQuad (γ t)
      (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t))) MeasureTheory.volume 0 1 := by
    have hcq : Continuous (fun t => hQuad (γ t)
        (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t)) := by
      unfold hQuad
      exact (((contDiff_h11.continuous.comp hc1.continuous).mul (hcont_d1.pow 2)).add
        (((continuous_const.mul (contDiff_h12.continuous.comp hc1.continuous)).mul hcont_d1).mul
          hcont_d2)).add
        ((contDiff_h22.continuous.comp hc1.continuous).mul (hcont_d2.pow 2))
    exact hcq.sqrt.intervalIntegrable _ _
  have hftc : Φ (rad 0) - Φ (rad 1) ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (hQuad (γ t)
      (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t)) := by
    have h1' : (∫ t in (0 : ℝ)..1, deriv (fun τ => -(Φ (rad τ))) t) =
        -(Φ (rad 1)) - -(Φ (rad 0)) :=
      intervalIntegral.integral_deriv_eq_sub (fun t _ => (hderiv t).differentiableAt) hint_lhs
    have h2' : (∫ t in (0 : ℝ)..1, deriv (fun τ => -(Φ (rad τ))) t) ≤
        ∫ t in (0 : ℝ)..1, Real.sqrt (hQuad (γ t)
          (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t)) :=
      intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs
        (fun t _ => by rw [(hderiv t).deriv]; exact hdom t)
    linarith
  have hr1 : rad 1 = ε := by dsimp [rad]; rw [hη1, zero_add]; exact Real.sqrt_sq (by dsimp [ε]; norm_num)
  have hr0 : (3 / 4) * r0 ≤ rad 0 := by
    dsimp [rad]; rw [hη0]
    rw [← Real.sqrt_sq (show (0 : ℝ) ≤ (3 / 4) * r0 by unfold r0; norm_num)]
    exact Real.sqrt_le_sqrt (by unfold r0 rw; dsimp [ε]; norm_num)
  have hdiff : Φ (rad 0) - Φ (rad 1) = ∫ s in rad 1..rad 0, g s :=
    intervalIntegral.integral_interval_sub_left
      (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  have hlo : (1 / 10 : ℝ) ≤ ∫ s in rad 1..rad 0, g s := by
    have ha : ε ≤ (3 / 4) * r0 := by dsimp [ε]; unfold r0; norm_num
    calc (1 / 10 : ℝ)
        ≤ ∫ _ in ε..((3 / 4) * r0), bulbA := by unfold bulbA r0; dsimp [ε]; norm_num
      _ = ∫ s in ε..((3 / 4) * r0), g s := by
          refine intervalIntegral.integral_congr (fun s hs => ?_)
          rw [Set.uIcc_of_le ha] at hs
          dsimp [g]
          have hge : 1 ≤ (r0 - s) / (r0 / 4) := by
            have hs2 := hs.2; unfold r0 at hs2 ⊢; norm_num at hs2 ⊢; linarith
          rw [smoothStep_of_one_le hge, mul_one]
      _ ≤ (∫ s in ε..((3 / 4) * r0), g s) + ∫ s in ((3 / 4) * r0)..rad 0, g s := by
          exact le_add_of_nonneg_right (intervalIntegral.integral_nonneg hr0 (fun s _ => hg_nn s))
      _ = ∫ s in rad 1..rad 0, g s := by
          rw [hr1]
          exact intervalIntegral.integral_add_adjacent_intervals
            (hg_cont.intervalIntegrable _ _) (hg_cont.intervalIntegrable _ _)
  linarith

/-- Every `C¹` curve from `{‖y‖ = waistR}` to `{‖y‖² ≥ 9/16}` has `h`-length `≥ 2 / 5`. -/
private lemma outer_curve_length_lower {γ : ℝ → ℝ × ℝ}
    (hc1 : ContDiff ℝ 1 γ)
    (h0 : (γ 0).1 ^ 2 + (γ 0).2 ^ 2 = waistR ^ 2)
    (h1 : 9 / 16 ≤ (γ 1).1 ^ 2 + (γ 1).2 ^ 2) :
    (2 / 5 : ℝ) ≤ ∫ t in (0 : ℝ)..1, Real.sqrt (hQuad (γ t)
      (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t)) := by
  set η : ℝ → ℝ × ℝ := fun t => psiMap (γ t)
  have hη0 : (η 0).1 ^ 2 + (η 0).2 ^ 2 = rw ^ 2 := by
    dsimp [η]; rw [psiMap_norm_sq, h0, waistR_sq, areaH_areaG]
  have hη1 : 9 / 16 ≤ (η 1).1 ^ 2 + (η 1).2 ^ 2 := by
    dsimp [η]
    rw [psiMap_norm_sq]
    calc (9 / 16 : ℝ) = areaH (9 / 16) := (areaH_outer le_rfl).symm
      _ ≤ areaH ((γ 1).1 ^ 2 + (γ 1).2 ^ 2) := by
          by_contra hlt; push Not at hlt
          have := strictMono_areaG hlt
          rw [areaG_areaH, areaG_areaH] at this; linarith
  set ε : ℝ := 1 / 100
  set rad : ℝ → ℝ := fun t => Real.sqrt ((η t).1 ^ 2 + (η t).2 ^ 2 + ε ^ 2)
  have hγ1 : ContDiff ℝ 1 (fun τ => (γ τ).1) := contDiff_fst.comp hc1
  have hγ2 : ContDiff ℝ 1 (fun τ => (γ τ).2) := contDiff_snd.comp hc1
  have hderiv : ∀ t : ℝ, HasDerivAt (fun τ => (3 / 5 : ℝ) * rad τ)
      ((3 / 5 : ℝ) * (((η t).1 * (j11 (γ t) * deriv (fun τ => (γ τ).1) t +
          j12 (γ t) * deriv (fun τ => (γ τ).2) t) +
        (η t).2 * (j12 (γ t) * deriv (fun τ => (γ τ).1) t +
          j22 (γ t) * deriv (fun τ => (γ τ).2) t)) / rad t)) t := by
    intro t
    obtain ⟨hp1, hp2⟩ := curve_psi_deriv (hγ1.differentiable one_ne_zero t) (hγ2.differentiable one_ne_zero t)
    set q1 := j11 (γ t) * deriv (fun τ => (γ τ).1) t + j12 (γ t) * deriv (fun τ => (γ τ).2) t
    set q2 := j12 (γ t) * deriv (fun τ => (γ τ).1) t + j22 (γ t) * deriv (fun τ => (γ τ).2) t
    have hsum : HasDerivAt (fun τ => (η τ).1 ^ 2 + (η τ).2 ^ 2 + ε ^ 2)
        (2 * ((η t).1 * q1 + (η t).2 * q2)) t := by
      exact (((hp1.pow 2).add (hp2.pow 2)).add_const (ε ^ 2)).congr_deriv (by dsimp [η, q1, q2]; ring)
    have hne : (η t).1 ^ 2 + (η t).2 ^ 2 + ε ^ 2 ≠ 0 := ne_of_gt (by dsimp [ε]; positivity)
    have hrad : HasDerivAt rad (((η t).1 * q1 + (η t).2 * q2) / rad t) t := by
      convert hsum.sqrt hne using 1; dsimp [rad]; ring
    exact hrad.const_mul (3 / 5)
  have hdom : ∀ t : ℝ, deriv (fun τ => (3 / 5 : ℝ) * rad τ) t ≤
      Real.sqrt (hQuad (γ t) (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t)) := by
    intro t
    rw [(hderiv t).deriv]
    set q1 := j11 (γ t) * deriv (fun τ => (γ τ).1) t + j12 (γ t) * deriv (fun τ => (γ τ).2) t
    set q2 := j12 (γ t) * deriv (fun τ => (γ τ).1) t + j22 (γ t) * deriv (fun τ => (γ τ).2) t
    have hrpos : 0 < rad t := Real.sqrt_pos.2 (by dsimp [ε]; positivity)
    have hcs : ((η t).1 * q1 + (η t).2 * q2) / rad t ≤ Real.sqrt (q1 ^ 2 + q2 ^ 2) := by
      rw [div_le_iff₀ hrpos, mul_comm]
      have hsq : ((η t).1 * q1 + (η t).2 * q2) ^ 2 ≤
          ((η t).1 ^ 2 + (η t).2 ^ 2 + ε ^ 2) * (q1 ^ 2 + q2 ^ 2) := by
        nlinarith [sq_nonneg ((η t).1 * q2 - (η t).2 * q1), sq_nonneg (ε * q1), sq_nonneg (ε * q2)]
      have hrsq : rad t ^ 2 = (η t).1 ^ 2 + (η t).2 ^ 2 + ε ^ 2 :=
        Real.sq_sqrt (by dsimp [ε]; positivity)
      exact le_trans (le_abs_self _) (by
        rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (le_of_lt hrpos), ← Real.sqrt_mul (by positivity)]
        rw [mul_comm (q1 ^ 2 + q2 ^ 2)]
        exact Real.sqrt_le_sqrt (by rw [hrsq]; linarith [hsq]))
    have hfl : (3 / 5 : ℝ) ≤ Real.sqrt (confF ((η t).1 ^ 2 + (η t).2 ^ 2)) := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 5)]
      exact Real.sqrt_le_sqrt (by linarith [confF_lower ((η t).1 ^ 2 + (η t).2 ^ 2)])
    calc (3 / 5 : ℝ) * (((η t).1 * q1 + (η t).2 * q2) / rad t)
        ≤ (3 / 5 : ℝ) * Real.sqrt (q1 ^ 2 + q2 ^ 2) :=
          mul_le_mul_of_nonneg_left hcs (by norm_num)
      _ ≤ Real.sqrt (confF ((η t).1 ^ 2 + (η t).2 ^ 2)) * Real.sqrt (q1 ^ 2 + q2 ^ 2) :=
          mul_le_mul_of_nonneg_right hfl (Real.sqrt_nonneg _)
      _ = Real.sqrt (hQuad (γ t) (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t)) := by
          rw [← Real.sqrt_mul (le_of_lt (lt_of_lt_of_le (by norm_num) (confF_lower _))),
            hQuad_eq_pullback]
  have hcont_d1 : Continuous (fun τ => deriv (fun s => (γ s).1) τ) := hγ1.continuous_deriv le_rfl
  have hcont_d2 : Continuous (fun τ => deriv (fun s => (γ s).2) τ) := hγ2.continuous_deriv le_rfl
  have hint_lhs : IntervalIntegrable (fun t => deriv (fun τ => (3 / 5 : ℝ) * rad τ) t)
      MeasureTheory.volume 0 1 := by
    have hfun : (fun t => deriv (fun τ => (3 / 5 : ℝ) * rad τ) t) = fun t =>
        (3 / 5 : ℝ) * (((η t).1 * (j11 (γ t) * deriv (fun τ => (γ τ).1) t +
            j12 (γ t) * deriv (fun τ => (γ τ).2) t) +
          (η t).2 * (j12 (γ t) * deriv (fun τ => (γ τ).1) t +
            j22 (γ t) * deriv (fun τ => (γ τ).2) t)) / rad t) :=
      funext fun t => (hderiv t).deriv
    rw [hfun]
    have hv : Continuous (fun t => (γ t).1 ^ 2 + (γ t).2 ^ 2) :=
      (hγ1.continuous.pow 2).add (hγ2.continuous.pow 2)
    have hcont_η : Continuous η :=
      ((contDiff_radScale.continuous.comp hv).mul hγ1.continuous).prodMk
        ((contDiff_radScale.continuous.comp hv).mul hγ2.continuous)
    have hcont_rad : Continuous rad :=
      (((hcont_η.fst.pow 2).add (hcont_η.snd.pow 2)).add continuous_const).sqrt
    have hrad_ne : ∀ t, rad t ≠ 0 := fun t => ne_of_gt (Real.sqrt_pos.2 (by dsimp [ε]; positivity))
    have hdr : Continuous (deriv radScale) := contDiff_deriv_radScale.continuous
    have hcj11 : Continuous (fun t => j11 (γ t)) :=
      (contDiff_radScale.continuous.comp hv).add
        ((continuous_const.mul (hdr.comp hv)).mul (hγ1.continuous.pow 2))
    have hcj12 : Continuous (fun t => j12 (γ t)) :=
      ((continuous_const.mul (hdr.comp hv)).mul hγ1.continuous).mul hγ2.continuous
    have hcj22 : Continuous (fun t => j22 (γ t)) :=
      (contDiff_radScale.continuous.comp hv).add
        ((continuous_const.mul (hdr.comp hv)).mul (hγ2.continuous.pow 2))
    exact (continuous_const.mul (((hcont_η.fst.mul ((hcj11.mul hcont_d1).add
      (hcj12.mul hcont_d2))).add (hcont_η.snd.mul ((hcj12.mul hcont_d1).add
      (hcj22.mul hcont_d2)))).div hcont_rad hrad_ne)).intervalIntegrable _ _
  have hint_rhs : IntervalIntegrable (fun t => Real.sqrt (hQuad (γ t)
      (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t))) MeasureTheory.volume 0 1 := by
    unfold hQuad
    exact ((((contDiff_h11.continuous.comp hc1.continuous).mul (hcont_d1.pow 2)).add
      (((continuous_const.mul (contDiff_h12.continuous.comp hc1.continuous)).mul hcont_d1).mul
        hcont_d2)).add
      ((contDiff_h22.continuous.comp hc1.continuous).mul (hcont_d2.pow 2))).sqrt.intervalIntegrable
        _ _
  have hftc : (3 / 5 : ℝ) * rad 1 - (3 / 5 : ℝ) * rad 0 ≤ ∫ t in (0 : ℝ)..1,
      Real.sqrt (hQuad (γ t) (deriv (fun τ => (γ τ).1) t, deriv (fun τ => (γ τ).2) t)) := by
    rw [← intervalIntegral.integral_deriv_eq_sub (fun t _ => (hderiv t).differentiableAt) hint_lhs]
    exact intervalIntegral.integral_mono_on zero_le_one hint_lhs hint_rhs (fun t _ => hdom t)
  have hr1 : (3 / 4 : ℝ) ≤ rad 1 := by
    dsimp [rad]; rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
    exact Real.sqrt_le_sqrt (by dsimp [ε]; linarith)
  have hr0 : rad 0 ≤ 1 / 50 := by
    dsimp [rad]; rw [hη0, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 1 / 50)]
    exact Real.sqrt_le_sqrt (by unfold rw; dsimp [ε]; norm_num)
  linarith

/-! ### Part 2: Antipodal homotopy impossibility in `ℂ \ {0}` -/

private lemma exp_eq_exp_const_diff {X : Type*} [TopologicalSpace X] [PreconnectedSpace X]
    {f g : X → ℂ} (hf : Continuous f) (hg : Continuous g)
    (heq : ∀ x, Complex.exp (f x) = Complex.exp (g x)) (x y : X) :
    f x - g x = f y - g y := by
  have hk : ∀ z : X, ∃ n : ℤ, f z - g z = n * (2 * π * Complex.I) := by
    intro z
    obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 (heq z)
    exact ⟨n, sub_eq_iff_eq_add'.2 hn⟩
  set c : X → ℝ := fun z => (f z - g z).im / (2 * π)
  have hc_cont : Continuous c :=
    ((Complex.continuous_im.comp (hf.sub hg)).div_const (2 * π))
  have hc_int : ∀ z : X, ∃ n : ℤ, c z = n := by
    intro z
    obtain ⟨n, hn⟩ := hk z
    refine ⟨n, ?_⟩
    have him : (f z - g z).im = (n : ℝ) * (2 * π) := by
      rw [hn]; simp [mul_assoc]
    change (f z - g z).im / (2 * π) = n
    rw [him, mul_div_cancel_right₀ _ (by positivity)]
  have hc_eq : c x = c y := by
    by_contra hne
    obtain ⟨nx, hnx⟩ := hc_int x
    obtain ⟨ny, hny⟩ := hc_int y
    have hne' : nx ≠ ny := fun h => hne (by rw [hnx, hny, h])
    rcases lt_or_gt_of_ne hne' with hlt | hlt
    · have hmid : ((nx : ℝ) + 1 / 2) ∈ Set.Icc (c x) (c y) := by
        rw [hnx, hny]
        have : (nx : ℝ) + 1 ≤ ny := by exact_mod_cast hlt
        exact ⟨by linarith, by linarith⟩
      obtain ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ x)
        (Set.mem_univ y) hc_cont.continuousOn hmid
      obtain ⟨nz, hnz⟩ := hc_int z
      have h2 : (2 * nz : ℤ) = 2 * nx + 1 := by
        have : (2 * (nz : ℝ)) = 2 * (nx : ℝ) + 1 := by linarith
        exact_mod_cast this
      omega
    · have hmid : ((ny : ℝ) + 1 / 2) ∈ Set.Icc (c y) (c x) := by
        rw [hnx, hny]
        have : (ny : ℝ) + 1 ≤ nx := by exact_mod_cast hlt
        exact ⟨by linarith, by linarith⟩
      obtain ⟨z, _, hz⟩ := isPreconnected_univ.intermediate_value (Set.mem_univ y)
        (Set.mem_univ x) hc_cont.continuousOn hmid
      obtain ⟨nz, hnz⟩ := hc_int z
      have h2 : (2 * nz : ℤ) = 2 * ny + 1 := by
        have : (2 * (nz : ℝ)) = 2 * (ny : ℝ) + 1 := by linarith
        exact_mod_cast this
      omega
  obtain ⟨nx, hnx⟩ := hk x
  obtain ⟨ny, hny⟩ := hk y
  have hnx' : c x = nx := by
    change (f x - g x).im / (2 * π) = nx
    rw [hnx]; simp [mul_assoc, ne_of_gt Real.pi_pos]
  have hny' : c y = ny := by
    change (f y - g y).im / (2 * π) = ny
    rw [hny]; simp [mul_assoc, ne_of_gt Real.pi_pos]
  have heqn : (nx : ℝ) = (ny : ℝ) := by linarith
  have heqni : nx = ny := by exact_mod_cast heqn
  rw [hnx, hny, heqni]

private lemma exists_continuous_log_rect {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
    {H : ℝ × ℝ → ℂ} (hcont : ContinuousOn H (Set.Icc 0 a ×ˢ Set.Icc 0 b))
    (hne : ∀ p ∈ Set.Icc 0 a ×ˢ Set.Icc 0 b, H p ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, ContinuousOn L (Set.Icc 0 a ×ˢ Set.Icc 0 b) ∧
      ∀ p ∈ Set.Icc 0 a ×ˢ Set.Icc 0 b, Complex.exp (L p) = H p := by
  set Q := Set.Icc 0 a ×ˢ Set.Icc 0 b
  have hQ : IsCompact Q := isCompact_Icc.prod isCompact_Icc
  have h00 : ((0 : ℝ), (0 : ℝ)) ∈ Q := ⟨⟨le_rfl, le_of_lt ha⟩, ⟨le_rfl, le_of_lt hb⟩⟩
  obtain ⟨p₀, hp₀, hmin⟩ := hQ.exists_isMinOn ⟨(0, 0), h00⟩
    (continuous_norm.comp_continuousOn hcont)
  set m : ℝ := ‖H p₀‖
  have hm : 0 < m := norm_pos_iff.2 (hne p₀ hp₀)
  obtain ⟨δ, hδ, hunif⟩ := Metric.uniformContinuousOn_iff.1
    (hQ.uniformContinuousOn_of_continuous hcont) (m / 2) (half_pos hm)
  obtain ⟨N, hN⟩ := exists_nat_gt (max a b / δ)
  have hNpos : 0 < N := by
    have : 0 < max a b / δ := div_pos (lt_max_of_lt_left ha) hδ
    exact Nat.cast_pos.1 (lt_trans this hN)
  have hstep_a : a / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.2 hNpos)]
    have := (div_lt_iff₀ hδ).1 hN
    nlinarith [le_max_left a b]
  have hstep_b : b / N < δ := by
    rw [div_lt_iff₀ (Nat.cast_pos.2 hNpos)]
    have := (div_lt_iff₀ hδ).1 hN
    nlinarith [le_max_right a b]
  -- Local log increment on any small step: `Complex.log (H q / H p)` when `‖H q - H p‖ < m`
  have hlog_step : ∀ p q, p ∈ Q → q ∈ Q → dist p q < δ →
      (H q / H p) ∈ Complex.slitPlane ∧ Complex.exp (Complex.log (H q / H p)) = H q / H p := by
    intro p q hp hq hdist
    have hdiff : ‖H q - H p‖ < m / 2 := by simpa [dist_eq_norm] using hunif q hq p hp (by rwa [dist_comm])
    have hpm : m ≤ ‖H p‖ := hmin hp
    have hrat : ‖H q / H p - 1‖ < 1 / 2 := by
      have hpne : H p ≠ 0 := hne p hp
      have heq : H q / H p - 1 = (H q - H p) / H p := by field_simp
      rw [heq, norm_div, div_lt_iff₀ (lt_of_lt_of_le hm hpm)]
      linarith
    have hre : 0 < (H q / H p).re := by
      have h1 : |(H q / H p - 1).re| ≤ ‖H q / H p - 1‖ := Complex.abs_re_le_norm _
      simp only [Complex.sub_re, Complex.one_re] at h1
      have h2 := lt_of_le_of_lt h1 hrat
      rw [abs_lt] at h2
      linarith
    exact ⟨Or.inl hre, Complex.exp_log (div_ne_zero (hne q hq) (hne p hp))⟩
  -- Telescoping continuous log along piecewise-horizontal-then-vertical segments of length `< δ`!
  set L : ℝ × ℝ → ℂ := fun p =>
    Complex.log (H (0, 0)) +
      (∑ j ∈ Finset.range N,
        Complex.log (H (((j + 1 : ℝ) / N) * p.1, 0) / H (((j : ℝ) / N) * p.1, 0))) +
      (∑ j ∈ Finset.range N,
        Complex.log (H (p.1, ((j + 1 : ℝ) / N) * p.2) / H (p.1, ((j : ℝ) / N) * p.2)))
  have hmem_h : ∀ p ∈ Q, ∀ k : ℕ, k ≤ N → (((k : ℝ) / N) * p.1, (0 : ℝ)) ∈ Q := by
    intro p hp k hk
    have hfrac : 0 ≤ (k : ℝ) / N ∧ (k : ℝ) / N ≤ 1 :=
      ⟨by positivity, (div_le_one (Nat.cast_pos.2 hNpos)).2 (by exact_mod_cast hk)⟩
    exact ⟨⟨mul_nonneg hfrac.1 hp.1.1,
      le_trans (mul_le_of_le_one_left hp.1.1 hfrac.2) hp.1.2⟩, ⟨le_rfl, le_of_lt hb⟩⟩
  have hmem_v : ∀ p ∈ Q, ∀ k : ℕ, k ≤ N → (p.1, ((k : ℝ) / N) * p.2) ∈ Q := by
    intro p hp k hk
    have hfrac : 0 ≤ (k : ℝ) / N ∧ (k : ℝ) / N ≤ 1 :=
      ⟨by positivity, (div_le_one (Nat.cast_pos.2 hNpos)).2 (by exact_mod_cast hk)⟩
    exact ⟨hp.1, ⟨mul_nonneg hfrac.1 hp.2.1,
      le_trans (mul_le_of_le_one_left hp.2.1 hfrac.2) hp.2.2⟩⟩
  have hdist_h : ∀ p ∈ Q, ∀ j < N,
      dist (((j : ℝ) / N) * p.1, (0 : ℝ)) ((((j : ℝ) + 1) / N) * p.1, (0 : ℝ)) < δ := by
    intro p hp j _
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq]
    have hsub : |((j : ℝ) / N) * p.1 - (((j : ℝ) + 1) / N) * p.1| = p.1 / N := by
      have : ((j : ℝ) / N) * p.1 - (((j : ℝ) + 1) / N) * p.1 = -(p.1 / N) := by ring
      rw [this, abs_neg, abs_of_nonneg (div_nonneg hp.1.1 (Nat.cast_nonneg N))]
    rw [hsub, max_eq_left (div_nonneg hp.1.1 (Nat.cast_nonneg N))]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hp.1.2 (Nat.cast_nonneg N)) hstep_a
  have hdist_v : ∀ p ∈ Q, ∀ j < N,
      dist (p.1, ((j : ℝ) / N) * p.2) (p.1, (((j : ℝ) + 1) / N) * p.2) < δ := by
    intro p hp j _
    rw [Prod.dist_eq]
    simp only [dist_self, Real.dist_eq]
    have hsub : |((j : ℝ) / N) * p.2 - (((j : ℝ) + 1) / N) * p.2| = p.2 / N := by
      have : ((j : ℝ) / N) * p.2 - (((j : ℝ) + 1) / N) * p.2 = -(p.2 / N) := by ring
      rw [this, abs_neg, abs_of_nonneg (div_nonneg hp.2.1 (Nat.cast_nonneg N))]
    rw [hsub, max_eq_right (div_nonneg hp.2.1 (Nat.cast_nonneg N))]
    exact lt_of_le_of_lt (div_le_div_of_nonneg_right hp.2.2 (Nat.cast_nonneg N)) hstep_b
  refine ⟨L, ?_, ?_⟩
  · refine (continuousOn_const.add ?_).add ?_
    · refine continuousOn_finsetSum _ (fun j hj => ?_)
      have hjN : j < N := Finset.mem_range.1 hj
      have hc1 : ContinuousOn (fun p : ℝ × ℝ => H ((((j : ℝ) + 1) / N) * p.1, 0)) Q :=
        hcont.comp ((continuous_const.mul continuous_fst).prodMk continuous_const).continuousOn
          (fun p hp => by simpa [Nat.cast_add] using hmem_h p hp (j + 1) hjN)
      have hc0 : ContinuousOn (fun p : ℝ × ℝ => H (((j : ℝ) / N) * p.1, 0)) Q :=
        hcont.comp ((continuous_const.mul continuous_fst).prodMk continuous_const).continuousOn
          (fun p hp => hmem_h p hp j (le_of_lt hjN))
      have hq : ContinuousOn (fun p : ℝ × ℝ =>
          H ((((j : ℝ) + 1) / N) * p.1, 0) / H (((j : ℝ) / N) * p.1, 0)) Q :=
        hc1.div hc0 (fun p hp => hne _ (hmem_h p hp j (le_of_lt hjN)))
      intro p hp
      have hslit := (hlog_step _ _ (hmem_h p hp j (le_of_lt hjN))
        (by simpa [Nat.cast_add] using hmem_h p hp (j + 1) hjN) (hdist_h p hp j hjN)).1
      exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℝ × ℝ => _) (g := Complex.log)
        (Complex.hasDerivAt_log hslit).continuousAt (hq p hp)
    · refine continuousOn_finsetSum _ (fun j hj => ?_)
      have hjN : j < N := Finset.mem_range.1 hj
      have hc1 : ContinuousOn (fun p : ℝ × ℝ => H (p.1, (((j : ℝ) + 1) / N) * p.2)) Q :=
        hcont.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
          (fun p hp => by simpa [Nat.cast_add] using hmem_v p hp (j + 1) hjN)
      have hc0 : ContinuousOn (fun p : ℝ × ℝ => H (p.1, ((j : ℝ) / N) * p.2)) Q :=
        hcont.comp (continuous_fst.prodMk (continuous_const.mul continuous_snd)).continuousOn
          (fun p hp => hmem_v p hp j (le_of_lt hjN))
      have hq : ContinuousOn (fun p : ℝ × ℝ =>
          H (p.1, (((j : ℝ) + 1) / N) * p.2) / H (p.1, ((j : ℝ) / N) * p.2)) Q :=
        hc1.div hc0 (fun p hp => hne _ (hmem_v p hp j (le_of_lt hjN)))
      intro p hp
      have hslit := (hlog_step _ _ (hmem_v p hp j (le_of_lt hjN))
        (by simpa [Nat.cast_add] using hmem_v p hp (j + 1) hjN) (hdist_v p hp j hjN)).1
      exact ContinuousAt.comp_continuousWithinAt (f := fun p : ℝ × ℝ => _) (g := Complex.log)
        (Complex.hasDerivAt_log hslit).continuousAt (hq p hp)
  · intro p hp
    have htel_h : ∀ k ≤ N,
        Complex.exp (∑ j ∈ Finset.range k,
          Complex.log (H ((((j : ℝ) + 1) / N) * p.1, 0) / H (((j : ℝ) / N) * p.1, 0))) =
        H (((k : ℝ) / N) * p.1, 0) / H (0, 0) := by
      intro k hk
      induction k with
      | zero => simp [div_self (hne (0, 0) h00)]
      | succ m ih =>
        rw [Finset.sum_range_succ, Complex.exp_add, ih (le_of_lt hk),
          (hlog_step _ _ (hmem_h p hp m (le_of_lt hk))
            (by simpa [Nat.cast_add] using hmem_h p hp (m + 1) hk) (hdist_h p hp m hk)).2]
        have hmne : H (((m : ℝ) / N) * p.1, 0) ≠ 0 := hne _ (hmem_h p hp m (le_of_lt hk))
        simp only [Nat.cast_add, Nat.cast_one]
        rw [div_mul_div_cancel₀' hmne]
    have htel_v : ∀ k ≤ N,
        Complex.exp (∑ j ∈ Finset.range k,
          Complex.log (H (p.1, (((j : ℝ) + 1) / N) * p.2) / H (p.1, ((j : ℝ) / N) * p.2))) =
        H (p.1, ((k : ℝ) / N) * p.2) / H (p.1, 0) := by
      intro k hk
      induction k with
      | zero => simp [div_self (hne (p.1, 0) ⟨hp.1, le_rfl, le_of_lt hb⟩)]
      | succ m ih =>
        rw [Finset.sum_range_succ, Complex.exp_add, ih (le_of_lt hk),
          (hlog_step _ _ (hmem_v p hp m (le_of_lt hk))
            (by simpa [Nat.cast_add] using hmem_v p hp (m + 1) hk) (hdist_v p hp m hk)).2]
        have hmne : H (p.1, ((m : ℝ) / N) * p.2) ≠ 0 := hne _ (hmem_v p hp m (le_of_lt hk))
        simp only [Nat.cast_add, Nat.cast_one]
        rw [div_mul_div_cancel₀' hmne]
    dsimp [L]
    have hNne : (N : ℝ) ≠ 0 := ne_of_gt (Nat.cast_pos.2 hNpos)
    have hh := htel_h N le_rfl
    have hv := htel_v N le_rfl
    simp only [div_self hNne, one_mul] at hh hv
    rw [Complex.exp_add, Complex.exp_add, Complex.exp_log (hne (0, 0) h00), hh, hv]
    have h0ne := hne (0, 0) h00
    have hp0ne := hne (p.1, 0) ⟨hp.1, le_rfl, le_of_lt hb⟩
    field_simp

/-- No continuous homotopy `H : [0, π] × [0, 1] → ℂ \ {0}` can connect `R e^{is}` to `-R e^{is}`
with `H(π, u) = H(0, 1 - u)`. -/
private lemma no_antipodal_punctured_homotopy {R : ℝ} (hR : 0 < R) {H : ℝ × ℝ → ℂ}
    (hcont : ContinuousOn H (Set.Icc 0 π ×ˢ Set.Icc 0 1))
    (hne : ∀ p ∈ Set.Icc 0 π ×ˢ Set.Icc 0 1, H p ≠ 0)
    (hbot : ∀ s ∈ Set.Icc (0 : ℝ) π, H (s, 0) = (R : ℂ) * Complex.exp ((s : ℂ) * Complex.I))
    (htop : ∀ s ∈ Set.Icc (0 : ℝ) π, H (s, 1) = -((R : ℂ) * Complex.exp ((s : ℂ) * Complex.I)))
    (hsym : ∀ u ∈ Set.Icc (0 : ℝ) 1, H (π, u) = H (0, 1 - u)) : False := by
  obtain ⟨L, hLcont, hLexp⟩ := exists_continuous_log_rect Real.pi_pos zero_lt_one hcont hne
  have : PreconnectedSpace (Set.Icc (0 : ℝ) π) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have : PreconnectedSpace (Set.Icc (0 : ℝ) 1) :=
    Subtype.preconnectedSpace isPreconnected_Icc
  have hpi_nn : (0 : ℝ) ≤ π := le_of_lt Real.pi_pos
  -- Bottom edge: L(π, 0) - L(0, 0) = i π
  have h1 : L (π, 0) - L (0, 0) = (π : ℂ) * Complex.I := by
    have heq := exp_eq_exp_const_diff
      (f := fun s : Set.Icc (0 : ℝ) π => L (s.1, 0))
      (g := fun s : Set.Icc (0 : ℝ) π => (Real.log R : ℂ) + (s.1 : ℂ) * Complex.I)
      (hLcont.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun s => ⟨s.2, le_rfl, zero_le_one⟩))
      (continuous_const.add ((Complex.continuous_ofReal.comp continuous_subtype_val).mul
        continuous_const))
      (fun s => by
        rw [hLexp (s.1, 0) ⟨s.2, le_rfl, zero_le_one⟩, hbot s.1 s.2, Complex.exp_add,
          ← Complex.ofReal_exp, Real.exp_log hR])
      ⟨π, hpi_nn, le_rfl⟩ ⟨0, le_rfl, hpi_nn⟩
    dsimp at heq
    have : L (π, 0) - L (0, 0) =
        (L (π, 0) - ((Real.log R : ℂ) + (π : ℂ) * Complex.I)) -
        (L (0, 0) - ((Real.log R : ℂ) + (0 : ℂ) * Complex.I)) + (π : ℂ) * Complex.I := by ring
    rw [this, heq]; ring
  -- Top edge: L(π, 1) - L(0, 1) = i π
  have h2 : L (π, 1) - L (0, 1) = (π : ℂ) * Complex.I := by
    have heq := exp_eq_exp_const_diff
      (f := fun s : Set.Icc (0 : ℝ) π => L (s.1, 1))
      (g := fun s : Set.Icc (0 : ℝ) π => (Real.log R : ℂ) + ((s.1 : ℂ) + π) * Complex.I)
      (hLcont.comp_continuous (continuous_subtype_val.prodMk continuous_const)
        (fun s => ⟨s.2, zero_le_one, le_rfl⟩))
      (continuous_const.add (((Complex.continuous_ofReal.comp continuous_subtype_val).add
        continuous_const).mul continuous_const))
      (fun s => by
        rw [hLexp (s.1, 1) ⟨s.2, zero_le_one, le_rfl⟩, htop s.1 s.2, Complex.exp_add,
          ← Complex.ofReal_exp, Real.exp_log hR, add_mul, Complex.exp_add,
          Complex.exp_pi_mul_I]
        ring)
      ⟨π, hpi_nn, le_rfl⟩ ⟨0, le_rfl, hpi_nn⟩
    dsimp at heq
    have : L (π, 1) - L (0, 1) =
        (L (π, 1) - ((Real.log R : ℂ) + ((π : ℂ) + π) * Complex.I)) -
        (L (0, 1) - ((Real.log R : ℂ) + ((0 : ℂ) + π) * Complex.I)) + (π : ℂ) * Complex.I := by
      ring
    rw [this, heq]; ring
  -- Vertical symmetry: L(π, 1) - L(π, 0) = -(L(0, 1) - L(0, 0))
  have h3 : L (π, 1) - L (π, 0) = -(L (0, 1) - L (0, 0)) := by
    have heq := exp_eq_exp_const_diff
      (f := fun u : Set.Icc (0 : ℝ) 1 => L (π, u.1))
      (g := fun u : Set.Icc (0 : ℝ) 1 => L (0, 1 - u.1))
      (hLcont.comp_continuous (continuous_const.prodMk continuous_subtype_val)
        (fun u => ⟨⟨hpi_nn, le_rfl⟩, u.2⟩))
      (hLcont.comp_continuous
        (continuous_const.prodMk (continuous_const.sub continuous_subtype_val))
        (fun u => ⟨⟨le_rfl, hpi_nn⟩, by linarith [u.2.2], by linarith [u.2.1]⟩))
      (fun u => by
        rw [hLexp (π, u.1) ⟨⟨hpi_nn, le_rfl⟩, u.2⟩,
          hLexp (0, 1 - u.1) ⟨⟨le_rfl, hpi_nn⟩, by linarith [u.2.2], by linarith [u.2.1]⟩,
          hsym u.1 u.2])
      ⟨1, zero_le_one, le_rfl⟩ ⟨0, le_rfl, zero_le_one⟩
    dsimp at heq
    norm_num at heq
    have : L (π, 1) - L (π, 0) + (L (0, 1) - L (0, 0)) =
        (L (π, 1) - L (0, 0)) - (L (π, 0) - L (0, 1)) := by ring
    have hz : L (π, 1) - L (π, 0) + (L (0, 1) - L (0, 0)) = 0 := by rw [this, heq, sub_self]
    exact eq_neg_of_add_eq_zero_left hz
  have hsame : L (0, 1) = L (0, 0) := by
    have htwo : (2 : ℂ) * (L (0, 1) - L (0, 0)) = 0 := by
      have hsum : (L (π, 1) - L (π, 0)) + (L (0, 1) - L (0, 0)) = 0 := by rw [h3]; ring
      have hdiff : (L (π, 1) - L (0, 1)) - (L (π, 0) - L (0, 0)) = 0 := by rw [h1, h2, sub_self]
      calc (2 : ℂ) * (L (0, 1) - L (0, 0))
          = ((L (π, 1) - L (π, 0)) + (L (0, 1) - L (0, 0))) -
              ((L (π, 1) - L (0, 1)) - (L (π, 0) - L (0, 0))) := by ring
        _ = 0 := by rw [hsum, hdiff, sub_self]
    exact sub_eq_zero.1 ((mul_eq_zero.1 htwo).resolve_left two_ne_zero)
  have hexp_eq : H (0, 1) = H (0, 0) := by
    rw [← hLexp (0, 1) ⟨⟨le_rfl, hpi_nn⟩, zero_le_one, le_rfl⟩,
      ← hLexp (0, 0) ⟨⟨le_rfl, hpi_nn⟩, le_rfl, zero_le_one⟩, hsame]
  rw [hbot 0 ⟨le_rfl, hpi_nn⟩, htop 0 ⟨le_rfl, hpi_nn⟩] at hexp_eq
  simp only [Complex.ofReal_zero, zero_mul, Complex.exp_zero, mul_one] at hexp_eq
  have hreal : -R = R := Complex.ofReal_injective (by simpa using hexp_eq)
  linarith

/-- Smooth Riemannian metric in flat `ℝ²` coordinates. -/
private structure FlatMetric where
  g11 : ℝ × ℝ → ℝ
  g12 : ℝ × ℝ → ℝ
  g22 : ℝ × ℝ → ℝ
  smooth11 : ContDiff ℝ ∞ g11
  smooth12 : ContDiff ℝ ∞ g12
  smooth22 : ContDiff ℝ ∞ g22
  pos_def : ∀ x u : ℝ × ℝ, u ≠ (0, 0) →
    0 < g11 x * u.1 ^ 2 + 2 * g12 x * u.1 * u.2 + g22 x * u.2 ^ 2

private noncomputable def fBilin (G : FlatMetric) (x u v : ℝ × ℝ) : ℝ :=
  G.g11 x * u.1 * v.1 + G.g12 x * (u.1 * v.2 + u.2 * v.1) + G.g22 x * u.2 * v.2

private noncomputable def fQuad (G : FlatMetric) (x u : ℝ × ℝ) : ℝ :=
  fBilin G x u u

private lemma fQuad_eq (G : FlatMetric) (x u : ℝ × ℝ) :
    fQuad G x u = G.g11 x * u.1 ^ 2 + 2 * G.g12 x * u.1 * u.2 + G.g22 x * u.2 ^ 2 := by
  unfold fQuad fBilin; ring

private lemma continuous_fQuad_snd (G : FlatMetric) (x₀ : ℝ × ℝ) :
    Continuous (fun u : ℝ × ℝ => fQuad G x₀ u) :=
  ((((continuous_const.mul continuous_fst).mul continuous_fst).add
    (continuous_const.mul ((continuous_fst.mul continuous_snd).add
      (continuous_snd.mul continuous_fst)))).add
    ((continuous_const.mul continuous_snd).mul continuous_snd))

private lemma fQuad_nonneg (G : FlatMetric) (x u : ℝ × ℝ) : 0 ≤ fQuad G x u := by
  by_cases hu : u = (0, 0)
  · rw [hu, fQuad_eq]; norm_num
  · rw [fQuad_eq]; exact le_of_lt (G.pos_def x u hu)

private lemma fBilin_symm (G : FlatMetric) (x u v : ℝ × ℝ) :
    fBilin G x u v = fBilin G x v u := by
  unfold fBilin; ring

private lemma fBilin_cauchy_schwarz (G : FlatMetric) (x u v : ℝ × ℝ) :
    fBilin G x u v ^ 2 ≤ fQuad G x u * fQuad G x v := by
  by_cases hv : v = (0, 0)
  · subst hv; unfold fQuad fBilin; norm_num
  · have hvp : 0 < fQuad G x v := by rw [fQuad_eq]; exact G.pos_def x v hv
    set t : ℝ := -fBilin G x u v / fQuad G x v
    have hnn : 0 ≤ fQuad G x (u.1 + t * v.1, u.2 + t * v.2) := fQuad_nonneg G x _
    have hexp : fQuad G x (u.1 + t * v.1, u.2 + t * v.2) =
        fQuad G x u + 2 * t * fBilin G x u v + t ^ 2 * fQuad G x v := by
      unfold fQuad fBilin; ring
    rw [hexp] at hnn
    have hmul : 0 ≤ fQuad G x v * (fQuad G x u + 2 * t * fBilin G x u v + t ^ 2 * fQuad G x v) :=
      mul_nonneg (le_of_lt hvp) hnn
    have hsimp : fQuad G x v * (fQuad G x u + 2 * t * fBilin G x u v + t ^ 2 * fQuad G x v) =
        fQuad G x u * fQuad G x v - fBilin G x u v ^ 2 := by
      have hne : fQuad G x v ≠ 0 := ne_of_gt hvp
      dsimp [t]; field_simp; ring
    linarith

private lemma fMetric_det_pos (G : FlatMetric) (x : ℝ × ℝ) :
    0 < G.g11 x * G.g22 x - G.g12 x ^ 2 := by
  have h11 : 0 < G.g11 x := by simpa using G.pos_def x (1, 0) (by simp)
  have hq := G.pos_def x (-G.g12 x, G.g11 x) (by
    intro h; have : G.g11 x = 0 := congrArg Prod.snd h; linarith)
  have hid : G.g11 x * (-G.g12 x) ^ 2 + 2 * G.g12 x * (-G.g12 x) * G.g11 x +
      G.g22 x * (G.g11 x) ^ 2 = G.g11 x * (G.g11 x * G.g22 x - G.g12 x ^ 2) := by ring
  rw [hid] at hq
  nlinarith

private noncomputable def pderiv1 (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun s : ℝ => f (s, x.2)) x.1

private noncomputable def pderiv2 (f : ℝ × ℝ → ℝ) (x : ℝ × ℝ) : ℝ :=
  deriv (fun s : ℝ => f (x.1, s)) x.2

private lemma hd_prod {E₁ E₂ : Type*} [NormedAddCommGroup E₁] [NormedSpace ℝ E₁]
    [NormedAddCommGroup E₂] [NormedSpace ℝ E₂] {f : ℝ → E₁} {g : ℝ → E₂} {a : E₁} {b : E₂}
    {t : ℝ} (hf : HasDerivAt f a t) (hg : HasDerivAt g b t) :
    HasDerivAt (fun s => (f s, g s)) (a, b) t := by
  rw [hasDerivAt_iff_hasFDerivAt] at hf hg ⊢
  exact (hf.prodMk hg).congr_fderiv (by ext <;> simp)

private lemma contDiff_pderiv1 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pderiv1 f) := by
  have heq : pderiv1 f = fun x => fderiv ℝ f x (1, 0) := by
    ext x
    have hd : HasDerivAt (fun s : ℝ => f (s, x.2)) (fderiv ℝ f x (1, 0)) x.1 := by
      have h1 : HasFDerivAt f (fderiv ℝ f x) (x.1, x.2) :=
        (hf.differentiable (by simp) x).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (s, x.2)) (1, 0) x.1 :=
        hd_prod (hasDerivAt_id x.1) (hasDerivAt_const x.1 x.2)
      exact h1.comp_hasDerivAt x.1 h2
    exact hd.deriv
  rw [heq]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma contDiff_pderiv2 {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (pderiv2 f) := by
  have heq : pderiv2 f = fun x => fderiv ℝ f x (0, 1) := by
    ext x
    have hd : HasDerivAt (fun s : ℝ => f (x.1, s)) (fderiv ℝ f x (0, 1)) x.2 := by
      have h1 : HasFDerivAt f (fderiv ℝ f x) (x.1, x.2) :=
        (hf.differentiable (by simp) x).hasFDerivAt
      have h2 : HasDerivAt (fun s : ℝ => (x.1, s)) (0, 1) x.2 :=
        hd_prod (hasDerivAt_const x.2 x.1) (hasDerivAt_id x.2)
      exact h1.comp_hasDerivAt x.2 h2
    exact hd.deriv
  rw [heq]
  exact (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiff_const

private lemma hasDerivAt_comp_pair {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {c : ℝ → ℝ × ℝ} {t : ℝ} {v : ℝ × ℝ}
    (hc1 : HasDerivAt (fun τ => (c τ).1) v.1 t)
    (hc2 : HasDerivAt (fun τ => (c τ).2) v.2 t) :
    HasDerivAt (fun τ => f (c τ)) (pderiv1 f (c t) * v.1 + pderiv2 f (c t) * v.2) t := by
  have hfd : HasFDerivAt f (fderiv ℝ f (c t)) (c t) :=
    (hf.differentiable (by simp) (c t)).hasFDerivAt
  have hp1 : pderiv1 f (c t) = fderiv ℝ f (c t) (1, 0) :=
    ((hfd.comp_hasDerivAt (c t).1
      (hd_prod (hasDerivAt_id (c t).1) (hasDerivAt_const (c t).1 (c t).2)))).deriv
  have hp2 : pderiv2 f (c t) = fderiv ℝ f (c t) (0, 1) :=
    ((hfd.comp_hasDerivAt (c t).2
      (hd_prod (hasDerivAt_const (c t).2 (c t).1) (hasDerivAt_id (c t).2)))).deriv
  have hdecomp : v = v.1 • ((1 : ℝ), (0 : ℝ)) + v.2 • ((0 : ℝ), (1 : ℝ)) := by
    ext <;> simp
  have hval : fderiv ℝ f (c t) v = pderiv1 f (c t) * v.1 + pderiv2 f (c t) * v.2 := by
    conv_lhs => rw [hdecomp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hp1, hp2]
    ring
  rw [← hval]
  exact hfd.comp_hasDerivAt t (hd_prod hc1 hc2)

private noncomputable def cvel (c : ℝ → ℝ × ℝ) (t : ℝ) : ℝ × ℝ :=
  (deriv (fun τ => (c τ).1) t, deriv (fun τ => (c τ).2) t)

private noncomputable def mom1 (G : FlatMetric) (c : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  G.g11 (c t) * (cvel c t).1 + G.g12 (c t) * (cvel c t).2

private noncomputable def mom2 (G : FlatMetric) (c : ℝ → ℝ × ℝ) (t : ℝ) : ℝ :=
  G.g12 (c t) * (cvel c t).1 + G.g22 (c t) * (cvel c t).2

private noncomputable def qforce1 (G : FlatMetric) (x v : ℝ × ℝ) : ℝ :=
  pderiv1 G.g11 x * v.1 ^ 2 + 2 * pderiv1 G.g12 x * v.1 * v.2 + pderiv1 G.g22 x * v.2 ^ 2

private noncomputable def qforce2 (G : FlatMetric) (x v : ℝ × ℝ) : ℝ :=
  pderiv2 G.g11 x * v.1 ^ 2 + 2 * pderiv2 G.g12 x * v.1 * v.2 + pderiv2 G.g22 x * v.2 ^ 2

private lemma schwarz_pderiv {f : ℝ × ℝ → ℝ} (hf : ContDiff ℝ ∞ f) (t : ℝ) :
    pderiv1 (pderiv2 f) (0, t) = deriv (fun τ => pderiv1 f (0, τ)) t := by
  have hsym : IsSymmSndFDerivAt ℝ f (0, t) :=
    ContDiffAt.isSymmSndFDerivAt (n := (2 : ℕ)) ((hf.of_le (WithTop.coe_le_coe.2 (le_top : (2 : ℕ∞) ≤ ⊤))).contDiffAt) (by simp)
  have hfd := ((hf.fderiv_right (m := ∞) (by simp)).differentiable (by simp) (0, t)).hasFDerivAt
  have heq2 : pderiv2 f = fun p => fderiv ℝ f p (0, 1) := funext fun p =>
    ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.2
      (hd_prod (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv
  have heq1 : pderiv1 f = fun p => fderiv ℝ f p (1, 0) := funext fun p =>
    ((hf.differentiable (by simp) p).hasFDerivAt.comp_hasDerivAt p.1
      (hd_prod (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv
  have h1 : pderiv1 (pderiv2 f) (0, t) = fderiv ℝ (pderiv2 f) (0, t) (1, 0) := by
    exact (((contDiff_pderiv2 hf).differentiable (by simp) (0, t)).hasFDerivAt.comp_hasDerivAt 0
      (hd_prod (hasDerivAt_id (0 : ℝ)) (hasDerivAt_const (0 : ℝ) t))).deriv
  have h2 : deriv (fun τ => pderiv1 f (0, τ)) t = fderiv ℝ (pderiv1 f) (0, t) (0, 1) :=
    (((contDiff_pderiv1 hf).differentiable (by simp) (0, t)).hasFDerivAt.comp_hasDerivAt t
      (hd_prod (hasDerivAt_const t (0 : ℝ)) (hasDerivAt_id t))).deriv
  have hc1 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (1, 0))
    (hfd.clm_apply (hasFDerivAt_const ((0 : ℝ), (1 : ℝ)) (0, t))).fderiv
  have hc2 := congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ => L (0, 1))
    (hfd.clm_apply (hasFDerivAt_const ((1 : ℝ), (0 : ℝ)) (0, t))).fderiv
  simp only [ContinuousLinearMap.comp_zero, zero_add, ContinuousLinearMap.flip_apply] at hc1 hc2
  change pderiv1 (pderiv2 f) (0, t) = _ at h1
  change deriv (fun τ => pderiv1 f (0, τ)) t = _ at h2
  rw [h1, h2, heq2, heq1, hc1, hc2]
  exact hsym.eq (1, 0) (0, 1)

private lemma hasDerivAt_fst_of {g : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ} (h : HasDerivAt g w t) :
    deriv (fun τ => (g τ).1) t = w.1 :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h).deriv

private lemma hasDerivAt_snd_of {g : ℝ → ℝ × ℝ} {w : ℝ × ℝ} {t : ℝ} (h : HasDerivAt g w t) :
    deriv (fun τ => (g τ).2) t = w.2 :=
  ((ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.comp_hasDerivAt t h).deriv

private lemma leibniz_unit {F F' : ℝ → ℝ → ℝ}
    (hF : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2))
    (hF' : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F' p.1 p.2))
    (hd : ∀ s t : ℝ, HasDerivAt (fun r => F r t) (F' s t) s) :
    HasDerivAt (fun s => ∫ t in (0 : ℝ)..1, F s t) (∫ t in (0 : ℝ)..1, F' 0 t) 0 := by
  have hK : IsCompact (Set.Icc (-1 : ℝ) 1 ×ˢ Set.Icc (0 : ℝ) 1) :=
    isCompact_Icc.prod isCompact_Icc
  obtain ⟨p₀, _, hp₀⟩ := hK.exists_isMaxOn
    ⟨(0, 0), ⟨by norm_num, by norm_num⟩, ⟨le_rfl, zero_le_one⟩⟩
    (continuous_norm.comp hF'.continuous).continuousOn
  refine (intervalIntegral.hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := F) (F' := F') (bound := fun _ => ‖F' p₀.1 p₀.2‖)
    (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) ?_ ?_ ?_ ?_
    intervalIntegrable_const ?_).2
  · exact Filter.Eventually.of_forall fun s =>
      (hF.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · exact (hF.continuous.comp (continuous_const.prodMk continuous_id)).intervalIntegrable 0 1
  · exact (hF'.continuous.comp (continuous_const.prodMk continuous_id)).aestronglyMeasurable
  · refine Filter.Eventually.of_forall fun t ht s hs => ?_
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_lt] at hs
    rw [Set.uIoc_of_le zero_le_one] at ht
    exact hp₀ (show (s, t) ∈ _ from ⟨⟨le_of_lt hs.1, le_of_lt hs.2⟩, le_of_lt ht.1, ht.2⟩)
  · exact Filter.Eventually.of_forall fun t _ s _ => hd s t

/-- First variation of energy on `[0, 1]` for any smooth 1-parameter family `C : ℝ × ℝ → ℝ × ℝ`
(with possibly moving endpoints!). -/
private lemma energy_first_variation (G : FlatMetric) {C : ℝ × ℝ → ℝ × ℝ}
    (hC : ContDiff ℝ ∞ C) :
    let c : ℝ → ℝ × ℝ := fun t => C (0, t)
    let η : ℝ → ℝ × ℝ := fun t =>
      (deriv (fun s => (C (s, t)).1) 0, deriv (fun s => (C (s, t)).2) 0)
    HasDerivAt (fun s : ℝ => ∫ t in (0 : ℝ)..1,
        fQuad G (C (s, t)) (cvel (fun τ => C (s, τ)) t))
      (2 * fBilin G (c 1) (cvel c 1) (η 1) - 2 * fBilin G (c 0) (cvel c 0) (η 0) +
        ∫ t in (0 : ℝ)..1,
          ((qforce1 G (c t) (cvel c t) - 2 * deriv (mom1 G c) t) * (η t).1 +
           (qforce2 G (c t) (cvel c t) - 2 * deriv (mom2 G c) t) * (η t).2)) 0 := by
  intro c η
  set C1 : ℝ × ℝ → ℝ := fun p => (C p).1
  set C2 : ℝ × ℝ → ℝ := fun p => (C p).2
  have hC1 : ContDiff ℝ ∞ C1 := contDiff_fst.comp hC
  have hC2 : ContDiff ℝ ∞ C2 := contDiff_snd.comp hC
  set Vt1 : ℝ × ℝ → ℝ := pderiv2 C1
  set Vt2 : ℝ × ℝ → ℝ := pderiv2 C2
  have hVt1 : ContDiff ℝ ∞ Vt1 := contDiff_pderiv2 hC1
  have hVt2 : ContDiff ℝ ∞ Vt2 := contDiff_pderiv2 hC2
  set F : ℝ → ℝ → ℝ := fun s t => fQuad G (C (s, t)) (Vt1 (s, t), Vt2 (s, t))
  set F' : ℝ → ℝ → ℝ := fun s t =>
    qforce1 G (C (s, t)) (Vt1 (s, t), Vt2 (s, t)) * pderiv1 C1 (s, t) +
    qforce2 G (C (s, t)) (Vt1 (s, t), Vt2 (s, t)) * pderiv1 C2 (s, t) +
    2 * (G.g11 (C (s, t)) * Vt1 (s, t) + G.g12 (C (s, t)) * Vt2 (s, t)) * pderiv1 Vt1 (s, t) +
    2 * (G.g12 (C (s, t)) * Vt1 (s, t) + G.g22 (C (s, t)) * Vt2 (s, t)) * pderiv1 Vt2 (s, t)
  have hF_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F p.1 p.2) := by
    show ContDiff ℝ ∞ (fun p : ℝ × ℝ =>
      G.g11 (C p) * Vt1 p * Vt1 p + G.g12 (C p) * (Vt1 p * Vt2 p + Vt2 p * Vt1 p) +
      G.g22 (C p) * Vt2 p * Vt2 p)
    exact ((((G.smooth11.comp hC).mul hVt1).mul hVt1).add
      ((G.smooth12.comp hC).mul ((hVt1.mul hVt2).add (hVt2.mul hVt1)))).add
      (((G.smooth22.comp hC).mul hVt2).mul hVt2)
  have hF'_smooth : ContDiff ℝ ∞ (fun p : ℝ × ℝ => F' p.1 p.2) := by
    have hp11 := (contDiff_pderiv1 G.smooth11).comp hC
    have hp12 := (contDiff_pderiv1 G.smooth12).comp hC
    have hp22 := (contDiff_pderiv1 G.smooth22).comp hC
    have hq11 := (contDiff_pderiv2 G.smooth11).comp hC
    have hq12 := (contDiff_pderiv2 G.smooth12).comp hC
    have hq22 := (contDiff_pderiv2 G.smooth22).comp hC
    have hqf1 : ContDiff ℝ ∞ (fun p => qforce1 G (C p) (Vt1 p, Vt2 p)) :=
      ((hp11.mul (hVt1.pow 2)).add ((contDiff_const.mul hp12).mul hVt1 |>.mul hVt2)).add
        (hp22.mul (hVt2.pow 2))
    have hqf2 : ContDiff ℝ ∞ (fun p => qforce2 G (C p) (Vt1 p, Vt2 p)) :=
      ((hq11.mul (hVt1.pow 2)).add ((contDiff_const.mul hq12).mul hVt1 |>.mul hVt2)).add
        (hq22.mul (hVt2.pow 2))
    have hm1 : ContDiff ℝ ∞ (fun p => G.g11 (C p) * Vt1 p + G.g12 (C p) * Vt2 p) :=
      ((G.smooth11.comp hC).mul hVt1).add ((G.smooth12.comp hC).mul hVt2)
    have hm2 : ContDiff ℝ ∞ (fun p => G.g12 (C p) * Vt1 p + G.g22 (C p) * Vt2 p) :=
      ((G.smooth12.comp hC).mul hVt1).add ((G.smooth22.comp hC).mul hVt2)
    exact (((hqf1.mul (contDiff_pderiv1 hC1)).add (hqf2.mul (contDiff_pderiv1 hC2))).add
      ((contDiff_const.mul hm1).mul (contDiff_pderiv1 hVt1))).add
      ((contDiff_const.mul hm2).mul (contDiff_pderiv1 hVt2))
  have hF_deriv : ∀ s t : ℝ, HasDerivAt (fun r => F r t) (F' s t) s := by
    intro s t
    have hd1 : HasDerivAt (fun r => (C (r, t)).1) (pderiv1 C1 (s, t)) s :=
      (hC1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s |>.hasDerivAt
    have hd2 : HasDerivAt (fun r => (C (r, t)).2) (pderiv1 C2 (s, t)) s :=
      (hC2.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s |>.hasDerivAt
    have hdv1 : HasDerivAt (fun r => Vt1 (r, t)) (pderiv1 Vt1 (s, t)) s :=
      (hVt1.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s |>.hasDerivAt
    have hdv2 : HasDerivAt (fun r => Vt2 (r, t)) (pderiv1 Vt2 (s, t)) s :=
      (hVt2.comp (contDiff_id.prodMk contDiff_const)).differentiable (by simp) s |>.hasDerivAt
    have hg11 := hasDerivAt_comp_pair (c := fun r => C (r, t))
      (v := (pderiv1 C1 (s, t), pderiv1 C2 (s, t))) G.smooth11 hd1 hd2
    have hg12 := hasDerivAt_comp_pair (c := fun r => C (r, t))
      (v := (pderiv1 C1 (s, t), pderiv1 C2 (s, t))) G.smooth12 hd1 hd2
    have hg22 := hasDerivAt_comp_pair (c := fun r => C (r, t))
      (v := (pderiv1 C1 (s, t), pderiv1 C2 (s, t))) G.smooth22 hd1 hd2
    have hsum := ((hg11.mul (hdv1.pow 2)).add
      ((hg12.const_mul 2).mul hdv1 |>.mul hdv2)).add (hg22.mul (hdv2.pow 2))
    have hfeq : (fun r => F r t) = fun r =>
        G.g11 (C (r, t)) * Vt1 (r, t) ^ 2 +
        2 * G.g12 (C (r, t)) * Vt1 (r, t) * Vt2 (r, t) +
        G.g22 (C (r, t)) * Vt2 (r, t) ^ 2 := by
      ext r; exact fQuad_eq G _ _
    rw [hfeq]
    exact hsum.congr_deriv (by dsimp [F', qforce1, qforce2]; ring)
  have hleib := leibniz_unit hF_smooth hF'_smooth hF_deriv
  -- Integration by parts on `mom1 * η1'` and `mom2 * η2'`
  have hc_smooth : ContDiff ℝ ∞ c := hC.comp (contDiff_const.prodMk contDiff_id)
  have hm1_smooth : ContDiff ℝ ∞ (mom1 G c) := by
    have hv1 : ContDiff ℝ ∞ (fun t => (cvel c t).1) :=
      contDiff_pderiv2 hC1 |>.comp (contDiff_const.prodMk contDiff_id)
    have hv2 : ContDiff ℝ ∞ (fun t => (cvel c t).2) :=
      contDiff_pderiv2 hC2 |>.comp (contDiff_const.prodMk contDiff_id)
    exact ((G.smooth11.comp hc_smooth).mul hv1).add ((G.smooth12.comp hc_smooth).mul hv2)
  have hm2_smooth : ContDiff ℝ ∞ (mom2 G c) := by
    have hv1 : ContDiff ℝ ∞ (fun t => (cvel c t).1) :=
      contDiff_pderiv2 hC1 |>.comp (contDiff_const.prodMk contDiff_id)
    have hv2 : ContDiff ℝ ∞ (fun t => (cvel c t).2) :=
      contDiff_pderiv2 hC2 |>.comp (contDiff_const.prodMk contDiff_id)
    exact ((G.smooth12.comp hc_smooth).mul hv1).add ((G.smooth22.comp hc_smooth).mul hv2)
  have hη1_smooth : ContDiff ℝ ∞ (fun t => (η t).1) :=
    (contDiff_pderiv1 hC1).comp (contDiff_const.prodMk contDiff_id)
  have hη2_smooth : ContDiff ℝ ∞ (fun t => (η t).2) :=
    (contDiff_pderiv1 hC2).comp (contDiff_const.prodMk contDiff_id)
  have hibp1 : (∫ t in (0 : ℝ)..1, mom1 G c t * deriv (fun τ => (η τ).1) t) =
      mom1 G c 1 * (η 1).1 - mom1 G c 0 * (η 0).1 -
        ∫ t in (0 : ℝ)..1, deriv (mom1 G c) t * (η t).1 :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => (hm1_smooth.differentiable (by simp) t).hasDerivAt)
      (fun t _ => (hη1_smooth.differentiable (by simp) t).hasDerivAt)
      ((hm1_smooth.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
        |>.intervalIntegrable 0 1)
      ((hη1_smooth.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
        |>.intervalIntegrable 0 1)
  have hibp2 : (∫ t in (0 : ℝ)..1, mom2 G c t * deriv (fun τ => (η τ).2) t) =
      mom2 G c 1 * (η 1).2 - mom2 G c 0 * (η 0).2 -
        ∫ t in (0 : ℝ)..1, deriv (mom2 G c) t * (η t).2 :=
    intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => (hm2_smooth.differentiable (by simp) t).hasDerivAt)
      (fun t _ => (hη2_smooth.differentiable (by simp) t).hasDerivAt)
      ((hm2_smooth.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
        |>.intervalIntegrable 0 1)
      ((hη2_smooth.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
        |>.intervalIntegrable 0 1)
  have hint_eq : (∫ t in (0 : ℝ)..1, F' 0 t) =
      2 * fBilin G (c 1) (cvel c 1) (η 1) - 2 * fBilin G (c 0) (cvel c 0) (η 0) +
        ∫ t in (0 : ℝ)..1,
          ((qforce1 G (c t) (cvel c t) - 2 * deriv (mom1 G c) t) * (η t).1 +
           (qforce2 G (c t) (cvel c t) - 2 * deriv (mom2 G c) t) * (η t).2) := by
    have hq1_i : IntervalIntegrable (fun t => qforce1 G (c t) (cvel c t) * (η t).1)
        MeasureTheory.volume 0 1 := by
      have hv1 : Continuous (fun t => (cvel c t).1) :=
        (hVt1.comp (contDiff_const.prodMk contDiff_id)).continuous
      have hv2 : Continuous (fun t => (cvel c t).2) :=
        (hVt2.comp (contDiff_const.prodMk contDiff_id)).continuous
      have hq : Continuous (fun t => qforce1 G (c t) (cvel c t)) :=
        ((((contDiff_pderiv1 G.smooth11).continuous.comp hc_smooth.continuous).mul (hv1.pow 2)).add
          (((continuous_const.mul ((contDiff_pderiv1 G.smooth12).continuous.comp
            hc_smooth.continuous)).mul hv1).mul hv2)).add
          (((contDiff_pderiv1 G.smooth22).continuous.comp hc_smooth.continuous).mul (hv2.pow 2))
      exact (hq.mul hη1_smooth.continuous).intervalIntegrable 0 1
    have hq2_i : IntervalIntegrable (fun t => qforce2 G (c t) (cvel c t) * (η t).2)
        MeasureTheory.volume 0 1 := by
      have hv1 : Continuous (fun t => (cvel c t).1) :=
        (hVt1.comp (contDiff_const.prodMk contDiff_id)).continuous
      have hv2 : Continuous (fun t => (cvel c t).2) :=
        (hVt2.comp (contDiff_const.prodMk contDiff_id)).continuous
      have hq : Continuous (fun t => qforce2 G (c t) (cvel c t)) :=
        ((((contDiff_pderiv2 G.smooth11).continuous.comp hc_smooth.continuous).mul (hv1.pow 2)).add
          (((continuous_const.mul ((contDiff_pderiv2 G.smooth12).continuous.comp
            hc_smooth.continuous)).mul hv1).mul hv2)).add
          (((contDiff_pderiv2 G.smooth22).continuous.comp hc_smooth.continuous).mul (hv2.pow 2))
      exact (hq.mul hη2_smooth.continuous).intervalIntegrable 0 1
    have hm1d_i : IntervalIntegrable (fun t => mom1 G c t * deriv (fun τ => (η τ).1) t)
        MeasureTheory.volume 0 1 :=
      (hm1_smooth.continuous.mul ((hη1_smooth.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
        le_rfl)).intervalIntegrable 0 1
    have hm2d_i : IntervalIntegrable (fun t => mom2 G c t * deriv (fun τ => (η τ).2) t)
        MeasureTheory.volume 0 1 :=
      (hm2_smooth.continuous.mul ((hη2_smooth.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv
        le_rfl)).intervalIntegrable 0 1
    have hdm1_i : IntervalIntegrable (fun t => deriv (mom1 G c) t * (η t).1)
        MeasureTheory.volume 0 1 :=
      (((hm1_smooth.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl).mul
        hη1_smooth.continuous).intervalIntegrable 0 1
    have hdm2_i : IntervalIntegrable (fun t => deriv (mom2 G c) t * (η t).2)
        MeasureTheory.volume 0 1 :=
      (((hm2_smooth.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl).mul
        hη2_smooth.continuous).intervalIntegrable 0 1
    have hF'0 : (fun t => F' 0 t) = fun t =>
        (qforce1 G (c t) (cvel c t) * (η t).1 + qforce2 G (c t) (cvel c t) * (η t).2) +
        (2 * (mom1 G c t * deriv (fun τ => (η τ).1) t) +
         2 * (mom2 G c t * deriv (fun τ => (η τ).2) t)) := by
      ext t
      have hs1 := schwarz_pderiv hC1 t
      have hs2 := schwarz_pderiv hC2 t
      dsimp [F', Vt1, Vt2, mom1, mom2, cvel, c, η, pderiv1, pderiv2, C1, C2] at hs1 hs2 ⊢
      rw [hs1, hs2]; ring
    have hrhs_split : (∫ t in (0 : ℝ)..1,
        ((qforce1 G (c t) (cvel c t) - 2 * deriv (mom1 G c) t) * (η t).1 +
         (qforce2 G (c t) (cvel c t) - 2 * deriv (mom2 G c) t) * (η t).2)) =
        (∫ t in (0 : ℝ)..1, qforce1 G (c t) (cvel c t) * (η t).1) -
        2 * (∫ t in (0 : ℝ)..1, deriv (mom1 G c) t * (η t).1) +
        ((∫ t in (0 : ℝ)..1, qforce2 G (c t) (cvel c t) * (η t).2) -
        2 * (∫ t in (0 : ℝ)..1, deriv (mom2 G c) t * (η t).2)) := by
      have hrew : (∫ t in (0 : ℝ)..1,
          ((qforce1 G (c t) (cvel c t) - 2 * deriv (mom1 G c) t) * (η t).1 +
           (qforce2 G (c t) (cvel c t) - 2 * deriv (mom2 G c) t) * (η t).2)) =
          ∫ t in (0 : ℝ)..1,
            ((qforce1 G (c t) (cvel c t) * (η t).1 - 2 * (deriv (mom1 G c) t * (η t).1)) +
             (qforce2 G (c t) (cvel c t) * (η t).2 - 2 * (deriv (mom2 G c) t * (η t).2))) :=
        intervalIntegral.integral_congr (fun t _ => by ring)
      rw [hrew]
      rw [intervalIntegral.integral_add (hq1_i.sub (hdm1_i.const_mul 2))
          (hq2_i.sub (hdm2_i.const_mul 2)),
        intervalIntegral.integral_sub hq1_i (hdm1_i.const_mul 2),
        intervalIntegral.integral_sub hq2_i (hdm2_i.const_mul 2),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]
    rw [hF'0, intervalIntegral.integral_add (hq1_i.add hq2_i)
        ((hm1d_i.const_mul 2).add (hm2d_i.const_mul 2)),
      intervalIntegral.integral_add hq1_i hq2_i,
      intervalIntegral.integral_add (hm1d_i.const_mul 2) (hm2d_i.const_mul 2),
      intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
      hibp1, hibp2, hrhs_split]
    unfold fBilin mom1 mom2
    ring
  rw [← hint_eq]
  exact hleib

/-- Fundamental lemma of calculus of variations on `[0, 1]`. -/
private lemma flcv_unit {R : ℝ → ℝ} (hR : Continuous R)
    (hint : ∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ 0 = 0 → φ 1 = 0 →
      (∫ t in (0 : ℝ)..1, R t * φ t) = 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, R t = 0 := by
  have hopen : ∀ t₀ ∈ Set.Ioo (0 : ℝ) 1, R t₀ = 0 := by
    intro t₀ ht₀
    by_contra hne
    have hpos_case : ∀ f : ℝ → ℝ, Continuous f →
        (∀ φ : ℝ → ℝ, ContDiff ℝ ∞ φ → φ 0 = 0 → φ 1 = 0 →
          (∫ t in (0 : ℝ)..1, f t * φ t) = 0) →
        0 < f t₀ → False := by
      intro f hf hfi hft
      obtain ⟨δ₁, hδ₁, hnear⟩ := Metric.continuous_iff.1 hf t₀ (f t₀ / 2) (half_pos hft)
      set δ : ℝ := min (δ₁ / 2) (min (t₀ / 2) ((1 - t₀) / 2))
      have hδ : 0 < δ := lt_min (half_pos hδ₁)
        (lt_min (half_pos ht₀.1) (half_pos (sub_pos.2 ht₀.2)))
      set φ : ℝ → ℝ := fun t =>
        Real.smoothTransition ((t - (t₀ - δ)) / (δ / 2)) *
        Real.smoothTransition (((t₀ + δ) - t) / (δ / 2))
      have hφ_smooth : ContDiff ℝ ∞ φ :=
        (Real.smoothTransition.contDiff.comp
          ((contDiff_id.sub contDiff_const).div_const _)).mul
        (Real.smoothTransition.contDiff.comp
          ((contDiff_const.sub contDiff_id).div_const _))
      have hφ_zero : ∀ t, t ≤ t₀ - δ ∨ t₀ + δ ≤ t → φ t = 0 := by
        intro t ht
        dsimp [φ]
        rcases ht with h | h
        · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
            (by linarith) (by linarith)), zero_mul]
        · have hz2 : Real.smoothTransition (((t₀ + δ) - t) / (δ / 2)) = 0 :=
            Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
              (by linarith) (by linarith))
          rw [hz2, mul_zero]
      have hφ_nn : ∀ t, 0 ≤ φ t := fun t =>
        mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)
      have hφ_one : ∀ t ∈ Set.Icc (t₀ - δ / 2) (t₀ + δ / 2), φ t = 1 := by
        intro t ht
        dsimp [φ]
        rw [Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδ)).2 (by linarith [ht.1])),
          Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδ)).2 (by linarith [ht.2])),
          one_mul]
      have hf_nn : ∀ t ∈ Set.Icc (0 : ℝ) 1, 0 ≤ f t * φ t := by
        intro t _
        by_cases h : |t - t₀| < δ
        · have hd : dist t t₀ < δ₁ := by
            rw [Real.dist_eq]; linarith [min_le_left (δ₁ / 2) (min (t₀ / 2) ((1 - t₀) / 2))]
          have hfx := hnear t hd
          rw [Real.dist_eq, abs_lt] at hfx
          exact mul_nonneg (by linarith) (hφ_nn t)
        · have hz : φ t = 0 := by
            refine hφ_zero t ?_
            rcases le_or_gt t t₀ with hle | hgt
            · left; rw [abs_of_nonpos (by linarith)] at h; linarith
            · right; rw [abs_of_pos (by linarith)] at h; linarith
          rw [hz, mul_zero]
      have hmid_pos : 0 < ∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), f t * φ t := by
        have hle : t₀ - δ / 2 ≤ t₀ + δ / 2 := by linarith
        calc (0 : ℝ) < (f t₀ / 2) * δ := mul_pos (half_pos hft) hδ
          _ = ∫ _ in (t₀ - δ / 2)..(t₀ + δ / 2), f t₀ / 2 := by simp; ring
          _ ≤ ∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), f t * φ t := by
              refine intervalIntegral.integral_mono_on hle intervalIntegrable_const
                ((hf.mul hφ_smooth.continuous).intervalIntegrable _ _) (fun t ht => ?_)
              have hd : dist t t₀ < δ₁ := by
                rw [Real.dist_eq, abs_lt]
                have := min_le_left (δ₁ / 2) (min (t₀ / 2) ((1 - t₀) / 2))
                exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
              have hfx := hnear t hd
              rw [Real.dist_eq, abs_lt] at hfx
              rw [hφ_one t ⟨ht.1, ht.2⟩, mul_one]; linarith
      have ha : 0 ≤ t₀ - δ / 2 := by
        have := le_trans (min_le_right (δ₁ / 2) _) (min_le_left (t₀ / 2) ((1 - t₀) / 2))
        linarith
      have hb : t₀ + δ / 2 ≤ 1 := by
        have := le_trans (min_le_right (δ₁ / 2) _) (min_le_right (t₀ / 2) ((1 - t₀) / 2))
        linarith
      have hi : ∀ a b : ℝ, IntervalIntegrable (fun t => f t * φ t) MeasureTheory.volume a b :=
        fun a b => (hf.mul hφ_smooth.continuous).intervalIntegrable a b
      have htot : (∫ t in (0 : ℝ)..1, f t * φ t) =
          (∫ t in (0 : ℝ)..(t₀ - δ / 2), f t * φ t) +
          (∫ t in (t₀ - δ / 2)..(t₀ + δ / 2), f t * φ t) +
          (∫ t in (t₀ + δ / 2)..1, f t * φ t) := by
        rw [intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _),
          intervalIntegral.integral_add_adjacent_intervals (hi _ _) (hi _ _)]
      have hl : 0 ≤ ∫ t in (0 : ℝ)..(t₀ - δ / 2), f t * φ t :=
        intervalIntegral.integral_nonneg ha (fun t ht => hf_nn t ⟨ht.1, by linarith [ht.2]⟩)
      have hr : 0 ≤ ∫ t in (t₀ + δ / 2)..1, f t * φ t :=
        intervalIntegral.integral_nonneg hb (fun t ht => hf_nn t ⟨by linarith [ht.1], ht.2⟩)
      have h0 : φ 0 = 0 := hφ_zero 0 (Or.inl (by
        have := le_trans (min_le_right (δ₁ / 2) _) (min_le_left (t₀ / 2) ((1 - t₀) / 2)); linarith))
      have h1 : φ 1 = 0 := hφ_zero 1 (Or.inr (by
        have := le_trans (min_le_right (δ₁ / 2) _) (min_le_right (t₀ / 2) ((1 - t₀) / 2)); linarith))
      linarith [hfi φ hφ_smooth h0 h1]
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact hpos_case (fun t => -R t) hR.neg (fun φ hφ h0 h1 => by
        simp_rw [neg_mul, intervalIntegral.integral_neg, hint φ hφ h0 h1, neg_zero]) (by linarith)
    · exact hpos_case R hR hint hgt
  intro t ht
  rcases eq_or_lt_of_le ht.1 with rfl | hgt
  · have hseq : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
      exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
        (fun k => by dsimp; rw [Nat.cast_add, Nat.cast_one]; ring)
    have h1 := hR.continuousAt.tendsto.comp hseq
    have h2 : (R ∘ fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) = fun _ => 0 := by
      ext k; exact hopen _ ⟨by positivity, (div_lt_one (by positivity)).2 (by linarith)⟩
    rw [h2] at h1
    exact tendsto_nhds_unique h1 tendsto_const_nhds
  · rcases eq_or_lt_of_le ht.2 with rfl | hlt
    · have hseq : Filter.Tendsto (fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2))
          Filter.atTop (nhds 1) := by
        have h0 : Filter.Tendsto (fun k : ℕ => (1 : ℝ) / ((k : ℝ) + 2)) Filter.atTop (nhds 0) := by
          exact (tendsto_one_div_add_atTop_nhds_zero_nat.comp (Filter.tendsto_add_atTop_nat 1)).congr
            (fun k => by dsimp; rw [Nat.cast_add, Nat.cast_one]; ring)
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub h0
      have h1 := hR.continuousAt.tendsto.comp hseq
      have h2 : (R ∘ fun k : ℕ => (1 : ℝ) - 1 / ((k : ℝ) + 2)) = fun _ => 0 := by
        ext k
        have hlt1 : (1 : ℝ) / ((k : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
        have hpos1 : 0 < (1 : ℝ) / ((k : ℝ) + 2) := by positivity
        exact hopen _ ⟨by linarith, by linarith⟩
      rw [h2] at h1
      exact tendsto_nhds_unique h1 tendsto_const_nhds
    · exact hopen t ⟨hgt, hlt⟩

/-- Euler-Lagrange equation on `[0, 1]` for a smooth curve `c : ℝ → ℝ × ℝ`. -/
private def SatisfiesEL (G : FlatMetric) (c : ℝ → ℝ × ℝ) : Prop :=
  ContDiff ℝ ∞ c ∧
    ∀ t ∈ Set.Icc (0 : ℝ) 1,
      2 * deriv (mom1 G c) t = qforce1 G (c t) (cvel c t) ∧
      2 * deriv (mom2 G c) t = qforce2 G (c t) (cvel c t)

private lemma satisfiesEL_of_stationary (G : FlatMetric) {c : ℝ → ℝ × ℝ}
    (hc : ContDiff ℝ ∞ c)
    (hstat : ∀ η : ℝ → ℝ × ℝ, ContDiff ℝ ∞ η → η 0 = (0, 0) → η 1 = (0, 0) →
      deriv (fun s : ℝ => ∫ t in (0 : ℝ)..1,
        fQuad G (c t + s • η t) (cvel (fun τ => c τ + s • η τ) t)) 0 = 0) :
    SatisfiesEL G c := by
  have hc1 : ContDiff ℝ ∞ (fun t => (c t).1) := contDiff_fst.comp hc
  have hc2 : ContDiff ℝ ∞ (fun t => (c t).2) := contDiff_snd.comp hc
  have hv1 : ContDiff ℝ ∞ (fun t => (cvel c t).1) := by
    rw [contDiff_infty]; intro m
    exact (hc1.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
  have hv2 : ContDiff ℝ ∞ (fun t => (cvel c t).2) := by
    rw [contDiff_infty]; intro m
    exact (hc2.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
  have hm1 : ContDiff ℝ ∞ (mom1 G c) :=
    ((G.smooth11.comp hc).mul hv1).add ((G.smooth12.comp hc).mul hv2)
  have hm2 : ContDiff ℝ ∞ (mom2 G c) :=
    ((G.smooth12.comp hc).mul hv1).add ((G.smooth22.comp hc).mul hv2)
  have hR1 : Continuous (fun t => qforce1 G (c t) (cvel c t) - 2 * deriv (mom1 G c) t) := by
    have hq : Continuous (fun t => qforce1 G (c t) (cvel c t)) :=
      ((((contDiff_pderiv1 G.smooth11).continuous.comp hc.continuous).mul (hv1.continuous.pow 2)).add
        (((continuous_const.mul ((contDiff_pderiv1 G.smooth12).continuous.comp hc.continuous)).mul
          hv1.continuous).mul hv2.continuous)).add
        (((contDiff_pderiv1 G.smooth22).continuous.comp hc.continuous).mul (hv2.continuous.pow 2))
    exact hq.sub (continuous_const.mul
      ((hm1.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl))
  have hR2 : Continuous (fun t => qforce2 G (c t) (cvel c t) - 2 * deriv (mom2 G c) t) := by
    have hq : Continuous (fun t => qforce2 G (c t) (cvel c t)) :=
      ((((contDiff_pderiv2 G.smooth11).continuous.comp hc.continuous).mul (hv1.continuous.pow 2)).add
        (((continuous_const.mul ((contDiff_pderiv2 G.smooth12).continuous.comp hc.continuous)).mul
          hv1.continuous).mul hv2.continuous)).add
        (((contDiff_pderiv2 G.smooth22).continuous.comp hc.continuous).mul (hv2.continuous.pow 2))
    exact hq.sub (continuous_const.mul
      ((hm2.of_le (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl))
  have hvar : ∀ η : ℝ → ℝ × ℝ, ContDiff ℝ ∞ η → η 0 = (0, 0) → η 1 = (0, 0) →
      (∫ t in (0 : ℝ)..1,
        ((qforce1 G (c t) (cvel c t) - 2 * deriv (mom1 G c) t) * (η t).1 +
         (qforce2 G (c t) (cvel c t) - 2 * deriv (mom2 G c) t) * (η t).2)) = 0 := by
    intro η hη h0 h1
    set C : ℝ × ℝ → ℝ × ℝ := fun p => c p.2 + p.1 • η p.2
    have hC : ContDiff ℝ ∞ C :=
      (hc.comp contDiff_snd).add (contDiff_fst.smul (hη.comp contDiff_snd))
    have hfv := (energy_first_variation G hC).deriv
    have hc0 : (fun t => C (0, t)) = c := by ext t <;> simp [C]
    have hη_eq : (fun t => (deriv (fun s => (C (s, t)).1) 0, deriv (fun s => (C (s, t)).2) 0)) =
        η := by
      ext t
      · have h := (((hasDerivAt_id (0 : ℝ)).mul_const (η t).1).const_add (c t).1).deriv
        simp [C]
      · have h := (((hasDerivAt_id (0 : ℝ)).mul_const (η t).2).const_add (c t).2).deriv
        simp [C]
    change deriv (fun s => ∫ t in (0 : ℝ)..1,
      fQuad G (c t + s • η t) (cvel (fun τ => c τ + s • η τ) t)) 0 = _ at hfv
    rw [hc0, hη_eq, h0, h1] at hfv
    have hb0 : fBilin G (c 0) (cvel c 0) (0, 0) = 0 := by unfold fBilin; ring
    have hb1 : fBilin G (c 1) (cvel c 1) (0, 0) = 0 := by unfold fBilin; ring
    rw [hb0, hb1, mul_zero, sub_self, zero_add] at hfv
    rw [← hfv]
    exact hstat η hη h0 h1
  have hz1 := flcv_unit hR1 (fun φ hφ h0 h1 => by
    simpa using hvar (fun t => (φ t, 0)) (hφ.prodMk contDiff_const) (by simp [h0]) (by simp [h1]))
  have hz2 := flcv_unit hR2 (fun φ hφ h0 h1 => by
    simpa using hvar (fun t => (0, φ t)) (contDiff_const.prodMk hφ) (by simp [h0]) (by simp [h1]))
  exact ⟨hc, fun t ht => ⟨by linarith [hz1 t ht], by linarith [hz2 t ht]⟩⟩

/-- Constant speed of flat Euler-Lagrange geodesics on `[0, 1]`. -/
private lemma satisfiesEL_const_speed (G : FlatMetric) {c : ℝ → ℝ × ℝ}
    (hel : SatisfiesEL G c) {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    fQuad G (c t) (cvel c t) = fQuad G (c 0) (cvel c 0) := by
  have hc := hel.1
  have hc1 : ContDiff ℝ ∞ (fun τ => (c τ).1) := contDiff_fst.comp hc
  have hc2 : ContDiff ℝ ∞ (fun τ => (c τ).2) := contDiff_snd.comp hc
  have hv1 : ContDiff ℝ ∞ (fun τ => (cvel c τ).1) := by
    rw [contDiff_infty]; intro m
    exact (hc1.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
  have hv2 : ContDiff ℝ ∞ (fun τ => (cvel c τ).2) := by
    rw [contDiff_infty]; intro m
    exact (hc2.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
  have hzero : ∀ τ ∈ Set.Icc (0 : ℝ) 1, HasDerivAt (fun r => fQuad G (c r) (cvel c r)) 0 τ := by
    intro τ hτ
    have hd1 : HasDerivAt (fun r => (c r).1) (cvel c τ).1 τ :=
      (hc1.differentiable (by simp) τ).hasDerivAt
    have hd2 : HasDerivAt (fun r => (c r).2) (cvel c τ).2 τ :=
      (hc2.differentiable (by simp) τ).hasDerivAt
    set a1 := deriv (fun r => (cvel c r).1) τ
    set a2 := deriv (fun r => (cvel c r).2) τ
    have ha1 : HasDerivAt (fun r => (cvel c r).1) a1 τ :=
      (hv1.differentiable (by simp) τ).hasDerivAt
    have ha2 : HasDerivAt (fun r => (cvel c r).2) a2 τ :=
      (hv2.differentiable (by simp) τ).hasDerivAt
    have hg11 := hasDerivAt_comp_pair G.smooth11 hd1 hd2
    have hg12 := hasDerivAt_comp_pair G.smooth12 hd1 hd2
    have hg22 := hasDerivAt_comp_pair G.smooth22 hd1 hd2
    have hdm1 : deriv (mom1 G c) τ =
        (pderiv1 G.g11 (c τ) * (cvel c τ).1 + pderiv2 G.g11 (c τ) * (cvel c τ).2) * (cvel c τ).1 +
        G.g11 (c τ) * a1 +
        ((pderiv1 G.g12 (c τ) * (cvel c τ).1 + pderiv2 G.g12 (c τ) * (cvel c τ).2) * (cvel c τ).2 +
        G.g12 (c τ) * a2) :=
      ((hg11.mul ha1).add (hg12.mul ha2)).deriv
    have hdm2 : deriv (mom2 G c) τ =
        (pderiv1 G.g12 (c τ) * (cvel c τ).1 + pderiv2 G.g12 (c τ) * (cvel c τ).2) * (cvel c τ).1 +
        G.g12 (c τ) * a1 +
        ((pderiv1 G.g22 (c τ) * (cvel c τ).1 + pderiv2 G.g22 (c τ) * (cvel c τ).2) * (cvel c τ).2 +
        G.g22 (c τ) * a2) :=
      ((hg12.mul ha1).add (hg22.mul ha2)).deriv
    obtain ⟨he1, he2⟩ := hel.2 τ hτ
    have hfq : HasDerivAt (fun r => fQuad G (c r) (cvel c r))
        (2 * (deriv (mom1 G c) τ * (cvel c τ).1 + deriv (mom2 G c) τ * (cvel c τ).2) -
          (qforce1 G (c τ) (cvel c τ) * (cvel c τ).1 +
           qforce2 G (c τ) (cvel c τ) * (cvel c τ).2)) τ := by
      have hfun : (fun r => fQuad G (c r) (cvel c r)) = fun r =>
          G.g11 (c r) * (cvel c r).1 ^ 2 +
          2 * G.g12 (c r) * (cvel c r).1 * (cvel c r).2 +
          G.g22 (c r) * (cvel c r).2 ^ 2 := by ext r; exact fQuad_eq G _ _
      rw [hfun]
      refine (((hg11.mul (ha1.pow 2)).add
        (((hg12.const_mul 2).mul ha1).mul ha2)).add (hg22.mul (ha2.pow 2))).congr_deriv ?_
      rw [hdm1, hdm2]; unfold qforce1 qforce2; dsimp; ring
    exact hfq.congr_deriv (by rw [← he1, ← he2]; ring)
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f := fun r => fQuad G (c r) (cvel c r)) (f' := fun _ => 0)
    (fun τ hτ => by
      rw [Set.uIcc_of_le ht.1] at hτ
      exact hzero τ ⟨hτ.1, le_trans hτ.2 ht.2⟩)
    intervalIntegrable_const
  simp only [intervalIntegral.integral_zero] at hsub
  linarith

/-- Smooth geodesic acceleration map `accel G : (ℝ × ℝ) × (ℝ × ℝ) → ℝ × ℝ`. -/
private noncomputable def accel (G : FlatMetric) (p : (ℝ × ℝ) × (ℝ × ℝ)) : ℝ × ℝ :=
  let x := p.1
  let v := p.2
  let r1 := (1 / 2 : ℝ) * qforce1 G x v -
    (pderiv1 G.g11 x * v.1 + pderiv2 G.g11 x * v.2) * v.1 -
    (pderiv1 G.g12 x * v.1 + pderiv2 G.g12 x * v.2) * v.2
  let r2 := (1 / 2 : ℝ) * qforce2 G x v -
    (pderiv1 G.g12 x * v.1 + pderiv2 G.g12 x * v.2) * v.1 -
    (pderiv1 G.g22 x * v.1 + pderiv2 G.g22 x * v.2) * v.2
  let det := G.g11 x * G.g22 x - G.g12 x ^ 2
  ((G.g22 x * r1 - G.g12 x * r2) / det, (-G.g12 x * r1 + G.g11 x * r2) / det)

private lemma contDiff_accel (G : FlatMetric) : ContDiff ℝ ∞ (accel G) := by
  have hx : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1) := contDiff_fst
  have hv1 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) := contDiff_fst.comp contDiff_snd
  have hv2 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) := contDiff_snd.comp contDiff_snd
  have hp11 := (contDiff_pderiv1 G.smooth11).comp hx
  have hp12 := (contDiff_pderiv1 G.smooth12).comp hx
  have hp22 := (contDiff_pderiv1 G.smooth22).comp hx
  have hq11 := (contDiff_pderiv2 G.smooth11).comp hx
  have hq12 := (contDiff_pderiv2 G.smooth12).comp hx
  have hq22 := (contDiff_pderiv2 G.smooth22).comp hx
  have hqf1 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => qforce1 G p.1 p.2) :=
    ((hp11.mul (hv1.pow 2)).add (((contDiff_const.mul hp12).mul hv1).mul hv2)).add
      (hp22.mul (hv2.pow 2))
  have hqf2 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) => qforce2 G p.1 p.2) :=
    ((hq11.mul (hv1.pow 2)).add (((contDiff_const.mul hq12).mul hv1).mul hv2)).add
      (hq22.mul (hv2.pow 2))
  have hr1 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (1 / 2 : ℝ) * qforce1 G p.1 p.2 -
      (pderiv1 G.g11 p.1 * p.2.1 + pderiv2 G.g11 p.1 * p.2.2) * p.2.1 -
      (pderiv1 G.g12 p.1 * p.2.1 + pderiv2 G.g12 p.1 * p.2.2) * p.2.2) :=
    ((contDiff_const.mul hqf1).sub (((hp11.mul hv1).add (hq11.mul hv2)).mul hv1)).sub
      (((hp12.mul hv1).add (hq12.mul hv2)).mul hv2)
  have hr2 : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      (1 / 2 : ℝ) * qforce2 G p.1 p.2 -
      (pderiv1 G.g12 p.1 * p.2.1 + pderiv2 G.g12 p.1 * p.2.2) * p.2.1 -
      (pderiv1 G.g22 p.1 * p.2.1 + pderiv2 G.g22 p.1 * p.2.2) * p.2.2) :=
    ((contDiff_const.mul hqf2).sub (((hp12.mul hv1).add (hq12.mul hv2)).mul hv1)).sub
      (((hp22.mul hv1).add (hq22.mul hv2)).mul hv2)
  have hdet : ContDiff ℝ ∞ (fun p : (ℝ × ℝ) × (ℝ × ℝ) =>
      G.g11 p.1 * G.g22 p.1 - G.g12 p.1 ^ 2) :=
    ((G.smooth11.comp hx).mul (G.smooth22.comp hx)).sub ((G.smooth12.comp hx).pow 2)
  have hdne : ∀ p : (ℝ × ℝ) × (ℝ × ℝ), G.g11 p.1 * G.g22 p.1 - G.g12 p.1 ^ 2 ≠ 0 :=
    fun p => ne_of_gt (fMetric_det_pos G p.1)
  exact ((((G.smooth22.comp hx).mul hr1).sub ((G.smooth12.comp hx).mul hr2)).div hdet hdne).prodMk
    (((((G.smooth12.comp hx).neg).mul hr1).add ((G.smooth11.comp hx).mul hr2)).div hdet hdne)

private lemma satisfiesEL_ode (G : FlatMetric) {c : ℝ → ℝ × ℝ} (hel : SatisfiesEL G c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    HasDerivAt (fun τ => (c τ, cvel c τ)) (cvel c t, accel G (c t, cvel c t)) t := by
  have hc := hel.1
  have hc1 : ContDiff ℝ ∞ (fun τ => (c τ).1) := contDiff_fst.comp hc
  have hc2 : ContDiff ℝ ∞ (fun τ => (c τ).2) := contDiff_snd.comp hc
  have hv1 : ContDiff ℝ ∞ (fun τ => (cvel c τ).1) := by
    rw [contDiff_infty]; intro m
    exact (hc1.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
  have hv2 : ContDiff ℝ ∞ (fun τ => (cvel c τ).2) := by
    rw [contDiff_infty]; intro m
    exact (hc2.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
  have hd1 : HasDerivAt (fun r => (c r).1) (cvel c t).1 t :=
    (hc1.differentiable (by simp) t).hasDerivAt
  have hd2 : HasDerivAt (fun r => (c r).2) (cvel c t).2 t :=
    (hc2.differentiable (by simp) t).hasDerivAt
  set a1 := deriv (fun r => (cvel c r).1) t
  set a2 := deriv (fun r => (cvel c r).2) t
  have ha1 : HasDerivAt (fun r => (cvel c r).1) a1 t :=
    (hv1.differentiable (by simp) t).hasDerivAt
  have ha2 : HasDerivAt (fun r => (cvel c r).2) a2 t :=
    (hv2.differentiable (by simp) t).hasDerivAt
  have hg11 := hasDerivAt_comp_pair G.smooth11 hd1 hd2
  have hg12 := hasDerivAt_comp_pair G.smooth12 hd1 hd2
  have hg22 := hasDerivAt_comp_pair G.smooth22 hd1 hd2
  have hdm1 := ((hg11.mul ha1).add (hg12.mul ha2)).deriv
  have hdm2 := ((hg12.mul ha1).add (hg22.mul ha2)).deriv
  obtain ⟨he1, he2⟩ := hel.2 t ht
  change deriv (mom1 G c) t = _ at hdm1
  change deriv (mom2 G c) t = _ at hdm2
  have hdet : G.g11 (c t) * G.g22 (c t) - G.g12 (c t) ^ 2 ≠ 0 :=
    ne_of_gt (fMetric_det_pos G (c t))
  have hacc : (a1, a2) = accel G (c t, cvel c t) := by
    have hsys1 : G.g11 (c t) * a1 + G.g12 (c t) * a2 =
        (1 / 2 : ℝ) * qforce1 G (c t) (cvel c t) -
        (pderiv1 G.g11 (c t) * (cvel c t).1 + pderiv2 G.g11 (c t) * (cvel c t).2) * (cvel c t).1 -
        (pderiv1 G.g12 (c t) * (cvel c t).1 + pderiv2 G.g12 (c t) * (cvel c t).2) * (cvel c t).2 := by
      linarith
    have hsys2 : G.g12 (c t) * a1 + G.g22 (c t) * a2 =
        (1 / 2 : ℝ) * qforce2 G (c t) (cvel c t) -
        (pderiv1 G.g12 (c t) * (cvel c t).1 + pderiv2 G.g12 (c t) * (cvel c t).2) * (cvel c t).1 -
        (pderiv1 G.g22 (c t) * (cvel c t).1 + pderiv2 G.g22 (c t) * (cvel c t).2) * (cvel c t).2 := by
      linarith
    unfold accel; dsimp only
    rw [← hsys1, ← hsys2]
    ext <;> dsimp <;> rw [eq_div_iff hdet] <;> ring
  rw [← hacc]
  exact hd_prod (hd_prod hd1 hd2) (hd_prod ha1 ha2)

private lemma gronwall_scalar {φ : ℝ → ℝ} {K : ℝ} (hK : 0 < K)
    (hφ : ContinuousOn φ (Set.Icc 0 1))
    (hineq : ∀ τ ∈ Set.Icc (0 : ℝ) 1, φ τ ≤ φ 0 + K * ∫ s in (0 : ℝ)..τ, φ s)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    φ t ≤ Real.exp (K * t) * φ 0 := by
  have hφ_ext : Continuous (fun s => φ (max 0 (min 1 s))) :=
    hφ.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun s => ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩)
  set J' : ℝ → ℝ := fun τ => φ 0 + K * ∫ s in (0 : ℝ)..τ, φ (max 0 (min 1 s))
  set ψ' : ℝ → ℝ := fun τ => Real.exp (-(K * τ)) * J' τ
  have hJ'_eq : ∀ τ ∈ Set.Icc (0 : ℝ) 1, J' τ = φ 0 + K * ∫ s in (0 : ℝ)..τ, φ s := by
    intro τ hτ; dsimp [J']; congr 1; congr 1
    refine intervalIntegral.integral_congr (fun s hs => ?_)
    rw [Set.uIcc_of_le hτ.1] at hs
    rw [min_eq_right (le_trans hs.2 hτ.2), max_eq_right hs.1]
  have hψ'_deriv : ∀ τ : ℝ, HasDerivAt ψ'
      (K * Real.exp (-(K * τ)) * (φ (max 0 (min 1 τ)) - J' τ)) τ := by
    intro τ
    have he : HasDerivAt (fun r => Real.exp (-(K * r))) (Real.exp (-(K * τ)) * (-K)) τ :=
      ((((hasDerivAt_id τ).const_mul K).neg).exp).congr_deriv (by simp [id])
    have hj : HasDerivAt J' (K * φ (max 0 (min 1 τ))) τ :=
      (((intervalIntegral.integral_hasDerivAt_right (hφ_ext.intervalIntegrable 0 τ)
        (hφ_ext.stronglyMeasurableAtFilter _ _) hφ_ext.continuousAt).const_mul K).const_add
        (φ 0)).congr_deriv (by ring)
    exact (he.mul hj).congr_deriv (by ring)
  have hJ'_cont : Continuous J' := continuous_const.add (continuous_const.mul
    (intervalIntegral.continuous_primitive (fun a b => hφ_ext.intervalIntegrable a b) 0))
  have hd_int : IntervalIntegrable
      (fun τ => K * Real.exp (-(K * τ)) * (φ (max 0 (min 1 τ)) - J' τ))
      MeasureTheory.volume 0 t :=
    ((continuous_const.mul (Real.continuous_exp.comp
      (continuous_const.mul continuous_id).neg)).mul (hφ_ext.sub hJ'_cont)).intervalIntegrable 0 t
  have hsub := intervalIntegral.integral_eq_sub_of_hasDerivAt (fun τ _ => hψ'_deriv τ) hd_int
  have hnonpos : (∫ τ in (0 : ℝ)..t, K * Real.exp (-(K * τ)) * (φ (max 0 (min 1 τ)) - J' τ)) ≤
      0 := by
    rw [← neg_nonneg, ← intervalIntegral.integral_neg]
    refine intervalIntegral.integral_nonneg ht.1 (fun τ hτ => neg_nonneg.2 ?_)
    have hτ' : τ ∈ Set.Icc (0 : ℝ) 1 := ⟨hτ.1, le_trans hτ.2 ht.2⟩
    rw [min_eq_right hτ'.2, max_eq_right hτ'.1, hJ'_eq τ hτ']
    exact mul_nonpos_of_nonneg_of_nonpos (by positivity) (sub_nonpos.2 (hineq τ hτ'))
  have hle : Real.exp (-(K * t)) * J' t ≤ φ 0 := by
    have h0 : ψ' 0 = φ 0 := by simp [ψ', J']
    linarith
  have hJt : J' t ≤ Real.exp (K * t) * φ 0 := by
    calc J' t = Real.exp (K * t) * (Real.exp (-(K * t)) * J' t) := by
          rw [← mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero, one_mul]
      _ ≤ Real.exp (K * t) * φ 0 := mul_le_mul_of_nonneg_left hle (le_of_lt (Real.exp_pos _))
  rw [hJ'_eq t ht] at hJt
  exact le_trans (hineq t ht) hJt

/-- Gronwall stability on any closed ball `closedBall 0 R` in phase space `ℝ² × ℝ²`. -/
private lemma satisfiesEL_gronwall (G : FlatMetric) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ c₁ c₂ : ℝ → ℝ × ℝ,
      SatisfiesEL G c₁ → SatisfiesEL G c₂ →
      (∀ t ∈ Set.Icc (0 : ℝ) 1,
        (c₁ t, cvel c₁ t) ∈ Metric.closedBall 0 R ∧
        (c₂ t, cvel c₂ t) ∈ Metric.closedBall 0 R) →
      ∀ t ∈ Set.Icc (0 : ℝ) 1,
        ‖(c₁ t, cvel c₁ t) - (c₂ t, cvel c₂ t)‖ ≤
          Real.exp (K * t) * ‖(c₁ 0, cvel c₁ 0) - (c₂ 0, cvel c₂ 0)‖ := by
  set Φ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p => (p.2, accel G p)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_snd.prodMk (contDiff_accel G)
  have hB : IsCompact (Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) R) := isCompact_closedBall 0 R
  obtain ⟨p₀, _, hp₀⟩ := hB.exists_isMaxOn ⟨0, Metric.mem_closedBall_self hR⟩
    (continuous_norm.comp (hΦ.fderiv_right (m := ∞) (by simp)).continuous).continuousOn
  set K : ℝ := ‖fderiv ℝ Φ p₀‖ + 1
  have hKpos : 0 < K := by dsimp [K]; positivity
  refine ⟨K, le_of_lt hKpos, fun c₁ c₂ h1 h2 hmem t ht => ?_⟩
  have hlip : ∀ p q, p ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) R →
      q ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) R → ‖Φ p - Φ q‖ ≤ K * ‖p - q‖ := by
    intro p q hp hq
    exact (convex_closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) R).norm_image_sub_le_of_norm_fderiv_le
      (fun z _ => hΦ.differentiable (by simp) z)
      (fun z hz => le_trans (hp₀ hz) (by dsimp [K]; linarith)) hq hp
  set z : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun τ => (c₁ τ, cvel c₁ τ) - (c₂ τ, cvel c₂ τ)
  set φ : ℝ → ℝ := fun τ => ‖z τ‖
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    have hdiff : ∀ τ ∈ Set.Icc (0 : ℝ) 1, DifferentiableAt ℝ z τ := fun τ hτ =>
      ((satisfiesEL_ode G h1 hτ).sub (satisfiesEL_ode G h2 hτ)).differentiableAt
    exact continuous_norm.comp_continuousOn
      (fun τ hτ => (hdiff τ hτ).continuousAt.continuousWithinAt)
  have hint_ineq : ∀ τ ∈ Set.Icc (0 : ℝ) 1,
      φ τ ≤ φ 0 + K * ∫ s in (0 : ℝ)..τ, φ s := by
    intro τ hτ
    have hzd : ∀ s ∈ Set.Icc (0 : ℝ) τ, HasDerivAt z (Φ (c₁ s, cvel c₁ s) - Φ (c₂ s, cvel c₂ s)) s :=
      fun s hs => (satisfiesEL_ode G h1 ⟨hs.1, le_trans hs.2 hτ.2⟩).sub
        (satisfiesEL_ode G h2 ⟨hs.1, le_trans hs.2 hτ.2⟩)
    have hzf_cont : ContinuousOn (fun s => Φ (c₁ s, cvel c₁ s) - Φ (c₂ s, cvel c₂ s))
        (Set.Icc 0 1) := by
      have hc1z : ContinuousOn (fun s => (c₁ s, cvel c₁ s)) (Set.Icc 0 1) :=
        fun s hs => (satisfiesEL_ode G h1 hs).continuousAt.continuousWithinAt
      have hc2z : ContinuousOn (fun s => (c₂ s, cvel c₂ s)) (Set.Icc 0 1) :=
        fun s hs => (satisfiesEL_ode G h2 hs).continuousAt.continuousWithinAt
      exact (hΦ.continuous.comp_continuousOn hc1z).sub (hΦ.continuous.comp_continuousOn hc2z)
    have hftc : z τ - z 0 = ∫ s in (0 : ℝ)..τ, (Φ (c₁ s, cvel c₁ s) - Φ (c₂ s, cvel c₂ s)) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => by rw [Set.uIcc_of_le hτ.1] at hs; exact hzd s hs)
        ((hzf_cont.mono (fun s hs => by
          rw [Set.uIcc_of_le hτ.1] at hs
          exact ⟨hs.1, le_trans hs.2 hτ.2⟩)).intervalIntegrable)).symm
    have h1' : ‖z τ‖ ≤ ‖z 0‖ + ‖z τ - z 0‖ := by
      simpa using norm_add_le (z 0) (z τ - z 0)
    have h2' : ‖∫ s in (0 : ℝ)..τ, (Φ (c₁ s, cvel c₁ s) - Φ (c₂ s, cvel c₂ s))‖ ≤
        ∫ s in (0 : ℝ)..τ, K * φ s := by
      refine intervalIntegral.norm_integral_le_of_norm_le hτ.1 ?_
        (((hφ_cont.const_mul K).mono (fun s hs => by
          rw [Set.uIcc_of_le hτ.1] at hs; exact ⟨hs.1, le_trans hs.2 hτ.2⟩)).intervalIntegrable)
      exact Filter.Eventually.of_forall fun s hs =>
        hlip _ _ (hmem s ⟨le_of_lt hs.1, le_trans hs.2 hτ.2⟩).1
          (hmem s ⟨le_of_lt hs.1, le_trans hs.2 hτ.2⟩).2
    rw [intervalIntegral.integral_const_mul] at h2'
    rw [hftc] at h1'
    exact le_trans h1' (add_le_add_right h2' _)
  exact gronwall_scalar hKpos hφ_cont hint_ineq ht

/-- Gronwall stability on `[0, u]` (`u ∈ [0, 1]`) inside `closedBall 0 R`. -/
private lemma satisfiesEL_gronwall_upto (G : FlatMetric) (R : ℝ) (hR : 0 ≤ R) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (u : ℝ), u ∈ Set.Icc (0 : ℝ) 1 → ∀ c₁ c₂ : ℝ → ℝ × ℝ,
      SatisfiesEL G c₁ → SatisfiesEL G c₂ →
      (∀ t ∈ Set.Icc (0 : ℝ) u,
        (c₁ t, cvel c₁ t) ∈ Metric.closedBall 0 R ∧
        (c₂ t, cvel c₂ t) ∈ Metric.closedBall 0 R) →
      ∀ t ∈ Set.Icc (0 : ℝ) u,
        ‖(c₁ t, cvel c₁ t) - (c₂ t, cvel c₂ t)‖ ≤
          Real.exp (K * t) * ‖(c₁ 0, cvel c₁ 0) - (c₂ 0, cvel c₂ 0)‖ := by
  set Φ : (ℝ × ℝ) × (ℝ × ℝ) → (ℝ × ℝ) × (ℝ × ℝ) := fun p => (p.2, accel G p)
  have hΦ : ContDiff ℝ ∞ Φ := contDiff_snd.prodMk (contDiff_accel G)
  obtain ⟨p₀, _, hp₀⟩ := (isCompact_closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) R).exists_isMaxOn
    ⟨0, Metric.mem_closedBall_self hR⟩
    (continuous_norm.comp (hΦ.fderiv_right (m := ∞) (by simp)).continuous).continuousOn
  set K : ℝ := ‖fderiv ℝ Φ p₀‖ + 1
  have hKpos : 0 < K := by dsimp [K]; positivity
  refine ⟨K, le_of_lt hKpos, fun u hu c₁ c₂ h1 h2 hmem t ht => ?_⟩
  have hlip : ∀ p q, p ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) R →
      q ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) R → ‖Φ p - Φ q‖ ≤ K * ‖p - q‖ :=
    fun p q hp hq =>
      (convex_closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) R).norm_image_sub_le_of_norm_fderiv_le
        (fun z _ => hΦ.differentiable (by simp) z)
        (fun z hz => le_trans (hp₀ hz) (by dsimp [K]; linarith)) hq hp
  set z : ℝ → (ℝ × ℝ) × (ℝ × ℝ) := fun τ => (c₁ τ, cvel c₁ τ) - (c₂ τ, cvel c₂ τ)
  set φ : ℝ → ℝ := fun τ => ‖z (min u τ)‖
  have hz_cont : ContinuousOn z (Set.Icc 0 1) := fun r hr =>
    ((satisfiesEL_ode G h1 hr).sub (satisfiesEL_ode G h2 hr)).continuousAt.continuousWithinAt
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) :=
    continuous_norm.comp_continuousOn (hz_cont.comp
      ((continuous_const.min continuous_id).continuousOn)
      (fun τ hτ => ⟨le_min hu.1 hτ.1, le_trans (min_le_left _ _) hu.2⟩))
  have hint_ineq : ∀ τ ∈ Set.Icc (0 : ℝ) 1, φ τ ≤ φ 0 + K * ∫ s in (0 : ℝ)..τ, φ s := by
    intro τ hτ
    set τ' := min u τ
    have hτ' : τ' ∈ Set.Icc (0 : ℝ) u := ⟨le_min hu.1 hτ.1, min_le_left _ _⟩
    have hzd : ∀ s ∈ Set.Icc (0 : ℝ) τ',
        HasDerivAt z (Φ (c₁ s, cvel c₁ s) - Φ (c₂ s, cvel c₂ s)) s :=
      fun s hs => (satisfiesEL_ode G h1 ⟨hs.1, le_trans hs.2 (le_trans hτ'.2 hu.2)⟩).sub
        (satisfiesEL_ode G h2 ⟨hs.1, le_trans hs.2 (le_trans hτ'.2 hu.2)⟩)
    have hzf_cont : ContinuousOn (fun s => Φ (c₁ s, cvel c₁ s) - Φ (c₂ s, cvel c₂ s))
        (Set.Icc 0 1) :=
      (hΦ.continuous.comp_continuousOn
        (fun s hs => (satisfiesEL_ode G h1 hs).continuousAt.continuousWithinAt)).sub
      (hΦ.continuous.comp_continuousOn
        (fun s hs => (satisfiesEL_ode G h2 hs).continuousAt.continuousWithinAt))
    have hftc : z τ' - z 0 = ∫ s in (0 : ℝ)..τ', (Φ (c₁ s, cvel c₁ s) - Φ (c₂ s, cvel c₂ s)) :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun s hs => by rw [Set.uIcc_of_le hτ'.1] at hs; exact hzd s hs)
        ((hzf_cont.mono (fun s hs => by
          rw [Set.uIcc_of_le hτ'.1] at hs
          exact ⟨hs.1, le_trans hs.2 (le_trans hτ'.2 hu.2)⟩)).intervalIntegrable)).symm
    have h1' : ‖z τ'‖ ≤ ‖z 0‖ + ‖z τ' - z 0‖ := by simpa using norm_add_le (z 0) (z τ' - z 0)
    have h2' : ‖∫ s in (0 : ℝ)..τ', (Φ (c₁ s, cvel c₁ s) - Φ (c₂ s, cvel c₂ s))‖ ≤
        ∫ s in (0 : ℝ)..τ', K * φ s := by
      refine intervalIntegral.norm_integral_le_of_norm_le hτ'.1 ?_
        (((hφ_cont.const_mul K).mono (fun s hs => by
          rw [Set.uIcc_of_le hτ'.1] at hs
          exact ⟨hs.1, le_trans hs.2 (le_trans hτ'.2 hu.2)⟩)).intervalIntegrable)
      exact Filter.Eventually.of_forall fun s hs => by
        have hsu : s ≤ u := le_trans hs.2 hτ'.2
        dsimp [φ]; rw [min_eq_right hsu]
        exact hlip _ _ (hmem s ⟨le_of_lt hs.1, hsu⟩).1 (hmem s ⟨le_of_lt hs.1, hsu⟩).2
    have h3' : (∫ s in (0 : ℝ)..τ', φ s) ≤ ∫ s in (0 : ℝ)..τ, φ s := by
      have hi1 : IntervalIntegrable φ MeasureTheory.volume 0 τ' :=
        (hφ_cont.mono (fun s hs => by
          rw [Set.uIcc_of_le hτ'.1] at hs
          exact ⟨hs.1, le_trans hs.2 (le_trans (min_le_right u τ) hτ.2)⟩)).intervalIntegrable
      have hi2 : IntervalIntegrable φ MeasureTheory.volume τ' τ :=
        (hφ_cont.mono (fun s hs => by
          rw [Set.uIcc_of_le (min_le_right u τ)] at hs
          exact ⟨le_trans hτ'.1 hs.1, le_trans hs.2 hτ.2⟩)).intervalIntegrable
      have hsp := (intervalIntegral.integral_add_adjacent_intervals hi1 hi2).symm
      have hnn : 0 ≤ ∫ s in τ'..τ, φ s :=
        intervalIntegral.integral_nonneg (min_le_right u τ) (fun s _ => norm_nonneg _)
      linarith
    rw [intervalIntegral.integral_const_mul] at h2'
    have hφ0 : φ 0 = ‖z 0‖ := by dsimp [φ]; rw [min_eq_right hu.1]
    change ‖z τ'‖ ≤ φ 0 + K * ∫ s in (0 : ℝ)..τ, φ s
    rw [hftc] at h1'; rw [hφ0]
    exact le_trans h1' (add_le_add_right (le_trans h2' (mul_le_mul_of_nonneg_left h3'
      (le_of_lt hKpos))) _)
  have hres := gronwall_scalar hKpos hφ_cont hint_ineq ⟨ht.1, le_trans ht.2 hu.2⟩
  dsimp [φ] at hres
  rwa [min_eq_right ht.2, min_eq_right hu.1] at hres

/-- Uniqueness of flat Euler-Lagrange geodesics with given `(c 0, cvel c 0)`. -/
private lemma satisfiesEL_unique (G : FlatMetric) {c₁ c₂ : ℝ → ℝ × ℝ}
    (h1 : SatisfiesEL G c₁) (h2 : SatisfiesEL G c₂)
    (hx : c₁ 0 = c₂ 0) (hv : cvel c₁ 0 = cvel c₂ 0) :
    ∀ t ∈ Set.Icc (0 : ℝ) 1, c₁ t = c₂ t ∧ cvel c₁ t = cvel c₂ t := by
  have hcont1 : ContinuousOn (fun t => ‖(c₁ t, cvel c₁ t)‖) (Set.Icc 0 1) :=
    continuous_norm.comp_continuousOn
      (fun t ht => (satisfiesEL_ode G h1 ht).continuousAt.continuousWithinAt)
  have hcont2 : ContinuousOn (fun t => ‖(c₂ t, cvel c₂ t)‖) (Set.Icc 0 1) :=
    continuous_norm.comp_continuousOn
      (fun t ht => (satisfiesEL_ode G h2 ht).continuousAt.continuousWithinAt)
  obtain ⟨t₁, _, ht₁⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont1
  obtain ⟨t₂, _, ht₂⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hcont2
  set R : ℝ := max ‖(c₁ t₁, cvel c₁ t₁)‖ ‖(c₂ t₂, cvel c₂ t₂)‖
  obtain ⟨K, _, hgr⟩ := satisfiesEL_gronwall G R (le_max_of_le_left (norm_nonneg _))
  intro t ht
  have hle := hgr c₁ c₂ h1 h2 (fun s hs =>
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact le_trans (ht₁ hs) (le_max_left _ _),
     by rw [Metric.mem_closedBall, dist_zero_right]; exact le_trans (ht₂ hs) (le_max_right _ _)⟩) t ht
  rw [hx, hv, sub_self, norm_zero, mul_zero] at hle
  have heq : (c₁ t, cvel c₁ t) = (c₂ t, cvel c₂ t) :=
    sub_eq_zero.1 (norm_le_zero_iff.1 hle)
  exact ⟨congrArg Prod.fst heq, congrArg Prod.snd heq⟩

/-- Rescaling `t ↦ c (u * t)` of a flat Euler-Lagrange geodesic for `u ∈ [0, 1]`. -/
private lemma satisfiesEL_rescale (G : FlatMetric) {c : ℝ → ℝ × ℝ}
    (hel : SatisfiesEL G c) {u : ℝ} (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    SatisfiesEL G (fun t => c (u * t)) ∧
      cvel (fun t => c (u * t)) 0 = u • cvel c 0 := by
  set cu : ℝ → ℝ × ℝ := fun t => c (u * t)
  have hc1 : ContDiff ℝ ∞ (fun t => (c t).1) := contDiff_fst.comp hel.1
  have hc2 : ContDiff ℝ ∞ (fun t => (c t).2) := contDiff_snd.comp hel.1
  have hvel : ∀ t : ℝ, cvel cu t = u • cvel c (u * t) := by
    intro t
    have hd1 : HasDerivAt (fun τ => (c (u * τ)).1) ((cvel c (u * t)).1 * u) t :=
      (hc1.differentiable (by simp) (u * t)).hasDerivAt.comp t
        (((hasDerivAt_id t).const_mul u).congr_deriv (by ring))
    have hd2 : HasDerivAt (fun τ => (c (u * τ)).2) ((cvel c (u * t)).2 * u) t :=
      (hc2.differentiable (by simp) (u * t)).hasDerivAt.comp t
        (((hasDerivAt_id t).const_mul u).congr_deriv (by ring))
    ext
    · change deriv (fun τ => (c (u * τ)).1) t = u * (cvel c (u * t)).1
      rw [hd1.deriv, mul_comm]
    · change deriv (fun τ => (c (u * τ)).2) t = u * (cvel c (u * t)).2
      rw [hd2.deriv, mul_comm]
  have hmom1 : mom1 G cu = fun t => u * mom1 G c (u * t) := by
    ext t; unfold mom1; rw [hvel t]; dsimp [cu]; ring
  have hmom2 : mom2 G cu = fun t => u * mom2 G c (u * t) := by
    ext t; unfold mom2; rw [hvel t]; dsimp [cu]; ring
  have hv1 : ContDiff ℝ ∞ (fun τ => (cvel c τ).1) := by
    rw [contDiff_infty]; intro m
    exact (hc1.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
  have hv2 : ContDiff ℝ ∞ (fun τ => (cvel c τ).2) := by
    rw [contDiff_infty]; intro m
    exact (hc2.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
  have hm1s : ContDiff ℝ ∞ (mom1 G c) :=
    ((G.smooth11.comp hel.1).mul hv1).add ((G.smooth12.comp hel.1).mul hv2)
  have hm2s : ContDiff ℝ ∞ (mom2 G c) :=
    ((G.smooth12.comp hel.1).mul hv1).add ((G.smooth22.comp hel.1).mul hv2)
  refine ⟨⟨hel.1.comp (contDiff_const.mul contDiff_id), fun t ht => ?_⟩, ?_⟩
  · have hut : u * t ∈ Set.Icc (0 : ℝ) 1 :=
      ⟨mul_nonneg hu.1 ht.1, mul_le_one₀ hu.2 ht.1 ht.2⟩
    obtain ⟨he1, he2⟩ := hel.2 (u * t) hut
    have hd1 : deriv (mom1 G cu) t = u ^ 2 * deriv (mom1 G c) (u * t) := by
      rw [hmom1]
      have h : HasDerivAt (fun τ => u * mom1 G c (u * τ)) (u * (deriv (mom1 G c) (u * t) * u)) t :=
        ((hm1s.differentiable (by simp) (u * t)).hasDerivAt.comp t
          (((hasDerivAt_id t).const_mul u).congr_deriv (mul_one u))).const_mul u
      rw [h.deriv]; ring
    have hd2 : deriv (mom2 G cu) t = u ^ 2 * deriv (mom2 G c) (u * t) := by
      rw [hmom2]
      have h : HasDerivAt (fun τ => u * mom2 G c (u * τ)) (u * (deriv (mom2 G c) (u * t) * u)) t :=
        ((hm2s.differentiable (by simp) (u * t)).hasDerivAt.comp t
          (((hasDerivAt_id t).const_mul u).congr_deriv (mul_one u))).const_mul u
      rw [h.deriv]; ring
    refine ⟨?_, ?_⟩
    · rw [hd1, hvel t]; dsimp [cu]; unfold qforce1 at he1 ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; nlinarith
    · rw [hd2, hvel t]; dsimp [cu]; unfold qforce2 at he2 ⊢
      simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; nlinarith
  · simpa using hvel 0

/-- Time reversal `t ↦ c (1 - t)` of a flat Euler-Lagrange geodesic. -/
private lemma satisfiesEL_reverse (G : FlatMetric) {c : ℝ → ℝ × ℝ}
    (hel : SatisfiesEL G c) :
    SatisfiesEL G (fun t => c (1 - t)) ∧
      cvel (fun t => c (1 - t)) 0 = -cvel c 1 := by
  set cr : ℝ → ℝ × ℝ := fun t => c (1 - t)
  have hc1 : ContDiff ℝ ∞ (fun t => (c t).1) := contDiff_fst.comp hel.1
  have hc2 : ContDiff ℝ ∞ (fun t => (c t).2) := contDiff_snd.comp hel.1
  have hvel : ∀ t : ℝ, cvel cr t = -cvel c (1 - t) := by
    intro t
    have hd1 : HasDerivAt (fun τ => (c (1 - τ)).1) ((cvel c (1 - t)).1 * (-1)) t :=
      (hc1.differentiable (by simp) (1 - t)).hasDerivAt.comp t
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring))
    have hd2 : HasDerivAt (fun τ => (c (1 - τ)).2) ((cvel c (1 - t)).2 * (-1)) t :=
      (hc2.differentiable (by simp) (1 - t)).hasDerivAt.comp t
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring))
    ext
    · change deriv (fun τ => (c (1 - τ)).1) t = -(cvel c (1 - t)).1
      linarith [hd1.deriv]
    · change deriv (fun τ => (c (1 - τ)).2) t = -(cvel c (1 - t)).2
      linarith [hd2.deriv]
  have hmom1 : mom1 G cr = fun t => -mom1 G c (1 - t) := by
    ext t; unfold mom1; rw [hvel t]; dsimp [cr]; ring
  have hmom2 : mom2 G cr = fun t => -mom2 G c (1 - t) := by
    ext t; unfold mom2; rw [hvel t]; dsimp [cr]; ring
  have hv1 : ContDiff ℝ ∞ (fun τ => (cvel c τ).1) := by
    rw [contDiff_infty]; intro m
    exact (hc1.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
  have hv2 : ContDiff ℝ ∞ (fun τ => (cvel c τ).2) := by
    rw [contDiff_infty]; intro m
    exact (hc2.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
  have hm1s : ContDiff ℝ ∞ (mom1 G c) :=
    ((G.smooth11.comp hel.1).mul hv1).add ((G.smooth12.comp hel.1).mul hv2)
  have hm2s : ContDiff ℝ ∞ (mom2 G c) :=
    ((G.smooth12.comp hel.1).mul hv1).add ((G.smooth22.comp hel.1).mul hv2)
  refine ⟨⟨hel.1.comp (contDiff_const.sub contDiff_id), fun t ht => ?_⟩, by simpa using hvel 0⟩
  obtain ⟨he1, he2⟩ := hel.2 (1 - t) ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd1 : deriv (mom1 G cr) t = deriv (mom1 G c) (1 - t) := by
    rw [hmom1]
    have h : HasDerivAt (fun τ => -mom1 G c (1 - τ)) (-(deriv (mom1 G c) (1 - t) * (-1))) t :=
      ((hm1s.differentiable (by simp) (1 - t)).hasDerivAt.comp t
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring))).neg
    rw [h.deriv]; ring
  have hd2 : deriv (mom2 G cr) t = deriv (mom2 G c) (1 - t) := by
    rw [hmom2]
    have h : HasDerivAt (fun τ => -mom2 G c (1 - τ)) (-(deriv (mom2 G c) (1 - t) * (-1))) t :=
      ((hm2s.differentiable (by simp) (1 - t)).hasDerivAt.comp t
        (((hasDerivAt_const t (1 : ℝ)).sub (hasDerivAt_id t)).congr_deriv (by ring))).neg
    rw [h.deriv]; ring
  refine ⟨?_, ?_⟩
  · rw [hd1, hvel t]; dsimp [cr]; unfold qforce1 at he1 ⊢
    change 2 * _ = _ * (-(cvel c (1 - t)).1) ^ 2 + 2 * _ * (-(cvel c (1 - t)).1) * (-(cvel c (1 - t)).2) + _ * (-(cvel c (1 - t)).2) ^ 2; linarith
  · rw [hd2, hvel t]; dsimp [cr]; unfold qforce2 at he2 ⊢
    change 2 * _ = _ * (-(cvel c (1 - t)).1) ^ 2 + 2 * _ * (-(cvel c (1 - t)).1) * (-(cvel c (1 - t)).2) + _ * (-(cvel c (1 - t)).2) ^ 2; linarith

/-- Gauss's lemma in flat `ℝ²` coordinates for a smooth lifted exponential map `E`. -/
private lemma flat_gauss_lemma (G : FlatMetric) (x₀ : ℝ × ℝ) {r : ℝ} (_hr : 0 < r)
    {E : ℝ × ℝ → ℝ × ℝ}
    (hEsmooth : ContDiffOn ℝ ∞ E {v | fQuad G x₀ v < r ^ 2})
    (hEgeo : ∀ v, fQuad G x₀ v < r ^ 2 → ∃ c : ℝ → ℝ × ℝ,
      SatisfiesEL G c ∧ c 0 = x₀ ∧ cvel c 0 = v ∧ c 1 = E v)
    {v : ℝ × ℝ} (hv : fQuad G x₀ v < r ^ 2) (w : ℝ × ℝ) :
    fBilin G (E v) (fderiv ℝ E v v) (fderiv ℝ E v w) = fBilin G x₀ v w := by
  set U : Set (ℝ × ℝ) := {u | fQuad G x₀ u < r ^ 2}
  have hUopen : IsOpen U := isOpen_lt (continuous_fQuad_snd G x₀) continuous_const
  -- Pick `ε ∈ (0, 1/2)` and `δ > 0` so `(1 + 2ε) • (v + s • w) ∈ U` for `|s| < 2δ`
  have hmap_cont : Continuous (fun p : ℝ × ℝ => p.1 • (v + p.2 • w)) :=
    continuous_fst.smul (continuous_const.add (continuous_snd.smul continuous_const))
  have h10 : (1, (0 : ℝ)) ∈ (fun p : ℝ × ℝ => p.1 • (v + p.2 • w)) ⁻¹' U := by
    change fQuad G x₀ ((1 : ℝ) • (v + (0 : ℝ) • w)) < r ^ 2; simpa using hv
  obtain ⟨δ₀, hδ₀, hball⟩ := Metric.isOpen_iff.1 (hUopen.preimage hmap_cont) (1, 0) h10
  set δ : ℝ := min (δ₀ / 4) (1 / 4)
  have hδ : 0 < δ := lt_min (by positivity) (by norm_num)
  have hmemU : ∀ s t : ℝ, |s| ≤ δ → -δ ≤ t → t ≤ 1 + δ → t • (v + s • w) ∈ U := by
    intro s t hs ht1 ht2
    by_cases ht : |t| ≤ 1
    · have hvw : v + s • w ∈ U := by
        have hmem := hball (show dist ((1 : ℝ), s) (1, 0) < δ₀ by
          rw [Prod.dist_eq]; simp only [dist_self, Real.dist_eq, sub_zero, max_eq_right (abs_nonneg s)]
          linarith [min_le_left (δ₀ / 4) (1 / 4)])
        simpa using hmem
      change fQuad G x₀ (t • (v + s • w)) < r ^ 2
      have hsc : fQuad G x₀ (t • (v + s • w)) = t ^ 2 * fQuad G x₀ (v + s • w) := by
        simp only [fQuad_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hsc]
      have ht2' : t ^ 2 ≤ 1 := by rw [← sq_abs]; nlinarith [abs_nonneg t]
      have hnn : 0 ≤ fQuad G x₀ (v + s • w) := fQuad_nonneg G x₀ _
      have hlt : fQuad G x₀ (v + s • w) < r ^ 2 := hvw
      nlinarith
    · push Not at ht
      have htp : 1 < t := by
        have : -(1 / 4 : ℝ) ≤ t := by linarith [min_le_right (δ₀ / 4) (1 / 4)]
        rcases lt_or_ge t 0 with hn | hp
        · rw [abs_of_neg hn] at ht; linarith
        · rw [abs_of_nonneg hp] at ht; exact ht
      exact hball (show dist (t, s) (1, 0) < δ₀ by
        rw [Prod.dist_eq, max_lt_iff]
        simp only [Real.dist_eq, sub_zero]
        have := min_le_left (δ₀ / 4) (1 / 4)
        exact ⟨by rw [abs_of_pos (by linarith)]; linarith, by linarith⟩)
  -- Cut off `(s, t) ↦ E (t • (v + s • w))` outside `[-δ, δ] × [-δ, 1 + δ]` to make globally `C^∞`!
  set cutS : ℝ → ℝ := fun s =>
    s * Real.smoothTransition ((s + δ) / (δ / 2)) * Real.smoothTransition ((δ - s) / (δ / 2))
  set cutT : ℝ → ℝ := fun t =>
    t * Real.smoothTransition ((t + δ) / (δ / 2)) * Real.smoothTransition ((1 + δ - t) / (δ / 2))
  have hcutS_smooth : ContDiff ℝ ∞ cutS :=
    (contDiff_id.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const _))).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hcutT_smooth : ContDiff ℝ ∞ cutT :=
    (contDiff_id.mul (Real.smoothTransition.contDiff.comp
      ((contDiff_id.add contDiff_const).div_const _))).mul
    (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))
  have hcutS_id : ∀ s, |s| ≤ δ / 2 → cutS s = s := by
    intro s hs; rw [abs_le] at hs; dsimp [cutS]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδ)).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδ)).2 (by linarith))]
    ring
  have hcutT_id : ∀ t, -(δ / 2) ≤ t → t ≤ 1 + δ / 2 → cutT t = t := by
    intro t h1 h2; dsimp [cutT]
    rw [Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδ)).2 (by linarith)),
      Real.smoothTransition.one_of_one_le ((one_le_div (half_pos hδ)).2 (by linarith))]
    ring
  have hcutS_range : ∀ s, |cutS s| ≤ δ := by
    intro s
    by_cases h : |s| ≤ δ
    · have h1 := Real.smoothTransition.nonneg ((s + δ) / (δ / 2))
      have h2 := Real.smoothTransition.le_one ((s + δ) / (δ / 2))
      have h3 := Real.smoothTransition.nonneg ((δ - s) / (δ / 2))
      have h4 := Real.smoothTransition.le_one ((δ - s) / (δ / 2))
      dsimp [cutS]; rw [abs_mul, abs_mul, abs_of_nonneg h1, abs_of_nonneg h3]
      calc |s| * _ * _ ≤ |s| * 1 * 1 := by gcongr
        _ = |s| := by ring
        _ ≤ δ := h
    · have hz : cutS s = 0 := by
        dsimp [cutS]
        rcases lt_or_ge s (-δ) with hlt | hge
        · rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
            (by linarith) (by linarith)), mul_zero, zero_mul]
        · have hgt : δ < s := by
            by_contra hle; exact h (abs_le.2 ⟨hge, le_of_not_gt hle⟩)
          have hz2 : Real.smoothTransition ((δ - s) / (δ / 2)) = 0 :=
            Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
              (by linarith) (by linarith))
          rw [hz2, mul_zero]
      rw [hz, abs_zero]; exact le_of_lt hδ
  have hcutT_range : ∀ t, -δ ≤ cutT t ∧ cutT t ≤ 1 + δ := by
    intro t
    have h1 := Real.smoothTransition.nonneg ((t + δ) / (δ / 2))
    have h2 := Real.smoothTransition.le_one ((t + δ) / (δ / 2))
    have h3 := Real.smoothTransition.nonneg ((1 + δ - t) / (δ / 2))
    have h4 := Real.smoothTransition.le_one ((1 + δ - t) / (δ / 2))
    by_cases ha : t < -δ
    · have hz : cutT t = 0 := by
        dsimp [cutT]
        rw [Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
          (by linarith) (by linarith)), mul_zero, zero_mul]
      rw [hz]; exact ⟨by linarith, by linarith⟩
    · by_cases hb : 1 + δ < t
      · have hz : cutT t = 0 := by
          dsimp [cutT]
          have hz2 : Real.smoothTransition ((1 + δ - t) / (δ / 2)) = 0 :=
            Real.smoothTransition.zero_of_nonpos (div_nonpos_of_nonpos_of_nonneg
              (by linarith) (by linarith))
          rw [hz2, mul_zero]
        rw [hz]; exact ⟨by linarith, by linarith⟩
      · have hprod_nn : 0 ≤ Real.smoothTransition ((t + δ) / (δ / 2)) *
            Real.smoothTransition ((1 + δ - t) / (δ / 2)) := mul_nonneg h1 h3
        have hprod_le : Real.smoothTransition ((t + δ) / (δ / 2)) *
            Real.smoothTransition ((1 + δ - t) / (δ / 2)) ≤ 1 := mul_le_one₀ h2 h3 h4
        dsimp [cutT]; rw [mul_assoc]
        rcases lt_or_ge t 0 with hneg | hnn
        · exact ⟨by nlinarith, le_trans (mul_nonpos_of_nonpos_of_nonneg (le_of_lt hneg) hprod_nn)
            (by linarith)⟩
        · exact ⟨le_trans (by linarith) (mul_nonneg hnn hprod_nn), by nlinarith⟩
  set arg : ℝ × ℝ → ℝ × ℝ := fun p => cutT p.2 • (v + cutS p.1 • w)
  have harg_smooth : ContDiff ℝ ∞ arg :=
    (hcutT_smooth.comp contDiff_snd).smul
      (contDiff_const.add ((hcutS_smooth.comp contDiff_fst).smul contDiff_const))
  have harg_mem : ∀ p, arg p ∈ U := fun p =>
    hmemU (cutS p.1) (cutT p.2) (hcutS_range p.1) (hcutT_range p.2).1 (hcutT_range p.2).2
  set C : ℝ × ℝ → ℝ × ℝ := fun p => E (arg p)
  have hC_smooth : ContDiff ℝ ∞ C :=
    hEsmooth.comp_contDiff harg_smooth harg_mem
  -- For `|s| < δ/2`, `t ↦ C (s, t)` equals `c_{v + s•w} t` on `[0, 1]`!
  have hE_eq_geo : ∀ u ∈ U, ∀ c : ℝ → ℝ × ℝ,
      SatisfiesEL G c → c 0 = x₀ → cvel c 0 = u →
      ∀ t ∈ Set.Icc (0 : ℝ) 1, E (t • u) = c t := by
    intro u hu c hc hc0 hcv t ht
    have htu : t • u ∈ U := by
      change fQuad G x₀ (t • u) < r ^ 2
      have hsc : fQuad G x₀ (t • u) = t ^ 2 * fQuad G x₀ u := by
        simp only [fQuad_eq, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hsc]
      have ht2 : t ^ 2 ≤ 1 := by nlinarith [ht.1, ht.2]
      have hlt : fQuad G x₀ u < r ^ 2 := hu
      nlinarith [fQuad_nonneg G x₀ u]
    obtain ⟨ct, hct, hct0, hctv, hct1⟩ := hEgeo (t • u) htu
    obtain ⟨hresc, hrescv⟩ := satisfiesEL_rescale G hc ht
    have hun := satisfiesEL_unique G hct hresc
      (by show ct 0 = c (t * 0); rw [hct0, mul_zero, hc0]) (by rw [hctv, hrescv, hcv]) 1 ⟨zero_le_one, le_rfl⟩
    rw [← hct1, hun.1, mul_one]
  -- Evaluate energy for `|s| < δ/2`: equals `fQuad G x₀ (v + s • w)`!
  have henergy_eq : ∀ s : ℝ, |s| < δ / 2 →
      (∫ t in (0 : ℝ)..1, fQuad G (C (s, t)) (cvel (fun τ => C (s, τ)) t)) =
        fQuad G x₀ (v + s • w) := by
    intro s hs
    have hu : v + s • w ∈ U := by
      have hm := hmemU s 1 (le_trans (le_of_lt hs) (by linarith)) (by linarith) (by linarith)
      simpa using hm
    obtain ⟨cs, hcs, hcs0, hcsv, _⟩ := hEgeo (v + s • w) hu
    have hC_cs : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        C (s, t) = cs t ∧ cvel (fun τ => C (s, τ)) t = cvel cs t := by
      intro t ht
      have hcs_eq : ∀ τ ∈ Set.Icc (0 : ℝ) 1, C (s, τ) = cs τ := by
        intro τ hτ
        dsimp [C, arg]
        rw [hcutS_id s (le_of_lt hs), hcutT_id τ (by linarith [hτ.1]) (by linarith [hτ.2])]
        exact hE_eq_geo (v + s • w) hu cs hcs hcs0 hcsv τ hτ
      refine ⟨hcs_eq t ht, ?_⟩
      -- Agree on `[0, 1]`, so `derivWithin` on `[0, 1]` agrees, and both are differentiable!
      have hCτ : Differentiable ℝ (fun τ => C (s, τ)) :=
        (hC_smooth.comp (contDiff_const.prodMk contDiff_id)).differentiable (by simp)
      have hcsτ : Differentiable ℝ cs := hcs.1.differentiable (by simp)
      have hu1 : UniqueDiffWithinAt ℝ (Set.Icc 0 1) t := uniqueDiffOn_Icc zero_lt_one t ht
      have hd1 : deriv (fun τ => (C (s, τ)).1) t = deriv (fun τ => (cs τ).1) t := by
        rw [← (hCτ t).fst.hasDerivAt.hasDerivWithinAt.derivWithin hu1,
          ← (hcsτ t).fst.hasDerivAt.hasDerivWithinAt.derivWithin hu1]
        exact derivWithin_congr (fun τ hτ => congrArg Prod.fst (hcs_eq τ hτ))
          (congrArg Prod.fst (hcs_eq t ht))
      have hd2 : deriv (fun τ => (C (s, τ)).2) t = deriv (fun τ => (cs τ).2) t := by
        rw [← (hCτ t).snd.hasDerivAt.hasDerivWithinAt.derivWithin hu1,
          ← (hcsτ t).snd.hasDerivAt.hasDerivWithinAt.derivWithin hu1]
        exact derivWithin_congr (fun τ hτ => congrArg Prod.snd (hcs_eq τ hτ))
          (congrArg Prod.snd (hcs_eq t ht))
      exact Prod.ext hd1 hd2
    calc (∫ t in (0 : ℝ)..1, fQuad G (C (s, t)) (cvel (fun τ => C (s, τ)) t))
        = ∫ _ in (0 : ℝ)..1, fQuad G x₀ (v + s • w) := by
          refine intervalIntegral.integral_congr (fun t ht => ?_)
          rw [Set.uIcc_of_le zero_le_one] at ht
          obtain ⟨h1, h2⟩ := hC_cs t ht
          rw [h1, h2, satisfiesEL_const_speed G hcs ht, hcs0, hcsv]
      _ = fQuad G x₀ (v + s • w) := by simp
  -- Way 1: derivative at `s = 0` is `2 * fBilin G x₀ v w`
  have hway1 : HasDerivAt (fun s => ∫ t in (0 : ℝ)..1,
      fQuad G (C (s, t)) (cvel (fun τ => C (s, τ)) t)) (2 * fBilin G x₀ v w) 0 := by
    have hpoly : HasDerivAt (fun s : ℝ => fQuad G x₀ (v + s • w)) (2 * fBilin G x₀ v w) 0 := by
      have hfun : (fun s : ℝ => fQuad G x₀ (v + s • w)) = fun s =>
          fQuad G x₀ v + s * (2 * fBilin G x₀ v w) + s ^ 2 * fQuad G x₀ w := by
        ext s; unfold fQuad fBilin
        simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      rw [hfun]
      have h1 := ((hasDerivAt_id (0 : ℝ)).mul_const (2 * fBilin G x₀ v w)).const_add (fQuad G x₀ v)
      have h2 := ((hasDerivAt_id (0 : ℝ)).pow 2).mul_const (fQuad G x₀ w)
      exact (h1.add h2).congr_deriv (by simp [id])
    refine hpoly.congr_of_eventuallyEq ?_
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ)] with s hs
    rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
    exact henergy_eq s hs
  -- Way 2: first variation of energy gives `2 * fBilin G (E v) (fderiv ℝ E v v) (fderiv ℝ E v w)`
  have hway2 := energy_first_variation G hC_smooth
  obtain ⟨cv, hcv, hcv0, hcvv, hcv1⟩ := hEgeo v hv
  set c0 : ℝ → ℝ × ℝ := fun t => C (0, t)
  set η0 : ℝ → ℝ × ℝ := fun t =>
    (deriv (fun s => (C (s, t)).1) 0, deriv (fun s => (C (s, t)).2) 0)
  have hc0_eq : ∀ t ∈ Set.Icc (0 : ℝ) 1, c0 t = cv t ∧ cvel c0 t = cvel cv t ∧
      deriv (mom1 G c0) t = deriv (mom1 G cv) t ∧ deriv (mom2 G c0) t = deriv (mom2 G cv) t := by
    have hpt : ∀ τ ∈ Set.Icc (-(δ / 2)) (1 + δ / 2), c0 τ = E (τ • v) := by
      intro τ hτ
      dsimp [c0, C, arg]
      rw [hcutS_id 0 (by simp [le_of_lt (half_pos hδ)]), hcutT_id τ hτ.1 hτ.2, zero_smul, add_zero]
    have hpt01 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, c0 τ = cv τ := fun τ hτ => by
      rw [hpt τ ⟨by linarith [hτ.1], by linarith [hτ.2]⟩]
      exact hE_eq_geo v hv cv hcv hcv0 hcvv τ hτ
    have hu1 : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
    have hvel01 : ∀ τ ∈ Set.Icc (0 : ℝ) 1, cvel c0 τ = cvel cv τ := by
      intro τ hτ
      have hc0d : Differentiable ℝ c0 :=
        (hC_smooth.comp ((contDiff_const (c := (0 : ℝ))).prodMk contDiff_id)).differentiable (by simp)
      have hcvd := hcv.1.differentiable (by simp)
      refine Prod.ext ?_ ?_
      · dsimp [cvel]; rw [← (hc0d τ).fst.hasDerivAt.hasDerivWithinAt.derivWithin (hu1 τ hτ),
          ← (hcvd τ).fst.hasDerivAt.hasDerivWithinAt.derivWithin (hu1 τ hτ)]
        exact derivWithin_congr (fun r hr => congrArg Prod.fst (hpt01 r hr))
          (congrArg Prod.fst (hpt01 τ hτ))
      · dsimp [cvel]; rw [← (hc0d τ).snd.hasDerivAt.hasDerivWithinAt.derivWithin (hu1 τ hτ),
          ← (hcvd τ).snd.hasDerivAt.hasDerivWithinAt.derivWithin (hu1 τ hτ)]
        exact derivWithin_congr (fun r hr => congrArg Prod.snd (hpt01 r hr))
          (congrArg Prod.snd (hpt01 τ hτ))
    have hc0s : ContDiff ℝ ∞ c0 := hC_smooth.comp (contDiff_const.prodMk contDiff_id)
    have hm1d : ∀ f : ℝ → ℝ × ℝ, ContDiff ℝ ∞ f → Differentiable ℝ (mom1 G f) := by
      intro f hf
      have hf1 : ContDiff ℝ ∞ (fun r => (cvel f r).1) := by
        rw [contDiff_infty]; intro m
        exact ((contDiff_fst.comp hf).of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
      have hf2 : ContDiff ℝ ∞ (fun r => (cvel f r).2) := by
        rw [contDiff_infty]; intro m
        exact ((contDiff_snd.comp hf).of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
      exact (((G.smooth11.comp hf).mul hf1).add ((G.smooth12.comp hf).mul hf2)).differentiable
        (by simp)
    have hm2d : ∀ f : ℝ → ℝ × ℝ, ContDiff ℝ ∞ f → Differentiable ℝ (mom2 G f) := by
      intro f hf
      have hf1 : ContDiff ℝ ∞ (fun r => (cvel f r).1) := by
        rw [contDiff_infty]; intro m
        exact ((contDiff_fst.comp hf).of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
      have hf2 : ContDiff ℝ ∞ (fun r => (cvel f r).2) := by
        rw [contDiff_infty]; intro m
        exact ((contDiff_snd.comp hf).of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
      exact (((G.smooth12.comp hf).mul hf1).add ((G.smooth22.comp hf).mul hf2)).differentiable
        (by simp)
    intro t ht
    refine ⟨hpt01 t ht, hvel01 t ht, ?_, ?_⟩
    · rw [← (hm1d c0 hc0s t).hasDerivAt.hasDerivWithinAt.derivWithin (hu1 t ht),
        ← (hm1d cv hcv.1 t).hasDerivAt.hasDerivWithinAt.derivWithin (hu1 t ht)]
      exact derivWithin_congr (fun r hr => by unfold mom1; rw [hpt01 r hr, hvel01 r hr])
        (by unfold mom1; rw [hpt01 t ht, hvel01 t ht])
    · rw [← (hm2d c0 hc0s t).hasDerivAt.hasDerivWithinAt.derivWithin (hu1 t ht),
        ← (hm2d cv hcv.1 t).hasDerivAt.hasDerivWithinAt.derivWithin (hu1 t ht)]
      exact derivWithin_congr (fun r hr => by unfold mom2; rw [hpt01 r hr, hvel01 r hr])
        (by unfold mom2; rw [hpt01 t ht, hvel01 t ht])
  have hint0 : (∫ t in (0 : ℝ)..1,
      ((qforce1 G (c0 t) (cvel c0 t) - 2 * deriv (mom1 G c0) t) * (η0 t).1 +
       (qforce2 G (c0 t) (cvel c0 t) - 2 * deriv (mom2 G c0) t) * (η0 t).2)) = 0 := by
    calc _ = ∫ _ in (0 : ℝ)..1, (0 : ℝ) := by
          refine intervalIntegral.integral_congr (fun t ht => ?_)
          rw [Set.uIcc_of_le zero_le_one] at ht
          obtain ⟨h1, h2, h3, h4⟩ := hc0_eq t ht
          obtain ⟨he1, he2⟩ := hcv.2 t ht
          rw [h1, h2, h3, h4, he1, he2, sub_self, sub_self, zero_mul, zero_mul, add_zero]
      _ = 0 := by simp
  have hη0_0 : η0 0 = (0, 0) := by
    have hconst : ∀ s, C (s, 0) = E 0 := by
      intro s; dsimp [C, arg]; rw [hcutT_id 0 (by linarith) (by linarith), zero_smul]
    dsimp [η0]; simp_rw [hconst]; simp
  have hEdiff : HasFDerivAt E (fderiv ℝ E v) v :=
    ((hEsmooth.contDiffAt (hUopen.mem_nhds hv)).differentiableAt (by simp)).hasFDerivAt
  have hη0_1 : η0 1 = fderiv ℝ E v w := by
    have hev : (fun s => C (s, 1)) =ᶠ[nhds 0] fun s => E (v + s • w) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) (half_pos hδ)] with s hs
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
      dsimp [C, arg]
      rw [hcutS_id s (le_of_lt hs), hcutT_id 1 (by linarith) (by linarith), one_smul]
    have hd : HasDerivAt (fun s => C (s, 1)) (fderiv ℝ E v w) 0 := by
      have h0v : HasFDerivAt E (fderiv ℝ E v) (v + (0 : ℝ) • w) := by simpa using hEdiff
      refine (h0v.comp_hasDerivAt 0 ?_).congr_of_eventuallyEq hev
      simpa using ((hasDerivAt_id (0 : ℝ)).smul_const w).const_add v
    exact Prod.ext (hasDerivAt_fst_of hd) (hasDerivAt_snd_of hd)
  have hcvel_1 : cvel c0 1 = fderiv ℝ E v v := by
    have hev : c0 =ᶠ[nhds 1] fun τ => E (τ • v) := by
      filter_upwards [Metric.ball_mem_nhds (1 : ℝ) (half_pos hδ)] with τ hτ
      rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ
      dsimp [c0, C, arg]
      rw [hcutS_id 0 (by simp [le_of_lt (half_pos hδ)]),
        hcutT_id τ (by linarith) (by linarith), zero_smul, add_zero]
    have hd : HasDerivAt c0 (fderiv ℝ E v v) 1 := by
      have h1v : HasFDerivAt E (fderiv ℝ E v) ((1 : ℝ) • v) := by simpa using hEdiff
      refine (h1v.comp_hasDerivAt 1 ?_).congr_of_eventuallyEq hev
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const v
    exact Prod.ext (hasDerivAt_fst_of hd) (hasDerivAt_snd_of hd)
  have hc0_1 : c0 1 = E v := by
    rw [(hc0_eq 1 ⟨zero_le_one, le_rfl⟩).1, hcv1]
  have heq := hway2.unique hway1
  change 2 * fBilin G (c0 1) (cvel c0 1) (η0 1) - 2 * fBilin G (c0 0) (cvel c0 0) (η0 0) + _ =
    2 * fBilin G x₀ v w at heq
  rw [hint0, add_zero, hη0_0, show fBilin G (c0 0) (cvel c0 0) (0, 0) = 0 by unfold fBilin; ring,
    mul_zero, sub_zero, hc0_1, hcvel_1, hη0_1] at heq
  linarith

/-- Radial length lower bound from Gauss's lemma: any smooth curve inside a normal ball from `x₀`
to `E v` (via smooth inverse `ξ : [0, 1] → U` with `E (ξ t) = γ t`, `ξ 0 = 0`, `ξ 1 = v`) has
`G`-length at least `√(fQuad G x₀ v)`. -/
private lemma flat_gauss_length_lower (G : FlatMetric) (x₀ : ℝ × ℝ) {r : ℝ} (hr : 0 < r)
    {E : ℝ × ℝ → ℝ × ℝ}
    (hEsmooth : ContDiffOn ℝ ∞ E {v | fQuad G x₀ v < r ^ 2})
    (hEgeo : ∀ v, fQuad G x₀ v < r ^ 2 → ∃ c : ℝ → ℝ × ℝ,
      SatisfiesEL G c ∧ c 0 = x₀ ∧ cvel c 0 = v ∧ c 1 = E v)
    {ξ : ℝ → ℝ × ℝ} (hξ : ContDiffOn ℝ 1 ξ (Set.Icc 0 1))
    (hξ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, fQuad G x₀ (ξ t) < r ^ 2)
    (hξ0 : ξ 0 = (0, 0)) :
    Real.sqrt (fQuad G x₀ (ξ 1)) ≤
      ∫ t in (0 : ℝ)..1, Real.sqrt (fQuad G (E (ξ t)) (cvel (fun τ => E (ξ τ)) t)) := by
  -- Note: assume `ξ` is `ContDiff ℝ 1 ξ` globally (caller passes smooth `L ∘ γ`)!
  suffices haux : ∀ ε : ℝ, 0 < ε →
      Real.sqrt (fQuad G x₀ (ξ 1) + ε ^ 2) - ε ≤
        ∫ t in (0 : ℝ)..1, Real.sqrt (fQuad G (E (ξ t)) (cvel (fun τ => E (ξ τ)) t)) by
    by_contra hlt; push Not at hlt
    set gap := Real.sqrt (fQuad G x₀ (ξ 1)) -
      ∫ t in (0 : ℝ)..1, Real.sqrt (fQuad G (E (ξ t)) (cvel (fun τ => E (ξ τ)) t))
    have hgap : 0 < gap := sub_pos.2 hlt
    have hsub := haux (gap / 2) (half_pos hgap)
    have hge : Real.sqrt (fQuad G x₀ (ξ 1)) ≤ Real.sqrt (fQuad G x₀ (ξ 1) + (gap / 2) ^ 2) :=
      Real.sqrt_le_sqrt (by linarith [sq_nonneg (gap / 2)])
    linarith
  intro ε hε
  set U : Set (ℝ × ℝ) := {u | fQuad G x₀ u < r ^ 2}
  have hUopen : IsOpen U := isOpen_lt (continuous_fQuad_snd G x₀) continuous_const
  set φ : ℝ → ℝ := fun t => Real.sqrt (fQuad G x₀ (ξ t) + ε ^ 2)
  set hu : UniqueDiffOn ℝ (Set.Icc (0 : ℝ) 1) := uniqueDiffOn_Icc zero_lt_one
  set ξ' : ℝ → ℝ × ℝ := fun t => derivWithin ξ (Set.Icc 0 1) t
  have hφ_deriv : ∀ t ∈ Set.Icc (0 : ℝ) 1,
      HasDerivWithinAt φ (fBilin G x₀ (ξ t) (ξ' t) / φ t) (Set.Icc 0 1) t := by
    intro t ht
    have hd : HasDerivWithinAt ξ (ξ' t) (Set.Icc 0 1) t :=
      (hξ.differentiableOn one_ne_zero t ht).hasDerivWithinAt
    have hd1 : HasDerivWithinAt (fun τ => (ξ τ).1) (ξ' t).1 (Set.Icc 0 1) t := hd.fst
    have hd2 : HasDerivWithinAt (fun τ => (ξ τ).2) (ξ' t).2 (Set.Icc 0 1) t := hd.snd
    have hq : HasDerivWithinAt (fun τ => fQuad G x₀ (ξ τ) + ε ^ 2)
        (2 * fBilin G x₀ (ξ t) (ξ' t)) (Set.Icc 0 1) t := by
      have hfun : (fun τ => fQuad G x₀ (ξ τ) + ε ^ 2) = fun τ =>
          (G.g11 x₀ * (ξ τ).1 ^ 2 + 2 * G.g12 x₀ * (ξ τ).1 * (ξ τ).2 +
            G.g22 x₀ * (ξ τ).2 ^ 2) + ε ^ 2 := by ext τ; rw [fQuad_eq]
      rw [hfun]
      exact ((((hd1.pow 2).const_mul (G.g11 x₀)).add
        ((hd1.const_mul (2 * G.g12 x₀)).mul hd2)).add
        ((hd2.pow 2).const_mul (G.g22 x₀)) |>.add_const (ε ^ 2)).congr_deriv
        (by unfold fBilin; ring)
    have hne : fQuad G x₀ (ξ t) + ε ^ 2 ≠ 0 :=
      ne_of_gt (add_pos_of_nonneg_of_pos (fQuad_nonneg G x₀ _) (sq_pos_of_pos hε))
    exact (hq.sqrt hne).congr_deriv (by dsimp [φ]; ring)
  have hle_ioo : ∀ t ∈ Set.Ioo (0 : ℝ) 1,
      fBilin G x₀ (ξ t) (ξ' t) / φ t ≤
        Real.sqrt (fQuad G (E (ξ t)) (cvel (fun τ => E (ξ τ)) t)) := by
    intro t ht
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt ht.1, le_of_lt ht.2⟩
    have hEd : HasFDerivAt E (fderiv ℝ E (ξ t)) (ξ t) :=
      ((hEsmooth.contDiffAt (hUopen.mem_nhds (hξ_mem t ht'))).differentiableAt (by simp)).hasFDerivAt
    have hcomp' : HasDerivAt (fun τ => E (ξ τ)) (fderiv ℝ E (ξ t) (ξ' t)) t :=
      (hEd.comp_hasDerivWithinAt t
        (hξ.differentiableOn one_ne_zero t ht').hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2)
    have hw_eq : cvel (fun τ => E (ξ τ)) t = fderiv ℝ E (ξ t) (ξ' t) :=
      Prod.ext (hasDerivAt_fst_of hcomp') (hasDerivAt_snd_of hcomp')
    rw [hw_eq, ← flat_gauss_lemma G x₀ hr hEsmooth hEgeo (hξ_mem t ht') (ξ' t)]
    have hφpos : 0 < φ t := Real.sqrt_pos.2
      (add_pos_of_nonneg_of_pos (fQuad_nonneg G x₀ _) (sq_pos_of_pos hε))
    rw [div_le_iff₀ hφpos]
    have hself : fQuad G (E (ξ t)) (fderiv ℝ E (ξ t) (ξ t)) = fQuad G x₀ (ξ t) :=
      flat_gauss_lemma G x₀ hr hEsmooth hEgeo (hξ_mem t ht') (ξ t)
    have hcs := fBilin_cauchy_schwarz G (E (ξ t))
      (fderiv ℝ E (ξ t) (ξ t)) (fderiv ℝ E (ξ t) (ξ' t))
    rw [hself] at hcs
    calc fBilin G (E (ξ t)) (fderiv ℝ E (ξ t) (ξ t)) (fderiv ℝ E (ξ t) (ξ' t))
        ≤ Real.sqrt (fQuad G x₀ (ξ t)) *
            Real.sqrt (fQuad G (E (ξ t)) (fderiv ℝ E (ξ t) (ξ' t))) := by
          refine le_trans (le_abs_self _) ?_
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_mul (fQuad_nonneg G x₀ _)]
          exact Real.sqrt_le_sqrt hcs
      _ ≤ Real.sqrt (fQuad G (E (ξ t)) (fderiv ℝ E (ξ t) (ξ' t))) * φ t := by
          rw [mul_comm]
          exact mul_le_mul_of_nonneg_left
            (Real.sqrt_le_sqrt (by linarith [sq_nonneg ε])) (Real.sqrt_nonneg _)
  have hξ'_cont : ContinuousOn ξ' (Set.Icc 0 1) :=
    hξ.continuousOn_derivWithin hu le_rfl
  have hξ_cont : ContinuousOn ξ (Set.Icc 0 1) := hξ.continuousOn
  have hφ_cont : ContinuousOn φ (Set.Icc 0 1) := by
    refine ContinuousOn.sqrt (ContinuousOn.add ?_ continuousOn_const)
    simp_rw [fQuad_eq]
    exact (((continuousOn_const.mul ((continuous_fst.comp_continuousOn hξ_cont).pow 2)).add
      ((continuousOn_const.mul (continuous_fst.comp_continuousOn hξ_cont)).mul
        (continuous_snd.comp_continuousOn hξ_cont))).add
      (continuousOn_const.mul ((continuous_snd.comp_continuousOn hξ_cont).pow 2)))
  have hlhs_cont : ContinuousOn (fun t => fBilin G x₀ (ξ t) (ξ' t) / φ t) (Set.Icc 0 1) := by
    have hb : ContinuousOn (fun t => fBilin G x₀ (ξ t) (ξ' t)) (Set.Icc 0 1) := by
      unfold fBilin
      have u1 := continuous_fst.comp_continuousOn hξ_cont
      have u2 := continuous_snd.comp_continuousOn hξ_cont
      have v1 := continuous_fst.comp_continuousOn hξ'_cont
      have v2 := continuous_snd.comp_continuousOn hξ'_cont
      exact (((continuousOn_const.mul u1).mul v1).add
        (continuousOn_const.mul ((u1.mul v2).add (u2.mul v1)))).add
        ((continuousOn_const.mul u2).mul v2)
    exact hb.div hφ_cont (fun t _ => ne_of_gt (Real.sqrt_pos.2
      (add_pos_of_nonneg_of_pos (fQuad_nonneg G x₀ _) (sq_pos_of_pos hε))))
  have hlhs_int : IntervalIntegrable (fun t => fBilin G x₀ (ξ t) (ξ' t) / φ t)
      MeasureTheory.volume 0 1 :=
    (hlhs_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable
  have hftc : (∫ t in (0 : ℝ)..1, fBilin G x₀ (ξ t) (ξ' t) / φ t) = φ 1 - φ 0 :=
    intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le zero_le_one hφ_cont
      (fun t ht => (hφ_deriv t ⟨le_of_lt ht.1, le_of_lt ht.2⟩).hasDerivAt
        (Icc_mem_nhds ht.1 ht.2) |>.hasDerivWithinAt) hlhs_int
  have hrhs_eq_ae : ∀ᵐ t ∂MeasureTheory.volume, t ∈ Set.uIoc (0 : ℝ) 1 →
      Real.sqrt (fQuad G (E (ξ t)) (fderiv ℝ E (ξ t) (ξ' t))) =
        Real.sqrt (fQuad G (E (ξ t)) (cvel (fun τ => E (ξ τ)) t)) := by
    have hnot1 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) := MeasureTheory.mem_ae_iff.2 (by simp [Set.compl_def])
    filter_upwards [hnot1] with t ht1 ht
    rw [Set.uIoc_of_le zero_le_one] at ht
    have hioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
    have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hioo.1, le_of_lt hioo.2⟩
    have hEd : HasFDerivAt E (fderiv ℝ E (ξ t)) (ξ t) :=
      ((hEsmooth.contDiffAt (hUopen.mem_nhds (hξ_mem t ht'))).differentiableAt (by simp)).hasFDerivAt
    have hcomp' : HasDerivAt (fun τ => E (ξ τ)) (fderiv ℝ E (ξ t) (ξ' t)) t :=
      (hEd.comp_hasDerivWithinAt t
        (hξ.differentiableOn one_ne_zero t ht').hasDerivWithinAt).hasDerivAt
        (Icc_mem_nhds hioo.1 hioo.2)
    have hw_eq : cvel (fun τ => E (ξ τ)) t = fderiv ℝ E (ξ t) (ξ' t) :=
      Prod.ext (hasDerivAt_fst_of hcomp') (hasDerivAt_snd_of hcomp')
    rw [hw_eq]
  have hrhs_cont : ContinuousOn
      (fun t => Real.sqrt (fQuad G (E (ξ t)) (fderiv ℝ E (ξ t) (ξ' t)))) (Set.Icc 0 1) := by
    have hEξ : ContinuousOn (fun t => E (ξ t)) (Set.Icc 0 1) :=
      hEsmooth.continuousOn.comp hξ_cont hξ_mem
    have hdE : ContinuousOn (fun t => fderiv ℝ E (ξ t) (ξ' t)) (Set.Icc 0 1) := by
      have hfE : ContinuousOn (fderiv ℝ E) U :=
        fun u hu' => ((hEsmooth.contDiffAt (hUopen.mem_nhds hu')).of_le
          (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuousAt_fderiv one_ne_zero
          |>.continuousWithinAt
      exact (hfE.comp hξ_cont hξ_mem).clm_apply hξ'_cont
    refine ContinuousOn.sqrt ?_
    simp_rw [fQuad_eq]
    have v1 := continuous_fst.comp_continuousOn hdE
    have v2 := continuous_snd.comp_continuousOn hdE
    exact ((((G.smooth11.continuous.comp_continuousOn hEξ).mul (v1.pow 2)).add
      (((continuousOn_const.mul (G.smooth12.continuous.comp_continuousOn hEξ)).mul v1).mul
        v2)).add ((G.smooth22.continuous.comp_continuousOn hEξ).mul (v2.pow 2)))
  have hrhs_int : IntervalIntegrable
      (fun t => Real.sqrt (fQuad G (E (ξ t)) (cvel (fun τ => E (ξ τ)) t)))
      MeasureTheory.volume 0 1 :=
    ((hrhs_cont.mono (by rw [Set.uIcc_of_le zero_le_one])).intervalIntegrable).congr_ae
      ((MeasureTheory.ae_restrict_iff' measurableSet_uIoc).2 hrhs_eq_ae)
  have hmono : (∫ t in (0 : ℝ)..1, fBilin G x₀ (ξ t) (ξ' t) / φ t) ≤
      ∫ t in (0 : ℝ)..1, Real.sqrt (fQuad G (E (ξ t)) (cvel (fun τ => E (ξ τ)) t)) := by
    refine intervalIntegral.integral_mono_ae_restrict zero_le_one hlhs_int hrhs_int ?_
    have hnot0 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (0 : ℝ) := MeasureTheory.mem_ae_iff.2 (by simp [Set.compl_def])
    have hnot1 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) := MeasureTheory.mem_ae_iff.2 (by simp [Set.compl_def])
    refine (MeasureTheory.ae_restrict_iff' measurableSet_Icc).2 ?_
    filter_upwards [hnot0, hnot1] with t ht0 ht1 ht
    exact hle_ioo t ⟨lt_of_le_of_ne ht.1 (Ne.symm ht0), lt_of_le_of_ne ht.2 ht1⟩
  have hφ0 : φ 0 = ε := by
    dsimp [φ]; rw [hξ0, show fQuad G x₀ (0, 0) = 0 by rw [fQuad_eq]; norm_num, zero_add]
    exact Real.sqrt_sq (le_of_lt hε)
  rw [hφ0] at hftc
  linarith

private abbrev E1 : Type := EuclideanSpace ℝ (Fin 1)
private abbrev D1 : Type := E1 →L[ℝ] ℝ
private abbrev M1 : Type := AddCircle (4 : ℝ)

private noncomputable def toE1 (x : ℝ) : E1 :=
  WithLp.equiv 2 (Fin 1 → ℝ) |>.symm (fun _ => x)

private noncomputable def fromE1 (v : E1) : ℝ := v 0

private noncomputable def e1Vec : E1 := toE1 1

private noncomputable def d1Cov : D1 := EuclideanSpace.proj (0 : Fin 1)

private lemma fromE1_toE1 (x : ℝ) : fromE1 (toE1 x) = x := rfl

private lemma toE1_fromE1 (v : E1) : toE1 (fromE1 v) = v := by
  ext i; fin_cases i; rfl

private lemma e1_decomp (v : E1) : v = (fromE1 v) • e1Vec := by
  ext i; fin_cases i; simp [fromE1, e1Vec, toE1]

private lemma d1_decomp (α : D1) : α = (α e1Vec) • d1Cov := by
  ext v
  conv_lhs => rw [e1_decomp v]
  simp [d1Cov, fromE1, mul_comm]

private lemma contDiff_toE1 : ContDiff ℝ ∞ toE1 :=
  (EuclideanSpace.equiv (Fin 1) ℝ).symm.contDiff.comp (contDiff_pi.2 fun _ => contDiff_id)

private lemma contDiff_fromE1 : ContDiff ℝ ∞ fromE1 :=
  (EuclideanSpace.proj (0 : Fin 1) : E1 →L[ℝ] ℝ).contDiff

private lemma isOpenMap_coe_M1 : IsOpenMap ((↑) : ℝ → M1) :=
  QuotientAddGroup.isOpenMap_coe

private lemma continuous_coe_M1 : Continuous ((↑) : ℝ → M1) :=
  continuous_quotient_mk'

private instance instFactFourPos : Fact ((0 : ℝ) < 4) := ⟨by norm_num⟩

private lemma coe_eq_iff (a b : ℝ) : ((a : M1) = (b : M1)) ↔ ∃ k : ℤ, a - b = (k : ℝ) * 4 := by
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff]
  constructor
  · rintro ⟨k, hk⟩; exact ⟨-k, by simp [zsmul_eq_mul] at hk; push_cast; linarith⟩
  · rintro ⟨k, hk⟩; exact ⟨-k, by simp [zsmul_eq_mul]; linarith⟩

private lemma coe_injOn_Ioo (c : ℝ) : Set.InjOn ((↑) : ℝ → M1) (Set.Ioo (c - 2) (c + 2)) := by
  intro a ha b hb hab
  obtain ⟨k, hk⟩ := (coe_eq_iff a b).1 hab
  have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [ha.1, hb.2]
  have h2 : (k : ℝ) < 1 := by linarith [ha.2, hb.1]
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have hk2 : k < (1 : ℤ) := by exact_mod_cast h2
  have hk0 : k = 0 := by omega
  rw [hk0] at hk; norm_num at hk; linarith

/-- Local flat angle chart on `M1 = ℝ / 4ℤ` centered at `c : ℝ`, mapping `((c-2, c+2))` onto
`{v : E1 | -2 < v 0 < 2}`. -/
private noncomputable def angleChart (c : ℝ) : OpenPartialHomeomorph M1 E1 := by
  let U : Set ℝ := Set.Ioo (c - 2) (c + 2)
  let S : Set M1 := ((↑) : ℝ → M1) '' U
  let T : Set E1 := {v : E1 | fromE1 v ∈ Set.Ioo (-2 : ℝ) 2}
  let invF : E1 → M1 := fun v => ((c + fromE1 v : ℝ) : M1)
  have hbij : Set.BijOn invF T S := by
    refine ⟨fun v hv => ⟨c + fromE1 v, ⟨by linarith [hv.1], by linarith [hv.2]⟩, rfl⟩, ?_, ?_⟩
    · intro v₁ hv₁ v₂ hv₂ heq
      have h := coe_injOn_Ioo c ⟨by linarith [hv₁.1], by linarith [hv₁.2]⟩
        ⟨by linarith [hv₂.1], by linarith [hv₂.2]⟩ heq
      have hf : fromE1 v₁ = fromE1 v₂ := by linarith
      rw [← toE1_fromE1 v₁, ← toE1_fromE1 v₂, hf]
    · rintro _ ⟨a, ha, rfl⟩
      refine ⟨toE1 (a - c), ⟨by change -2 < a - c; linarith [ha.1],
        by change a - c < 2; linarith [ha.2]⟩, ?_⟩
      show ((c + fromE1 (toE1 (a - c)) : ℝ) : M1) = (a : M1)
      rw [fromE1_toE1, add_sub_cancel]
  have hex : ∀ x : M1, x ∈ S → ∃ v : E1, v ∈ T ∧ invF v = x :=
    fun x hx => hbij.surjOn hx
  let fwdF : M1 → E1 := fun x =>
    open Classical in if hx : x ∈ S then (hex x hx).choose else 0
  have hmemF : ∀ x : M1, x ∈ S → fwdF x ∈ T := by
    intro x hx; dsimp only [fwdF]; rw [dif_pos hx]; exact (hex x hx).choose_spec.1
  have hleft : Set.LeftInvOn invF fwdF S := by
    intro x hx; dsimp only [fwdF]; rw [dif_pos hx]; exact (hex x hx).choose_spec.2
  have hright : Set.RightInvOn invF fwdF T :=
    fun v hv => hbij.injOn (hmemF (invF v) (hbij.mapsTo hv)) hv (hleft (hbij.mapsTo hv))
  refine
    { toFun := fwdF
      invFun := invF
      source := S
      target := T
      map_source' := fun x hx => by
        obtain ⟨v, hv, rfl⟩ := hbij.surjOn hx
        rw [hright hv]; exact hv
      map_target' := hbij.mapsTo
      left_inv' := fun x hx => hleft hx
      right_inv' := fun v hv => hright hv
      open_source := isOpenMap_coe_M1 U isOpen_Ioo
      open_target := isOpen_Ioo.preimage contDiff_fromE1.continuous
      continuousOn_toFun := by
        rw [continuousOn_open_iff (isOpenMap_coe_M1 U isOpen_Ioo)]
        intro W hW
        have heq : S ∩ fwdF ⁻¹' W = ((↑) : ℝ → M1) ''
            {a ∈ U | toE1 (a - c) ∈ W} := by
          ext x; constructor
          · rintro ⟨hx, hxw⟩
            obtain ⟨a, ha, rfl⟩ := hx
            have hv : toE1 (a - c) ∈ T := ⟨by change -2 < a - c; linarith [ha.1],
              by change a - c < 2; linarith [ha.2]⟩
            have hiv : invF (toE1 (a - c)) = (a : M1) := by
              show ((c + fromE1 (toE1 (a - c)) : ℝ) : M1) = (a : M1)
              rw [fromE1_toE1, add_sub_cancel]
            change fwdF (a : M1) ∈ W at hxw; rw [← hiv, hright hv] at hxw
            exact ⟨a, ⟨ha, hxw⟩, rfl⟩
          · rintro ⟨a, ⟨ha, haw⟩, rfl⟩
            have hv : toE1 (a - c) ∈ T := ⟨by change -2 < a - c; linarith [ha.1],
              by change a - c < 2; linarith [ha.2]⟩
            have hiv : invF (toE1 (a - c)) = (a : M1) := by
              show ((c + fromE1 (toE1 (a - c)) : ℝ) : M1) = (a : M1)
              rw [fromE1_toE1, add_sub_cancel]
            refine ⟨⟨a, ha, rfl⟩, ?_⟩
            change fwdF (a : M1) ∈ W; rw [← hiv, hright hv]; exact haw
        rw [heq]
        refine isOpenMap_coe_M1 _ (isOpen_Ioo.inter ?_)
        exact hW.preimage (contDiff_toE1.continuous.comp (continuous_id.sub continuous_const))
      continuousOn_invFun :=
        (continuous_coe_M1.comp (continuous_const.add contDiff_fromE1.continuous)).continuousOn }

private lemma angleChart_apply (c a : ℝ) (ha : a ∈ Set.Ioo (c - 2) (c + 2)) :
    angleChart c (a : M1) = toE1 (a - c) := by
  have hv : toE1 (a - c) ∈ (angleChart c).target :=
    ⟨by change -2 < a - c; linarith [ha.1], by change a - c < 2; linarith [ha.2]⟩
  have hinv : (angleChart c).symm (toE1 (a - c)) = (a : M1) := by
    change ((c + fromE1 (toE1 (a - c)) : ℝ) : M1) = (a : M1)
    rw [fromE1_toE1]; congr 1; ring
  rw [← hinv, (angleChart c).right_inv hv]

private lemma angleChart_symm_apply (c : ℝ) (v : E1) :
    (angleChart c).symm v = ((c + fromE1 v : ℝ) : M1) := rfl

private lemma mem_angleChart_zero_or_two (x : M1) :
    x ∈ (angleChart 0).source ∨ x ∈ (angleChart 2).source := by
  obtain ⟨a, rfl⟩ := QuotientAddGroup.mk_surjective x
  set k : ℤ := ⌊(a + 2) / 4⌋
  set r : ℝ := a - (k : ℝ) * 4
  have hr1 : -2 ≤ r := by
    have := Int.floor_le ((a + 2) / 4); dsimp [r, k] at *; linarith
  have hr2 : r < 2 := by
    have := Int.lt_floor_add_one ((a + 2) / 4); dsimp [r, k] at *; linarith
  have hcoe : (a : M1) = (r : M1) := (coe_eq_iff a r).2 ⟨k, by dsimp [r]; ring⟩
  rw [hcoe]
  by_cases h : -2 < r
  · left; exact ⟨r, ⟨by linarith, by linarith⟩, rfl⟩
  · right
    have hr_eq : r = -2 := by linarith
    have h2 : (r : M1) = ((2 : ℝ) : M1) := (coe_eq_iff r 2).2 ⟨-1, by push_cast; linarith⟩
    rw [h2]; exact ⟨2, ⟨by norm_num, by norm_num⟩, rfl⟩

private noncomputable instance instChartedSpaceM1 : ChartedSpace E1 M1 where
  atlas := {angleChart 0, angleChart 2}
  chartAt x := open Classical in if x ∈ (angleChart 0).source then angleChart 0 else angleChart 2
  mem_chart_source x := by
    split_ifs with h
    · exact h
    · exact (mem_angleChart_zero_or_two x).resolve_left h
  chart_mem_atlas x := by
    split_ifs <;> simp

private lemma angleChart_transition_eq (c₁ c₂ : ℝ) (v : E1)
    (hv : v ∈ (angleChart c₁).symm ⁻¹' (angleChart c₂).source ∩ (angleChart c₁).target) :
    ∃ k : ℤ, ∀ w : E1,
      fromE1 w ∈ Set.Ioo (-2 : ℝ) 2 →
      c₁ + fromE1 w - (k : ℝ) * 4 ∈ Set.Ioo (c₂ - 2) (c₂ + 2) →
      angleChart c₂ ((angleChart c₁).symm w) = w + toE1 (c₁ - c₂ - (k : ℝ) * 4) := by
  obtain ⟨⟨a, ha, ha_eq⟩, _⟩ := hv
  obtain ⟨k, hk⟩ := (coe_eq_iff (c₁ + fromE1 v) a).1 ha_eq.symm
  refine ⟨k, fun w _ hw2 => ?_⟩
  have hcoe : ((c₁ + fromE1 w : ℝ) : M1) = ((c₁ + fromE1 w - (k : ℝ) * 4 : ℝ) : M1) :=
    (coe_eq_iff _ _).2 ⟨k, by ring⟩
  rw [angleChart_symm_apply, hcoe, angleChart_apply c₂ _ hw2]
  ext i; fin_cases i; simp [toE1, fromE1]; ring

private lemma angleChart_symm_trans_contDiff (c₁ c₂ : ℝ) :
    ContDiffOn ℝ ∞ (angleChart c₂ ∘ (angleChart c₁).symm)
      ((angleChart c₁).symm ⁻¹' (angleChart c₂).source ∩ (angleChart c₁).target) := by
  intro v hv
  obtain ⟨⟨a, ha, ha_eq⟩, hvt⟩ := hv
  obtain ⟨k, hk⟩ := (coe_eq_iff (c₁ + fromE1 v) a).1 ha_eq.symm
  have hva : c₁ + fromE1 v - (k : ℝ) * 4 = a := by linarith
  -- Re-derive directly with `k` so `hva` applies:
  set U : Set E1 := {w : E1 | fromE1 w ∈ Set.Ioo (-2 : ℝ) 2 ∧
    c₁ + fromE1 w - (k : ℝ) * 4 ∈ Set.Ioo (c₂ - 2) (c₂ + 2)}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage contDiff_fromE1.continuous).inter
      (isOpen_Ioo.preimage (((continuous_const.add contDiff_fromE1.continuous).sub
        continuous_const)))
  have hvU : v ∈ U := ⟨hvt, by rw [hva]; exact ha⟩
  have hev : (angleChart c₂ ∘ (angleChart c₁).symm) =ᶠ[nhds v]
      fun w => w + toE1 (c₁ - c₂ - (k : ℝ) * 4) := by
    filter_upwards [hU_open.mem_nhds hvU] with w hw
    have hcoe : ((c₁ + fromE1 w : ℝ) : M1) = ((c₁ + fromE1 w - (k : ℝ) * 4 : ℝ) : M1) :=
      (coe_eq_iff _ _).2 ⟨k, by ring⟩
    simp only [Function.comp_apply, angleChart_symm_apply, hcoe, angleChart_apply c₂ _ hw.2]
    ext i; fin_cases i; simp [toE1, fromE1]; ring
  exact ((contDiffAt_id.add contDiffAt_const).congr_of_eventuallyEq hev).contDiffWithinAt

private instance instIsManifoldM1 : IsManifold (𝓡 1) ∞ M1 := by
  refine isManifold_of_contDiffOn (𝓡 1) ∞ M1 ?_
  intro e e' he he'
  have h1 : e = angleChart 0 ∨ e = angleChart 2 := he
  have h2 : e' = angleChart 0 ∨ e' = angleChart 2 := he'
  rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
    simpa [Set.inter_comm, mfld_simps] using angleChart_symm_trans_contDiff _ _

private lemma transition_fderiv_id (c₁ c₂ : ℝ) (v : E1)
    (hv : v ∈ (angleChart c₁).symm ⁻¹' (angleChart c₂).source ∩ (angleChart c₁).target) :
    fderiv ℝ (angleChart c₂ ∘ (angleChart c₁).symm) v = ContinuousLinearMap.id ℝ E1 := by
  obtain ⟨⟨a, ha, ha_eq⟩, hvt⟩ := hv
  obtain ⟨k, hk⟩ := (coe_eq_iff (c₁ + fromE1 v) a).1 ha_eq.symm
  have hva : c₁ + fromE1 v - (k : ℝ) * 4 = a := by linarith
  set U : Set E1 := {w : E1 | fromE1 w ∈ Set.Ioo (-2 : ℝ) 2 ∧
    c₁ + fromE1 w - (k : ℝ) * 4 ∈ Set.Ioo (c₂ - 2) (c₂ + 2)}
  have hU_open : IsOpen U :=
    (isOpen_Ioo.preimage contDiff_fromE1.continuous).inter
      (isOpen_Ioo.preimage ((continuous_const.add contDiff_fromE1.continuous).sub
        continuous_const))
  have hvU : v ∈ U := ⟨hvt, by rw [hva]; exact ha⟩
  have hev : (angleChart c₂ ∘ (angleChart c₁).symm) =ᶠ[nhds v]
      fun w => w + toE1 (c₁ - c₂ - (k : ℝ) * 4) := by
    filter_upwards [hU_open.mem_nhds hvU] with w hw
    have hcoe : ((c₁ + fromE1 w : ℝ) : M1) = ((c₁ + fromE1 w - (k : ℝ) * 4 : ℝ) : M1) :=
      (coe_eq_iff _ _).2 ⟨k, by ring⟩
    simp only [Function.comp_apply, angleChart_symm_apply, hcoe, angleChart_apply c₂ _ hw.2]
    ext i; fin_cases i; simp [toE1, fromE1]; ring
  exact ((hasFDerivAt_id v).add_const _).congr_of_eventuallyEq hev |>.fderiv

private instance instConnectedM1 : ConnectedSpace M1 :=
  QuotientAddGroup.mk_surjective.connectedSpace continuous_coe_M1

-- Verify all 7 typeclasses required by `OMA.S_mo_410200.main`!
private lemma check_instances :
    Nonempty (T2Space M1 ∧ SecondCountableTopology M1 ∧ CompactSpace M1 ∧
      ConnectedSpace M1 ∧ IsManifold (𝓡 1) ∞ M1) :=
  ⟨⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩⟩

private abbrev CF1 (x : M1) : Type := TangentSpace (𝓡 1) x →L[ℝ] Trivial M1 ℝ x
private abbrev N1 : Type := TotalSpace D1 CF1
private noncomputable abbrev IN :
    ModelWithCorners ℝ (E1 × D1) (ModelProd E1 D1) :=
  (𝓡 1).prod 𝓘(ℝ, D1)

private lemma chartAt_M1_eq (x : M1) : ∃ c : ℝ, (c = 0 ∨ c = 2) ∧ chartAt E1 x = angleChart c := by
  by_cases h : x ∈ (angleChart 0).source
  · exact ⟨0, Or.inl rfl, if_pos h⟩
  · exact ⟨2, Or.inr rfl, if_neg h⟩

private lemma triv_TM1_apply (x₀ y : M1) (hy : y ∈ (chartAt E1 x₀).source) (v : E1) :
    trivializationAt E1 (TangentSpace (𝓡 1)) x₀ ⟨y, v⟩ = (y, v) := by
  ext1
  · rfl
  · change (fderivWithin ℝ (extChartAt (𝓡 1) x₀ ∘ (extChartAt (𝓡 1) y).symm)
        (Set.range (𝓡 1)) (extChartAt (𝓡 1) y y)) v = v
    rw [modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
    obtain ⟨c₁, _, hc₁⟩ := chartAt_M1_eq y
    obtain ⟨c₂, _, hc₂⟩ := chartAt_M1_eq x₀
    have hy' : y ∈ (angleChart c₁).source ∩ (angleChart c₂).source := by
      rw [← hc₁, ← hc₂]; exact ⟨mem_chart_source E1 y, hy⟩
    have hfd := transition_fderiv_id c₁ c₂ (angleChart c₁ y) ⟨by
      change (angleChart c₁).symm (angleChart c₁ y) ∈ (angleChart c₂).source
      rw [(angleChart c₁).left_inv hy'.1]; exact hy'.2,
      (angleChart c₁).map_source hy'.1⟩
    simp only [extChartAt, OpenPartialHomeomorph.extend_coe, OpenPartialHomeomorph.extend_coe_symm,
      modelWithCornersSelf_coe, modelWithCornersSelf_coe_symm, Function.comp_id, Function.id_comp,
      hc₁, hc₂]
    exact congrArg (fun L : E1 →L[ℝ] E1 => L v) hfd

private lemma triv_TM1_symmL (x₀ y : M1) (hy : y ∈ (chartAt E1 x₀).source) (v : E1) :
    (trivializationAt E1 (TangentSpace (𝓡 1)) x₀).symmL ℝ y v = v := by
  have hbase : y ∈ (trivializationAt E1 (TangentSpace (𝓡 1)) x₀).baseSet := by
    simpa [mfld_simps] using hy
  have h1 := (trivializationAt E1 (TangentSpace (𝓡 1)) x₀).apply_symm_apply (x := (y, v))
    (by rw [(trivializationAt E1 (TangentSpace (𝓡 1)) x₀).target_eq]; exact ⟨hbase, trivial⟩)
  have h2 := triv_TM1_apply x₀ y hy ((trivializationAt E1 (TangentSpace (𝓡 1)) x₀).symm y v)
  have h3 : (trivializationAt E1 (TangentSpace (𝓡 1)) x₀)
      ⟨y, (trivializationAt E1 (TangentSpace (𝓡 1)) x₀).symm y v⟩ = (y, v) := by
    rw [← h1]; congr 1; exact (trivializationAt E1 (TangentSpace (𝓡 1)) x₀).mk_symm hbase v
  rw [h2] at h3
  rw [Trivialization.symmL_apply (hb := hbase)]
  exact congrArg Prod.snd h3

/-- Every trivialization `trivializationAt D1 CF1 x₀` acts as the identity on fibers! -/
private lemma triv_CF1_apply (x₀ : M1) (z : N1) (hz : z.proj ∈ (chartAt E1 x₀).source) :
    trivializationAt D1 CF1 x₀ z = (z.proj, z.snd) := by
  ext1
  · rfl
  · ext v
    change ((trivializationAt ℝ (Trivial M1 ℝ) x₀).continuousLinearMapAt ℝ z.proj
      (z.snd ((trivializationAt E1 (TangentSpace (𝓡 1)) x₀).symmL ℝ z.proj v))) = z.snd v
    rw [triv_TM1_symmL x₀ z.proj hz v]
    change ((Trivial.trivialization M1 ℝ).continuousLinearMapAt ℝ z.proj) (z.snd v) = z.snd v
    rw [Trivialization.continuousLinearMapAt_apply,
      (Trivial.trivialization M1 ℝ).linearMapAt_def_of_mem (Set.mem_univ z.proj)]
    rfl

private lemma chartAt_N1_apply (z₀ z : N1) (hz : z.proj ∈ (chartAt E1 z₀.proj).source) :
    chartAt (ModelProd E1 D1) z₀ z = (chartAt E1 z₀.proj z.proj, z.snd) := by
  rw [FiberBundle.chartedSpace_chartAt]
  change ((chartAt E1 z₀.proj).prod (OpenPartialHomeomorph.refl D1))
    (trivializationAt D1 CF1 z₀.proj z) = _
  rw [triv_CF1_apply z₀.proj z hz]; rfl

private lemma chartAt_N1_source (z₀ : N1) :
    (chartAt (ModelProd E1 D1) z₀).source =
      TotalSpace.proj ⁻¹' (chartAt E1 z₀.proj).source := by
  ext z
  simp only [FiberBundle.chartedSpace_chartAt, mfld_simps, Set.mem_preimage]
  exact ⟨fun h => h.1.1, fun h => ⟨⟨h, Set.mem_univ _⟩, by rw [triv_CF1_apply z₀.proj z h]; exact h⟩⟩

private lemma chartAt_N1_target (z₀ : N1) :
    (chartAt (ModelProd E1 D1) z₀).target =
      (chartAt E1 z₀.proj).target ×ˢ (Set.univ : Set D1) := by
  ext p
  simp only [FiberBundle.chartedSpace_chartAt, mfld_simps]
  exact ⟨fun h => ⟨h.1.1, Set.mem_univ _⟩,
    fun h => ⟨⟨h.1, Set.mem_univ _⟩, (chartAt E1 z₀.proj).map_target h.1, Set.mem_univ _⟩⟩

private lemma chartAt_N1_symm_apply (z₀ : N1) (p : ModelProd E1 D1)
    (hp : p.1 ∈ (chartAt E1 z₀.proj).target) :
    (chartAt (ModelProd E1 D1) z₀).symm p = ⟨(chartAt E1 z₀.proj).symm p.1, p.2⟩ := by
  have hmem : p ∈ (chartAt (ModelProd E1 D1) z₀).target := by
    rw [chartAt_N1_target]; exact ⟨hp, trivial⟩
  set z : N1 := ⟨(chartAt E1 z₀.proj).symm p.1, p.2⟩
  have hzs : z ∈ (chartAt (ModelProd E1 D1) z₀).source := by
    rw [chartAt_N1_source]; exact (chartAt E1 z₀.proj).map_target hp
  have happ : chartAt (ModelProd E1 D1) z₀ z = p := by
    rw [chartAt_N1_apply z₀ z ((chartAt E1 z₀.proj).map_target hp)]
    ext1
    · exact (chartAt E1 z₀.proj).right_inv hp
    · rfl
  rw [← happ, (chartAt (ModelProd E1 D1) z₀).left_inv hzs]

/-- Every chart transition on `N1` has derivative `id`! -/
private lemma chartAt_N1_trans_fderiv_id (z₁ z₂ z : N1)
    (hz : z ∈ (chartAt (ModelProd E1 D1) z₁).source ∩ (chartAt (ModelProd E1 D1) z₂).source) :
    fderiv ℝ (extChartAt IN z₂ ∘ (extChartAt IN z₁).symm) (extChartAt IN z₁ z) =
      ContinuousLinearMap.id ℝ (E1 × D1) := by
  rw [chartAt_N1_source, chartAt_N1_source] at hz
  obtain ⟨c₁, _, hc₁⟩ := chartAt_M1_eq z₁.proj
  obtain ⟨c₂, _, hc₂⟩ := chartAt_M1_eq z₂.proj
  have hz' : z.proj ∈ (angleChart c₁).source ∩ (angleChart c₂).source := by
    rwa [← hc₁, ← hc₂]
  obtain ⟨a, ha, ha_eq⟩ := hz'.2
  set v₀ : E1 := angleChart c₁ z.proj
  have hv₀t : v₀ ∈ (angleChart c₁).target := (angleChart c₁).map_source hz'.1
  have hsymm : (angleChart c₁).symm v₀ = z.proj := (angleChart c₁).left_inv hz'.1
  obtain ⟨k, hk⟩ := (coe_eq_iff (c₁ + fromE1 v₀) a).1 (by rw [← angleChart_symm_apply, hsymm, ← ha_eq])
  set W : Set (E1 × D1) := {p | fromE1 p.1 ∈ Set.Ioo (-2 : ℝ) 2 ∧
    c₁ + fromE1 p.1 - (k : ℝ) * 4 ∈ Set.Ioo (c₂ - 2) (c₂ + 2)}
  have hW_open : IsOpen W :=
    (isOpen_Ioo.preimage (contDiff_fromE1.continuous.comp continuous_fst)).inter
      (isOpen_Ioo.preimage (((continuous_const.add
        (contDiff_fromE1.continuous.comp continuous_fst)).sub continuous_const)))
  have hp₀ : extChartAt IN z₁ z = (v₀, z.snd) := by
    change chartAt (ModelProd E1 D1) z₁ z = (v₀, z.snd)
    rw [chartAt_N1_apply z₁ z hz.1, hc₁]
  have hp₀W : extChartAt IN z₁ z ∈ W := by
    rw [hp₀]; exact ⟨hv₀t, by rw [show c₁ + fromE1 v₀ - (k : ℝ) * 4 = a by linarith]; exact ha⟩
  have hev : (extChartAt IN z₂ ∘ (extChartAt IN z₁).symm) =ᶠ[nhds (extChartAt IN z₁ z)]
      fun p : E1 × D1 => p + (toE1 (c₁ - c₂ - (k : ℝ) * 4), 0) := by
    filter_upwards [hW_open.mem_nhds hp₀W] with p hp
    have hp1t : p.1 ∈ (chartAt E1 z₁.proj).target := by rw [hc₁]; exact hp.1
    change chartAt (ModelProd E1 D1) z₂ ((chartAt (ModelProd E1 D1) z₁).symm p) = _
    rw [chartAt_N1_symm_apply z₁ p hp1t]
    have hcoe : (chartAt E1 z₁.proj).symm p.1 = ((c₁ + fromE1 p.1 - (k : ℝ) * 4 : ℝ) : M1) := by
      rw [hc₁, angleChart_symm_apply]; exact (coe_eq_iff _ _).2 ⟨k, by ring⟩
    have hmem2 : (chartAt E1 z₁.proj).symm p.1 ∈ (chartAt E1 z₂.proj).source := by
      rw [hc₂, hcoe]; exact ⟨_, hp.2, rfl⟩
    rw [chartAt_N1_apply z₂ _ hmem2]
    dsimp only
    rw [hc₂, hcoe, angleChart_apply c₂ _ hp.2]
    ext1
    · ext i; fin_cases i; simp [toE1, fromE1]; ring
    · exact (add_zero _).symm
  exact (((hasFDerivAt_id _).add_const _).congr_of_eventuallyEq hev).fderiv

/-- Smooth covering projection `covM : ℝ → M1` and `covN : ℝ × ℝ → N1`. -/
private noncomputable def covN (p : ℝ × ℝ) : N1 :=
  ⟨(p.1 : M1), p.2 • d1Cov⟩

private noncomputable def fibCoord (z : N1) : ℝ :=
  z.snd e1Vec

private lemma contMDiff_coe_M1 : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ ((↑) : ℝ → M1) := by
  intro q
  obtain ⟨c, _, hc⟩ := chartAt_M1_eq (q : M1)
  have hmem : (q : M1) ∈ (angleChart c).source := by rw [← hc]; exact mem_chart_source E1 _
  obtain ⟨a, ha, ha_eq⟩ := hmem
  obtain ⟨k, hk⟩ := (coe_eq_iff q a).1 ha_eq.symm
  set U : Set ℝ := {r : ℝ | r - (k : ℝ) * 4 ∈ Set.Ioo (c - 2) (c + 2)}
  have hU : U ∈ nhds q :=
    (isOpen_Ioo.preimage (continuous_id.sub continuous_const)).mem_nhds
      (by show q - (k : ℝ) * 4 ∈ Set.Ioo (c - 2) (c + 2); rw [show q - (k : ℝ) * 4 = a by linarith]; exact ha)
  rw [contMDiffAt_iff]
  refine ⟨continuous_coe_M1.continuousAt, ?_⟩
  have hev : (extChartAt (𝓡 1) (q : M1) ∘ ((↑) : ℝ → M1)) =ᶠ[nhds q]
      fun r : ℝ => toE1 (r - (k : ℝ) * 4 - c) := by
    filter_upwards [hU] with r hr
    change chartAt E1 (q : M1) (r : M1) = _
    have hcoe : (r : M1) = ((r - (k : ℝ) * 4 : ℝ) : M1) := (coe_eq_iff _ _).2 ⟨k, by ring⟩
    rw [hc, hcoe, angleChart_apply c _ hr]
  exact ((contDiff_toE1.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).contDiffAt
    |>.congr_of_eventuallyEq hev).contDiffWithinAt

private lemma mfderiv_coe_M1 (q : ℝ) :
    mfderiv 𝓘(ℝ) (𝓡 1) ((↑) : ℝ → M1) q = (1 : ℝ →L[ℝ] ℝ).smulRight e1Vec := by
  obtain ⟨c, _, hc⟩ := chartAt_M1_eq (q : M1)
  have hmem : (q : M1) ∈ (angleChart c).source := by rw [← hc]; exact mem_chart_source E1 _
  obtain ⟨a, ha, ha_eq⟩ := hmem
  obtain ⟨k, hk⟩ := (coe_eq_iff q a).1 ha_eq.symm
  set U : Set ℝ := {r : ℝ | r - (k : ℝ) * 4 ∈ Set.Ioo (c - 2) (c + 2)}
  have hU : U ∈ nhds q :=
    (isOpen_Ioo.preimage (continuous_id.sub continuous_const)).mem_nhds
      (by show q - (k : ℝ) * 4 ∈ Set.Ioo (c - 2) (c + 2); rw [show q - (k : ℝ) * 4 = a by linarith]; exact ha)
  have hmd := contMDiff_coe_M1.mdifferentiable (by simp) q
  simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  have hev : (extChartAt (𝓡 1) (q : M1) ∘ ((↑) : ℝ → M1) ∘ (extChartAt 𝓘(ℝ) q).symm) =ᶠ[nhds q]
      fun r : ℝ => r • e1Vec + toE1 (-(k : ℝ) * 4 - c) := by
    filter_upwards [hU] with r hr
    change chartAt E1 (q : M1) (r : M1) = _
    have hcoe : (r : M1) = ((r - (k : ℝ) * 4 : ℝ) : M1) := (coe_eq_iff _ _).2 ⟨k, by ring⟩
    rw [hc, hcoe, angleChart_apply c _ hr]
    ext i; fin_cases i; simp [toE1, e1Vec]; ring
  exact ((((hasFDerivAt_id q).smul_const e1Vec).add_const _).congr_of_eventuallyEq hev).fderiv

private noncomputable def toTanN : ℝ × ℝ →L[ℝ] E1 × D1 :=
  ((ContinuousLinearMap.fst ℝ ℝ ℝ).smulRight e1Vec).prod
    ((ContinuousLinearMap.snd ℝ ℝ ℝ).smulRight d1Cov)

private noncomputable def fromTanN : E1 × D1 →L[ℝ] ℝ × ℝ :=
  (d1Cov.comp (ContinuousLinearMap.fst ℝ E1 D1)).prod
    ((ContinuousLinearMap.apply ℝ ℝ e1Vec).comp (ContinuousLinearMap.snd ℝ E1 D1))

private lemma fromTanN_toTanN (u : ℝ × ℝ) : fromTanN (toTanN u) = u := by
  ext <;> simp [fromTanN, toTanN, d1Cov, e1Vec, toE1]

private lemma toTanN_fromTanN (w : E1 × D1) : toTanN (fromTanN w) = w := by
  ext1
  · simpa [fromTanN, toTanN, d1Cov, fromE1] using (e1_decomp w.1).symm
  · simpa [fromTanN, toTanN] using (d1_decomp w.2).symm

private lemma contMDiff_covN : ContMDiff 𝓘(ℝ, ℝ × ℝ) IN ∞ covN := by
  intro p
  obtain ⟨c, _, hc⟩ := chartAt_M1_eq (p.1 : M1)
  have hmem : (p.1 : M1) ∈ (angleChart c).source := by rw [← hc]; exact mem_chart_source E1 _
  obtain ⟨a, ha, ha_eq⟩ := hmem
  obtain ⟨k, hk⟩ := (coe_eq_iff p.1 a).1 ha_eq.symm
  set U : Set (ℝ × ℝ) := {r | r.1 - (k : ℝ) * 4 ∈ Set.Ioo (c - 2) (c + 2)}
  have hU : U ∈ nhds p :=
    (isOpen_Ioo.preimage (continuous_fst.sub continuous_const)).mem_nhds
      (by show p.1 - (k : ℝ) * 4 ∈ Set.Ioo (c - 2) (c + 2); rw [show p.1 - (k : ℝ) * 4 = a by linarith]; exact ha)
  have hev : (extChartAt IN (covN p) ∘ covN) =ᶠ[nhds p]
      fun r : ℝ × ℝ => toTanN r + (toE1 (-(k : ℝ) * 4 - c), 0) := by
    filter_upwards [hU] with r hr
    have hcoe : (r.1 : M1) = ((r.1 - (k : ℝ) * 4 : ℝ) : M1) := (coe_eq_iff _ _).2 ⟨k, by ring⟩
    have hrs : (covN r).proj ∈ (chartAt E1 (covN p).proj).source := by
      change (r.1 : M1) ∈ (chartAt E1 (p.1 : M1)).source
      rw [hc, hcoe]; exact ⟨_, hr, rfl⟩
    change chartAt (ModelProd E1 D1) (covN p) (covN r) = _
    rw [chartAt_N1_apply (covN p) (covN r) hrs]
    change (chartAt E1 (p.1 : M1) (r.1 : M1), r.2 • d1Cov) = _
    rw [hc, hcoe, angleChart_apply c _ hr]
    ext1
    · ext i; fin_cases i; simp [toTanN, toE1, e1Vec]; ring
    · simp [toTanN]
  have hcont : ContinuousAt covN p := by
    have hch_cont : ContinuousAt (extChartAt IN (covN p) ∘ covN) p :=
      ((toTanN.continuous.add continuous_const).continuousAt).congr_of_eventuallyEq hev
    have hsrc : ∀ᶠ r in nhds p, covN r ∈ (chartAt (ModelProd E1 D1) (covN p)).source := by
      filter_upwards [hU] with r hr
      rw [chartAt_N1_source]
      change (r.1 : M1) ∈ (chartAt E1 (p.1 : M1)).source
      rw [hc, (coe_eq_iff r.1 (r.1 - (k : ℝ) * 4)).2 ⟨k, by ring⟩]
      exact ⟨_, hr, rfl⟩
    have hinv_ca : ContinuousAt (chartAt (ModelProd E1 D1) (covN p)).symm
        (extChartAt IN (covN p) (covN p)) :=
      (chartAt (ModelProd E1 D1) (covN p)).continuousOn_invFun.continuousAt
        ((chartAt (ModelProd E1 D1) (covN p)).open_target.mem_nhds
          ((chartAt (ModelProd E1 D1) (covN p)).map_source (mem_chart_source _ _)))
    have hback : ContinuousAt ((chartAt (ModelProd E1 D1) (covN p)).symm ∘
        (extChartAt IN (covN p) ∘ covN)) p := ContinuousAt.comp hinv_ca hch_cont
    refine hback.congr_of_eventuallyEq ?_
    filter_upwards [hsrc] with r hr
    exact ((chartAt (ModelProd E1 D1) (covN p)).left_inv hr).symm
  rw [contMDiffAt_iff]
  refine ⟨hcont, ?_⟩
  exact (((toTanN.contDiff.add contDiff_const).contDiffAt).congr_of_eventuallyEq
    hev).contDiffWithinAt

private lemma mfderiv_covN (p : ℝ × ℝ) : mfderiv 𝓘(ℝ, ℝ × ℝ) IN covN p = toTanN := by
  obtain ⟨c, _, hc⟩ := chartAt_M1_eq (p.1 : M1)
  have hmem : (p.1 : M1) ∈ (angleChart c).source := by rw [← hc]; exact mem_chart_source E1 _
  obtain ⟨a, ha, ha_eq⟩ := hmem
  obtain ⟨k, hk⟩ := (coe_eq_iff p.1 a).1 ha_eq.symm
  set U : Set (ℝ × ℝ) := {r | r.1 - (k : ℝ) * 4 ∈ Set.Ioo (c - 2) (c + 2)}
  have hU : U ∈ nhds p :=
    (isOpen_Ioo.preimage (continuous_fst.sub continuous_const)).mem_nhds
      (by show p.1 - (k : ℝ) * 4 ∈ Set.Ioo (c - 2) (c + 2); rw [show p.1 - (k : ℝ) * 4 = a by linarith]; exact ha)
  have hmd := contMDiff_covN.mdifferentiable (by simp) p
  simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, modelWithCornersSelf_coe, Set.range_id, fderivWithin_univ]
  have hev : (extChartAt IN (covN p) ∘ covN ∘ (extChartAt 𝓘(ℝ, ℝ × ℝ) p).symm) =ᶠ[nhds p]
      fun r : ℝ × ℝ => toTanN r + (toE1 (-(k : ℝ) * 4 - c), 0) := by
    filter_upwards [hU] with r hr
    have hcoe : (r.1 : M1) = ((r.1 - (k : ℝ) * 4 : ℝ) : M1) := (coe_eq_iff _ _).2 ⟨k, by ring⟩
    have hrs : (covN r).proj ∈ (chartAt E1 (covN p).proj).source := by
      change (r.1 : M1) ∈ (chartAt E1 (p.1 : M1)).source
      rw [hc, hcoe]; exact ⟨_, hr, rfl⟩
    change chartAt (ModelProd E1 D1) (covN p) (covN r) = _
    rw [chartAt_N1_apply (covN p) (covN r) hrs]
    change (chartAt E1 (p.1 : M1) (r.1 : M1), r.2 • d1Cov) = _
    rw [hc, hcoe, angleChart_apply c _ hr]
    ext1
    · ext i; fin_cases i; simp [toTanN, toE1, e1Vec]; ring
    · simp [toTanN]
  exact (((toTanN.hasFDerivAt.add_const _).congr_of_eventuallyEq hev)).fderiv

private lemma contMDiff_fibCoord : ContMDiff IN 𝓘(ℝ) ∞ fibCoord := by
  intro z
  rw [contMDiffAt_iff]
  have hev : (fibCoord ∘ (extChartAt IN z).symm) =ᶠ[nhds (extChartAt IN z z)]
      fun p : E1 × D1 => p.2 e1Vec := by
    have ht : (chartAt E1 z.proj).target ×ˢ (Set.univ : Set D1) ∈ nhds (extChartAt IN z z) := by
      rw [← chartAt_N1_target]
      exact (chartAt (ModelProd E1 D1) z).open_target.mem_nhds
        ((chartAt (ModelProd E1 D1) z).map_source (mem_chart_source _ _))
    filter_upwards [ht] with p hp
    change fibCoord ((chartAt (ModelProd E1 D1) z).symm p) = p.2 e1Vec
    rw [chartAt_N1_symm_apply z p hp.1]; rfl
  have hclm : ContDiff ℝ ∞ (fun p : E1 × D1 => p.2 e1Vec) :=
    ((ContinuousLinearMap.apply ℝ ℝ e1Vec).comp (ContinuousLinearMap.snd ℝ E1 D1)).contDiff
  have hca : ContinuousAt fibCoord z := by
    have h1 := (hclm.continuous.continuousAt (x := extChartAt IN z z)).congr_of_eventuallyEq hev
    have h2 := h1.comp ((chartAt (ModelProd E1 D1) z).continuousOn_toFun.continuousAt
      ((chartAt (ModelProd E1 D1) z).open_source.mem_nhds (mem_chart_source _ _)))
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (ModelProd E1 D1) z).open_source.mem_nhds (mem_chart_source _ _)]
      with y hy
    show fibCoord y = fibCoord ((chartAt (ModelProd E1 D1) z).symm (chartAt (ModelProd E1 D1) z y))
    rw [(chartAt (ModelProd E1 D1) z).left_inv hy]
  exact ⟨hca, (hclm.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt⟩

/-! ### Part 5: Sasaki data, chart-compact exhaustion, covering lifts, stacked mushroom `J₀`,
and the disproof of density -/

open OMA.S_mo_410200

private lemma smooth_ne_zero : (∞ : WithTop ℕ∞) ≠ 0 :=
  WithTop.coe_ne_zero.2 ENat.top_ne_zero

private lemma one_le_smooth : (1 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

private lemma two_le_smooth : (2 : WithTop ℕ∞) ≤ ∞ :=
  WithTop.coe_le_coe.2 le_top

private lemma fibCoord_covN (r : ℝ × ℝ) : fibCoord (covN r) = r.2 := by
  change (r.2 • d1Cov) e1Vec = r.2
  rw [smul_apply, smul_eq_mul]
  change r.2 * fromE1 e1Vec = r.2
  rw [show fromE1 e1Vec = 1 from rfl, mul_one]

private lemma cm_fst {f : N1 → ℝ × ℝ} (hf : ContMDiff IN 𝓘(ℝ, ℝ × ℝ) ∞ f) :
    ContMDiff IN 𝓘(ℝ) ∞ (fun z => (f z).1) :=
  contDiff_fst.contMDiff.comp hf

private lemma cm_snd {f : N1 → ℝ × ℝ} (hf : ContMDiff IN 𝓘(ℝ, ℝ × ℝ) ∞ f) :
    ContMDiff IN 𝓘(ℝ) ∞ (fun z => (f z).2) :=
  contDiff_snd.contMDiff.comp hf

private lemma fromE1_inj {a b : E1} (h : fromE1 a = fromE1 b) : a = b := by
  rw [← toE1_fromE1 a, ← toE1_fromE1 b, h]

private lemma fromTanN_inj {a b : E1 × D1} (h : fromTanN a = fromTanN b) : a = b := by
  rw [← toTanN_fromTanN a, ← toTanN_fromTanN b, h]

private lemma N1_ext {w y : N1} (h1 : w.proj = y.proj) (h2 : w.snd e1Vec = y.snd e1Vec) :
    w = y := by
  cases w with | mk wx wα =>
  cases y with | mk yx yα =>
    dsimp at h1 h2; subst h1; congr 1
    exact (d1_decomp wα).trans ((congrArg (fun r : ℝ => r • d1Cov) h2).trans (d1_decomp yα).symm)

private lemma curveVelocity_covN {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) (t : ℝ) :
    curveVelocity IN (covN ∘ c) t = toTanN (cvel c t) := by
  unfold curveVelocity
  have hcc : ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ c := contMDiff_iff_contDiff.2 hc
  have hmc : mfderiv 𝓘(ℝ) IN (covN ∘ c) t (1 : ℝ) =
      mfderiv 𝓘(ℝ, ℝ × ℝ) IN covN (c t) (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) c t (1 : ℝ)) :=
    congrArg (fun L => L (1 : ℝ))
      (mfderiv_comp t (contMDiff_covN.mdifferentiable smooth_ne_zero (c t))
        (hcc.mdifferentiable smooth_ne_zero t))
  have hd : HasDerivAt c (cvel c t) t :=
    hd_prod (((contDiff_fst.comp hc).differentiable smooth_ne_zero t).hasDerivAt)
      (((contDiff_snd.comp hc).differentiable smooth_ne_zero t).hasDerivAt)
  have hm : (mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) c t (1 : ℝ) : ℝ × ℝ) = fderiv ℝ c t (1 : ℝ) :=
    congrArg (fun L : ℝ →L[ℝ] ℝ × ℝ => L (1 : ℝ)) (mfderiv_eq_fderiv (f := c) (x := t))
  have hfe : fderiv ℝ c t (1 : ℝ) = cvel c t := by rw [hd.hasFDerivAt.fderiv]; simp
  change mfderiv 𝓘(ℝ) IN (covN ∘ c) t (1 : ℝ) = toTanN (cvel c t)
  rw [hmc, show mfderiv 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) c t (1 : ℝ) = cvel c t from hm.trans hfe, mfderiv_covN]
  rfl

private lemma contMDiff_proj_N1 : ContMDiff IN (𝓡 1) ∞ (TotalSpace.proj : N1 → M1) := by
  intro z
  rw [contMDiffAt_iff]
  have hev : (extChartAt (𝓡 1) z.proj ∘ TotalSpace.proj ∘ (extChartAt IN z).symm) =ᶠ[nhds
      (extChartAt IN z z)] (fun p : E1 × D1 => p.1) := by
    have ht : (chartAt E1 z.proj).target ×ˢ (Set.univ : Set D1) ∈ nhds (extChartAt IN z z) := by
      rw [← chartAt_N1_target]
      exact (chartAt (ModelProd E1 D1) z).open_target.mem_nhds
        ((chartAt (ModelProd E1 D1) z).map_source (mem_chart_source _ _))
    filter_upwards [ht] with p hp
    change chartAt E1 z.proj ((chartAt (ModelProd E1 D1) z).symm p).proj = p.1
    rw [chartAt_N1_symm_apply z p hp.1]
    exact (chartAt E1 z.proj).right_inv hp.1
  exact ⟨(FiberBundle.continuous_proj D1 CF1) |>.continuousAt,
    (contDiff_fst.contDiffAt.congr_of_eventuallyEq hev).contDiffWithinAt⟩

private lemma mfderiv_proj_N1 (z : N1) :
    mfderiv IN (𝓡 1) (TotalSpace.proj : N1 → M1) z = ContinuousLinearMap.fst ℝ E1 D1 := by
  have hmd := contMDiff_proj_N1.mdifferentiable (by simp) z
  simp only [mfderiv, hmd, ↓reduceIte, writtenInExtChartAt, IN.range_eq_univ, fderivWithin_univ]
  have hev : (extChartAt (𝓡 1) z.proj ∘ TotalSpace.proj ∘ (extChartAt IN z).symm) =ᶠ[nhds
      (extChartAt IN z z)] (fun p : E1 × D1 => p.1) := by
    have ht : (chartAt E1 z.proj).target ×ˢ (Set.univ : Set D1) ∈ nhds (extChartAt IN z z) := by
      rw [← chartAt_N1_target]
      exact (chartAt (ModelProd E1 D1) z).open_target.mem_nhds
        ((chartAt (ModelProd E1 D1) z).map_source (mem_chart_source _ _))
    filter_upwards [ht] with p hp
    change chartAt E1 z.proj ((chartAt (ModelProd E1 D1) z).symm p).proj = p.1
    rw [chartAt_N1_symm_apply z p hp.1]
    exact (chartAt E1 z.proj).right_inv hp.1
  exact (hasFDerivAt_fst.congr_of_eventuallyEq hev).fderiv

/-- Smoothness of a vector field on `M1` reduces to smoothness of its single component. -/
private lemma isSmoothVF_M1_iff (U : VectorField (𝓡 1) M1) :
    IsSmoothVectorField (𝓡 1) U ↔ ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun x => fromE1 (U x)) := by
  constructor
  · intro hU x
    have hca := hU x
    rw [Bundle.contMDiffAt_totalSpace] at hca
    have hcomp : ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ (fromE1 ∘ fun y => U y) x :=
      (contDiff_fromE1.contDiffAt.contMDiffAt).comp x (hca.2.congr_of_eventuallyEq (by
        filter_upwards [(chartAt E1 x).open_source.mem_nhds (mem_chart_source E1 x)] with y hy
        exact (congrArg Prod.snd (triv_TM1_apply x y hy (U y))).symm))
    exact hcomp
  · intro hf x
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have hcomp : ContMDiffAt (𝓡 1) 𝓘(ℝ, E1) ∞ (fun y => toE1 (fromE1 (U y))) x :=
      (contDiff_toE1.contDiffAt.contMDiffAt).comp x (hf x)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt E1 x).open_source.mem_nhds (mem_chart_source E1 x)] with y hy
    have h1 : toE1 (fromE1 (U y)) = (U y : E1) := toE1_fromE1 (U y)
    have h2 : ((trivializationAt E1 (TangentSpace (𝓡 1)) x) ⟨y, U y⟩).2 = (U y : E1) :=
      congrArg Prod.snd (triv_TM1_apply x y hy (U y))
    exact h2.trans h1.symm

/-- Every trivialization of `TangentSpace IN` on `N1` acts as the identity on fibers! -/
private lemma triv_TN1_apply (z₀ z : N1)
    (hz : z ∈ (chartAt (ModelProd E1 D1) z₀).source) (w : E1 × D1) :
    trivializationAt (E1 × D1) (TangentSpace IN) z₀ ⟨z, w⟩ = (z, w) := by
  ext1
  · rfl
  · change (fderivWithin ℝ (extChartAt IN z₀ ∘ (extChartAt IN z).symm)
        (Set.range IN) (extChartAt IN z z)) w = w
    have hrange : Set.range IN = Set.univ := IN.range_eq_univ
    rw [hrange, fderivWithin_univ]
    have hfd := chartAt_N1_trans_fderiv_id z z₀ z ⟨mem_chart_source _ z, hz⟩
    exact congrArg (fun L : E1 × D1 →L[ℝ] E1 × D1 => L w) hfd

/-- Smoothness of a vector field on `N1` reduces to smoothness of `fromTanN ∘ U`. -/
private lemma isSmoothVF_N1_iff (U : VectorField IN N1) :
    IsSmoothVectorField IN U ↔ ContMDiff IN 𝓘(ℝ, ℝ × ℝ) ∞ (fun z => fromTanN (U z)) := by
  constructor
  · intro hU z
    have hca := hU z
    rw [Bundle.contMDiffAt_totalSpace] at hca
    refine (fromTanN.contDiff.contDiffAt.contMDiffAt).comp z (hca.2.congr_of_eventuallyEq ?_)
    filter_upwards [(chartAt (ModelProd E1 D1) z).open_source.mem_nhds (mem_chart_source _ z)]
      with y hy
    exact (congrArg Prod.snd (triv_TN1_apply z y hy (U y))).symm
  · intro hf z
    rw [Bundle.contMDiffAt_totalSpace]
    refine ⟨contMDiffAt_id, ?_⟩
    have hcomp : ContMDiffAt IN 𝓘(ℝ, E1 × D1) ∞ (fun y => toTanN (fromTanN (U y))) z :=
      (toTanN.contDiff.contDiffAt.contMDiffAt).comp z (hf z)
    refine hcomp.congr_of_eventuallyEq ?_
    filter_upwards [(chartAt (ModelProd E1 D1) z).open_source.mem_nhds (mem_chart_source _ z)]
      with y hy
    have h1 : toTanN (fromTanN (U y)) = (U y : E1 × D1) := toTanN_fromTanN (U y)
    have h2 : ((trivializationAt (E1 × D1) (TangentSpace IN) z) ⟨y, U y⟩).2 = (U y : E1 × D1) :=
      congrArg Prod.snd (triv_TN1_apply z y hy (U y))
    exact h2.trans h1.symm

/-- Directional derivative on `M1` expressed on the universal cover `ℝ`. -/
private lemma dirDeriv_M1_coe {f : M1 → ℝ} (hf : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f) (q : ℝ) (v : E1) :
    dirDeriv (𝓡 1) f (q : M1) v = deriv (fun r : ℝ => f (r : M1)) q * fromE1 v := by
  have hcomp : mfderiv 𝓘(ℝ) 𝓘(ℝ) (f ∘ ((↑) : ℝ → M1)) q (fromE1 v) =
      mfderiv (𝓡 1) 𝓘(ℝ) f (q : M1) (mfderiv 𝓘(ℝ) (𝓡 1) ((↑) : ℝ → M1) q (fromE1 v)) :=
    congrArg (fun L => L (fromE1 v)) (mfderiv_comp q (hf.mdifferentiable (by simp) _)
      (contMDiff_coe_M1.mdifferentiable (by simp) q))
  have hmv : mfderiv 𝓘(ℝ) (𝓡 1) ((↑) : ℝ → M1) q (fromE1 v) = v := by
    rw [mfderiv_coe_M1]; exact (e1_decomp v).symm
  rw [hmv] at hcomp
  unfold dirDeriv
  rw [← hcomp]
  have hcd : ContDiff ℝ ∞ (fun r : ℝ => f (r : M1)) :=
    contMDiff_iff_contDiff.1 (hf.comp contMDiff_coe_M1)
  rw [mfderiv_eq_fderiv]
  change fderiv ℝ (fun r : ℝ => f (r : M1)) q (fromE1 v) = _
  rw [(hcd.differentiable (by simp) q).hasDerivAt.hasFDerivAt.fderiv]
  simp [mul_comm]

/-- Directional derivative on `N1` expressed on the universal cover `ℝ × ℝ`. -/
private lemma dirDeriv_N1_cov {f : N1 → ℝ} (hf : ContMDiff IN 𝓘(ℝ) ∞ f)
    (p : ℝ × ℝ) (w : E1 × D1) :
    dirDeriv IN f (covN p) w =
      pderiv1 (f ∘ covN) p * (fromTanN w).1 + pderiv2 (f ∘ covN) p * (fromTanN w).2 := by
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (f ∘ covN) p (fromTanN w) =
      mfderiv IN 𝓘(ℝ) f (covN p) (mfderiv 𝓘(ℝ, ℝ × ℝ) IN covN p (fromTanN w)) :=
    congrArg (fun L => L (fromTanN w)) (mfderiv_comp p (hf.mdifferentiable (by simp) _)
      (contMDiff_covN.mdifferentiable (by simp) p))
  have hmw : mfderiv 𝓘(ℝ, ℝ × ℝ) IN covN p (fromTanN w) = w := by
    rw [mfderiv_covN]; exact toTanN_fromTanN w
  rw [hmw] at hcomp
  unfold dirDeriv
  rw [← hcomp, mfderiv_eq_fderiv]
  have hcd : ContDiff ℝ ∞ (f ∘ covN) := contMDiff_iff_contDiff.1 (hf.comp contMDiff_covN)
  set u := fromTanN w
  have hfd := (hcd.differentiable smooth_ne_zero p).hasFDerivAt
  have hp1 : pderiv1 (f ∘ covN) p = fderiv ℝ (f ∘ covN) p (1, 0) := by
    unfold pderiv1
    exact (hfd.comp_hasDerivAt p.1 (hd_prod (hasDerivAt_id p.1) (hasDerivAt_const p.1 p.2))).deriv
  have hp2 : pderiv2 (f ∘ covN) p = fderiv ℝ (f ∘ covN) p (0, 1) := by
    unfold pderiv2
    exact (hfd.comp_hasDerivAt p.2 (hd_prod (hasDerivAt_const p.2 p.1) (hasDerivAt_id p.2))).deriv
  change fderiv ℝ (f ∘ covN) p u = pderiv1 (f ∘ covN) p * u.1 + pderiv2 (f ∘ covN) p * u.2
  have hu : u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) := by ext <;> simp
  conv_lhs => rw [hu]
  rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul, hp1, hp2]; ring

/-- Smoothness of `dirDeriv` of a smooth function along a smooth vector field on `M1`. -/
private lemma contMDiff_dirDeriv_M1 {f : M1 → ℝ} (hf : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ f)
    {U : VectorField (𝓡 1) M1} (hU : IsSmoothVectorField (𝓡 1) U) :
    ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun x => dirDeriv (𝓡 1) f x (U x)) := by
  have hu := (isSmoothVF_M1_iff U).1 hU
  intro x
  obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
  have hcd : ContDiff ℝ ∞ (fun r : ℝ => f (r : M1)) :=
    contMDiff_iff_contDiff.1 (hf.comp contMDiff_coe_M1)
  have hdd : ContDiff ℝ ∞ (deriv (fun r : ℝ => f (r : M1))) := by
    rw [contDiff_infty]; intro m
    exact (hcd.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
  -- Local section `angleChart c` near `(q : M1)`!
  obtain ⟨c, _, hc⟩ := chartAt_M1_eq (q : M1)
  have hsrc : (q : M1) ∈ (angleChart c).source := by rw [← hc]; exact mem_chart_source E1 _
  have hsec : ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞ (fun y => c + fromE1 (angleChart c y)) (q : M1) := by
    have hch : ContMDiffAt (𝓡 1) 𝓘(ℝ, E1) ∞ (chartAt E1 (q : M1)) (q : M1) :=
      contMDiffAt_extChartAt (I := 𝓡 1) (x := (q : M1))
    rw [hc] at hch
    exact contMDiffAt_const.add ((contDiff_fromE1.contDiffAt.contMDiffAt).comp (q : M1) hch)
  have hfact : ContMDiffAt (𝓡 1) 𝓘(ℝ) ∞
      (fun y => deriv (fun r : ℝ => f (r : M1)) (c + fromE1 (angleChart c y)) * fromE1 (U y))
      (q : M1) :=
    ((hdd.contDiffAt.contMDiffAt).comp (q : M1) hsec).mul (hu (q : M1))
  refine hfact.congr_of_eventuallyEq ?_
  filter_upwards [(angleChart c).open_source.mem_nhds hsrc] with y hy
  set r0 : ℝ := c + fromE1 (angleChart c y)
  have hy_eq : (r0 : M1) = y := (angleChart c).left_inv hy
  have hdy : dirDeriv (𝓡 1) f (r0 : M1) (U (r0 : M1)) =
      deriv (fun r : ℝ => f (r : M1)) r0 * fromE1 (U (r0 : M1)) :=
    dirDeriv_M1_coe hf r0 (U (r0 : M1))
  have hlhs : dirDeriv (𝓡 1) f (r0 : M1) (U (r0 : M1)) = dirDeriv (𝓡 1) f y (U y) :=
    congrArg (fun x : M1 => dirDeriv (𝓡 1) f x (U x)) hy_eq
  have hrhs : fromE1 (U (r0 : M1)) = fromE1 (U y) :=
    congrArg (fun x : M1 => fromE1 (U x)) hy_eq
  exact hlhs.symm.trans (hrhs ▸ hdy)

/-- Smoothness of `f : N1 → ℝ` iff `f ∘ covN` is `ContDiff ℝ ∞`. -/
private lemma contMDiff_N1_iff_cov {f : N1 → ℝ} :
    ContMDiff IN 𝓘(ℝ) ∞ f ↔ ContDiff ℝ ∞ (f ∘ covN) := by
  refine ⟨fun hf => contMDiff_iff_contDiff.1 (hf.comp contMDiff_covN), fun hcd z => ?_⟩
  obtain ⟨c, _, hc⟩ := chartAt_M1_eq z.proj
  have hsrc : z ∈ (chartAt (ModelProd E1 D1) z).source := mem_chart_source _ z
  have hch : ContMDiffAt IN 𝓘(ℝ, E1 × D1) ∞ (extChartAt IN z) z :=
    contMDiffAt_extChartAt (I := IN) (x := z)
  set locSec : N1 → ℝ × ℝ := fun y =>
    (c + fromE1 (chartAt (ModelProd E1 D1) z y).1, (chartAt (ModelProd E1 D1) z y).2 e1Vec)
  have hloc : ContMDiffAt IN 𝓘(ℝ, ℝ × ℝ) ∞ locSec z := by
    have h1 : ContMDiffAt IN 𝓘(ℝ) ∞ (fun y => c + fromE1 (chartAt (ModelProd E1 D1) z y).1) z :=
      contMDiffAt_const.add
        (((contDiff_fromE1.comp contDiff_fst).contDiffAt.contMDiffAt).comp z hch)
    have h2 : ContMDiffAt IN 𝓘(ℝ) ∞ (fun y => (chartAt (ModelProd E1 D1) z y).2 e1Vec) z :=
      ((((ContinuousLinearMap.apply ℝ ℝ e1Vec).comp
        (ContinuousLinearMap.snd ℝ E1 D1)).contDiff).contDiffAt.contMDiffAt).comp z hch
    exact h1.prodMk_space h2
  refine ((hcd.contDiffAt.contMDiffAt).comp z hloc).congr_of_eventuallyEq ?_
  filter_upwards [(chartAt (ModelProd E1 D1) z).open_source.mem_nhds hsrc] with y hy
  have hyp : y.proj ∈ (chartAt E1 z.proj).source := by rwa [chartAt_N1_source] at hy
  show f y = f (covN (locSec y))
  congr 1; symm
  refine N1_ext ?_ ?_
  · change ((c + fromE1 (chartAt (ModelProd E1 D1) z y).1 : ℝ) : M1) = y.proj
    rw [chartAt_N1_apply z y hyp, hc]
    exact (angleChart c).left_inv (by rwa [← hc])
  · exact (fibCoord_covN (locSec y)).trans
      (by dsimp only [locSec]; rw [chartAt_N1_apply z y hyp]; rfl)

/-- Every `z : N1` is of the form `covN p`. -/
private lemma covN_surjective : Function.Surjective covN := by
  intro z
  obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective z.proj
  refine ⟨(q, z.snd e1Vec), ?_⟩
  dsimp [covN]
  cases z with | mk x α =>
    dsimp at hq ⊢; subst hq; congr 1; exact (d1_decomp α).symm

/-- Standard flat round Riemannian metric, Levi-Civita connection, canonical symplectic form,
Sasaki metric, and canonical Sasaki almost complex structure on `M1` and `N1 = T*M1`. -/
private noncomputable def roundG : TensorField2 (𝓡 1) M1 :=
  fun _ => d1Cov.smulRight d1Cov

private lemma isRiemannian_roundG : IsRiemannianMetric (𝓡 1) roundG := by
  refine ⟨fun U V hU hV => ?_, fun _ u v => ?_, fun _ u hu => ?_⟩
  · exact ((isSmoothVF_M1_iff U).1 hU).mul ((isSmoothVF_M1_iff V).1 hV)
  · change fromE1 u * fromE1 v = fromE1 v * fromE1 u; ring
  · change 0 < fromE1 u * fromE1 u
    have hne : fromE1 u ≠ 0 := fun h => hu (fromE1_inj (a := u) (b := (0 : E1)) h)
    exact mul_self_pos.2 hne

private noncomputable def roundNabla :
    VectorField (𝓡 1) M1 → VectorField (𝓡 1) M1 → VectorField (𝓡 1) M1 :=
  fun U V x => toE1 (dirDeriv (𝓡 1) (fun y => fromE1 (V y)) x (U x))

private lemma isLeviCivita_roundNabla : IsLeviCivitaConnection (𝓡 1) roundG roundNabla := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro U V hU hV
    rw [isSmoothVF_M1_iff]
    exact contMDiff_dirDeriv_M1 ((isSmoothVF_M1_iff V).1 hV) hU
  · intro U₁ U₂ V _ _ _
    funext x; apply fromE1_inj
    change (mfderiv (𝓡 1) 𝓘(ℝ) (fun y => fromE1 (V y)) x) (U₁ x + U₂ x) =
      (mfderiv (𝓡 1) 𝓘(ℝ) (fun y => fromE1 (V y)) x) (U₁ x) +
        (mfderiv (𝓡 1) 𝓘(ℝ) (fun y => fromE1 (V y)) x) (U₂ x)
    exact map_add _ _ _
  · intro f U V _ _ _ x
    apply fromE1_inj
    have hsm := (mfderiv (𝓡 1) 𝓘(ℝ) (fun y => fromE1 (V y)) x).map_smul (f x) (U x)
    exact hsm
  · intro U V₁ V₂ _ hV₁ hV₂
    funext x; apply fromE1_inj
    have h1 := ((isSmoothVF_M1_iff V₁).1 hV₁).mdifferentiable smooth_ne_zero x
    have h2 := ((isSmoothVF_M1_iff V₂).1 hV₂).mdifferentiable smooth_ne_zero x
    exact congrArg (fun L : TangentSpace (𝓡 1) x →L[ℝ] ℝ => L (U x)) (mfderiv_add h1 h2)
  · intro f U V hf _ hV x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hfv : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun y => fromE1 (f y • V y)) :=
      hf.mul ((isSmoothVF_M1_iff V).1 hV)
    have hfc : ContDiff ℝ ∞ (fun r : ℝ => f (r : M1)) :=
      contMDiff_iff_contDiff.1 (hf.comp contMDiff_coe_M1)
    have hvc : ContDiff ℝ ∞ (fun r : ℝ => fromE1 (V (r : M1))) :=
      contMDiff_iff_contDiff.1 (((isSmoothVF_M1_iff V).1 hV).comp contMDiff_coe_M1)
    have hd : deriv (fun r : ℝ => f (r : M1) * fromE1 (V (r : M1))) q =
        deriv (fun r : ℝ => f (r : M1)) q * fromE1 (V (q : M1)) +
        f (q : M1) * deriv (fun r : ℝ => fromE1 (V (r : M1))) q :=
      (((hfc.differentiable (by simp) q).hasDerivAt).mul
        ((hvc.differentiable (by simp) q).hasDerivAt)).deriv
    apply fromE1_inj
    change dirDeriv (𝓡 1) (fun y => fromE1 (f y • V y)) (q : M1) (U (q : M1)) =
      dirDeriv (𝓡 1) f (q : M1) (U (q : M1)) * fromE1 (V (q : M1)) +
      f (q : M1) * dirDeriv (𝓡 1) (fun y => fromE1 (V y)) (q : M1) (U (q : M1))
    rw [dirDeriv_M1_coe hfv q (U (q : M1)), dirDeriv_M1_coe hf q (U (q : M1)),
      dirDeriv_M1_coe ((isSmoothVF_M1_iff V).1 hV) q (U (q : M1))]
    change deriv (fun r : ℝ => f (r : M1) * fromE1 (V (r : M1))) q * fromE1 (U (q : M1)) = _
    rw [hd]; ring
  · intro U V hU hV
    have hsm : IsSmoothVectorField (𝓡 1) (roundNabla U V - roundNabla V U) := by
      rw [isSmoothVF_M1_iff]
      exact (contMDiff_dirDeriv_M1 ((isSmoothVF_M1_iff V).1 hV) hU).sub
        (contMDiff_dirDeriv_M1 ((isSmoothVF_M1_iff U).1 hU) hV)
    refine ⟨hsm, fun f hf x => ?_⟩
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hfc : ContDiff ℝ ∞ (fun r : ℝ => f (r : M1)) :=
      contMDiff_iff_contDiff.1 (hf.comp contMDiff_coe_M1)
    have hdfc : ContDiff ℝ ∞ (deriv (fun r : ℝ => f (r : M1))) := by
      rw [contDiff_infty]; intro m
      exact (hfc.of_le (by exact_mod_cast le_top : ((m : ℕ) + 1 : WithTop ℕ∞) ≤ ∞)).deriv'
    have huc : ContDiff ℝ ∞ (fun r : ℝ => fromE1 (U (r : M1))) :=
      contMDiff_iff_contDiff.1 (((isSmoothVF_M1_iff U).1 hU).comp contMDiff_coe_M1)
    have hvc : ContDiff ℝ ∞ (fun r : ℝ => fromE1 (V (r : M1))) :=
      contMDiff_iff_contDiff.1 (((isSmoothVF_M1_iff V).1 hV).comp contMDiff_coe_M1)
    have hdfV := contMDiff_dirDeriv_M1 hf hV
    have hdfU := contMDiff_dirDeriv_M1 hf hU
    rw [dirDeriv_M1_coe hf q ((roundNabla U V - roundNabla V U) (q : M1)),
      dirDeriv_M1_coe hdfV q (U (q : M1)), dirDeriv_M1_coe hdfU q (V (q : M1))]
    have heqV : (fun r : ℝ => dirDeriv (𝓡 1) f (r : M1) (V (r : M1))) =
        fun r => deriv (fun s : ℝ => f (s : M1)) r * fromE1 (V (r : M1)) :=
      funext fun r => dirDeriv_M1_coe hf r (V (r : M1))
    have heqU : (fun r : ℝ => dirDeriv (𝓡 1) f (r : M1) (U (r : M1))) =
        fun r => deriv (fun s : ℝ => f (s : M1)) r * fromE1 (U (r : M1)) :=
      funext fun r => dirDeriv_M1_coe hf r (U (r : M1))
    have hdV : deriv (fun r : ℝ => deriv (fun s : ℝ => f (s : M1)) r * fromE1 (V (r : M1))) q =
        deriv (deriv (fun s : ℝ => f (s : M1))) q * fromE1 (V (q : M1)) +
        deriv (fun s : ℝ => f (s : M1)) q * deriv (fun r : ℝ => fromE1 (V (r : M1))) q :=
      (((hdfc.differentiable smooth_ne_zero q).hasDerivAt).mul
        ((hvc.differentiable smooth_ne_zero q).hasDerivAt)).deriv
    have hdU : deriv (fun r : ℝ => deriv (fun s : ℝ => f (s : M1)) r * fromE1 (U (r : M1))) q =
        deriv (deriv (fun s : ℝ => f (s : M1))) q * fromE1 (U (q : M1)) +
        deriv (fun s : ℝ => f (s : M1)) q * deriv (fun r : ℝ => fromE1 (U (r : M1))) q :=
      (((hdfc.differentiable smooth_ne_zero q).hasDerivAt).mul
        ((huc.differentiable smooth_ne_zero q).hasDerivAt)).deriv
    rw [heqV, heqU, hdV, hdU]
    have hsub : fromE1 ((roundNabla U V - roundNabla V U) (q : M1)) =
        deriv (fun r : ℝ => fromE1 (V (r : M1))) q * fromE1 (U (q : M1)) -
        deriv (fun r : ℝ => fromE1 (U (r : M1))) q * fromE1 (V (q : M1)) := by
      change dirDeriv (𝓡 1) (fun y => fromE1 (V y)) (q : M1) (U (q : M1)) -
        dirDeriv (𝓡 1) (fun y => fromE1 (U y)) (q : M1) (V (q : M1)) = _
      rw [dirDeriv_M1_coe ((isSmoothVF_M1_iff V).1 hV) q (U (q : M1)),
        dirDeriv_M1_coe ((isSmoothVF_M1_iff U).1 hU) q (V (q : M1))]
    rw [hsub]; ring
  · intro U V W _ hV hW x
    obtain ⟨q, rfl⟩ := QuotientAddGroup.mk_surjective x
    have hvw : ContMDiff (𝓡 1) 𝓘(ℝ) ∞ (fun y => roundG y (V y) (W y)) :=
      ((isSmoothVF_M1_iff V).1 hV).mul ((isSmoothVF_M1_iff W).1 hW)
    have hvc : ContDiff ℝ ∞ (fun r : ℝ => fromE1 (V (r : M1))) :=
      contMDiff_iff_contDiff.1 (((isSmoothVF_M1_iff V).1 hV).comp contMDiff_coe_M1)
    have hwc : ContDiff ℝ ∞ (fun r : ℝ => fromE1 (W (r : M1))) :=
      contMDiff_iff_contDiff.1 (((isSmoothVF_M1_iff W).1 hW).comp contMDiff_coe_M1)
    have hdVW : deriv (fun r : ℝ => fromE1 (V (r : M1)) * fromE1 (W (r : M1))) q =
        deriv (fun r : ℝ => fromE1 (V (r : M1))) q * fromE1 (W (q : M1)) +
        fromE1 (V (q : M1)) * deriv (fun r : ℝ => fromE1 (W (r : M1))) q :=
      (((hvc.differentiable smooth_ne_zero q).hasDerivAt).mul
        ((hwc.differentiable smooth_ne_zero q).hasDerivAt)).deriv
    rw [dirDeriv_M1_coe hvw q (U (q : M1))]
    change deriv (fun r : ℝ => fromE1 (V (r : M1)) * fromE1 (W (r : M1))) q *
        fromE1 (U (q : M1)) =
      dirDeriv (𝓡 1) (fun y => fromE1 (V y)) (q : M1) (U (q : M1)) * fromE1 (W (q : M1)) +
      fromE1 (V (q : M1)) * dirDeriv (𝓡 1) (fun y => fromE1 (W y)) (q : M1) (U (q : M1))
    rw [hdVW,
      dirDeriv_M1_coe ((isSmoothVF_M1_iff V).1 hV) q (U (q : M1)),
      dirDeriv_M1_coe ((isSmoothVF_M1_iff W).1 hW) q (U (q : M1))]
    ring

private noncomputable def horCLM : E1 × D1 →L[ℝ] ℝ :=
  d1Cov.comp (ContinuousLinearMap.fst ℝ E1 D1)

private noncomputable def verCLM : E1 × D1 →L[ℝ] ℝ :=
  (ContinuousLinearMap.apply ℝ ℝ e1Vec).comp (ContinuousLinearMap.snd ℝ E1 D1)

private noncomputable def toE2CLM : E1 × D1 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  horCLM.smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    verCLM.smulRight (EuclideanSpace.single 1 (1 : ℝ))

private noncomputable def rotE2CLM : E1 × D1 →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
  (-verCLM).smulRight (EuclideanSpace.single 0 (1 : ℝ)) +
    horCLM.smulRight (EuclideanSpace.single 1 (1 : ℝ))

private noncomputable def canOmegaCLM : E1 × D1 →L[ℝ] E1 × D1 →L[ℝ] ℝ :=
  (toE2CLM.precomp ℝ).comp ((innerSL ℝ).comp rotE2CLM)

private noncomputable def canGHatCLM : E1 × D1 →L[ℝ] E1 × D1 →L[ℝ] ℝ :=
  (toE2CLM.precomp ℝ).comp ((innerSL ℝ).comp toE2CLM)

private noncomputable def canOmega : TensorField2 IN N1 := fun _ => canOmegaCLM

private noncomputable def canGHat : TensorField2 IN N1 := fun _ => canGHatCLM

private noncomputable def canJHat : EndField IN N1 :=
  fun _ => ((-verCLM).smulRight ((e1Vec, (0 : D1)) : E1 × D1) +
    horCLM.smulRight (((0 : E1), d1Cov) : E1 × D1) : E1 × D1 →L[ℝ] E1 × D1)

private lemma d1Cov_e1Vec : d1Cov e1Vec = 1 := rfl

private lemma e2_inner_basis :
    inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.single 0 1) = 1 ∧
    inner ℝ (EuclideanSpace.single (0 : Fin 2) (1 : ℝ)) (EuclideanSpace.single 1 1) = 0 ∧
    inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (EuclideanSpace.single 0 1) = 0 ∧
    inner ℝ (EuclideanSpace.single (1 : Fin 2) (1 : ℝ)) (EuclideanSpace.single 1 1) = 1 := by
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp [PiLp.inner_apply, PiLp.single_apply]

private lemma canOmega_apply (z : N1) (w₁ w₂ : E1 × D1) :
    canOmega z w₁ w₂ = (fromTanN w₁).1 * (fromTanN w₂).2 - (fromTanN w₁).2 * (fromTanN w₂).1 := by
  obtain ⟨h00, h01, h10, h11⟩ := e2_inner_basis
  set b0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set b1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have hr : rotE2CLM w₁ = (-verCLM w₁) • b0 + (horCLM w₁) • b1 := rfl
  have ht : toE2CLM w₂ = (horCLM w₂) • b0 + (verCLM w₂) • b1 := rfl
  change inner ℝ (rotE2CLM w₁) (toE2CLM w₂) = horCLM w₁ * verCLM w₂ - verCLM w₁ * horCLM w₂
  rw [hr, ht, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    h00, h01, h10, h11]
  ring

private lemma canGHat_apply (z : N1) (w₁ w₂ : E1 × D1) :
    canGHat z w₁ w₂ = (fromTanN w₁).1 * (fromTanN w₂).1 + (fromTanN w₁).2 * (fromTanN w₂).2 := by
  obtain ⟨h00, h01, h10, h11⟩ := e2_inner_basis
  set b0 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 (1 : ℝ)
  set b1 : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 (1 : ℝ)
  have ht1 : toE2CLM w₁ = (horCLM w₁) • b0 + (verCLM w₁) • b1 := rfl
  have ht2 : toE2CLM w₂ = (horCLM w₂) • b0 + (verCLM w₂) • b1 := rfl
  change inner ℝ (toE2CLM w₁) (toE2CLM w₂) = horCLM w₁ * horCLM w₂ + verCLM w₁ * verCLM w₂
  rw [ht1, ht2, inner_add_left, inner_add_right, inner_add_right,
    real_inner_smul_left, real_inner_smul_left, real_inner_smul_left, real_inner_smul_left,
    real_inner_smul_right, real_inner_smul_right, real_inner_smul_right, real_inner_smul_right,
    h00, h01, h10, h11]
  ring

private lemma fromTanN_canJHat (z : N1) (w : E1 × D1) :
    fromTanN (canJHat z w) = (-(fromTanN w).2, (fromTanN w).1) := by
  have he : (canJHat z w : E1 × D1) = ((-verCLM w) • e1Vec, (horCLM w) • d1Cov) := by
    change (-verCLM w) • ((e1Vec, (0 : D1)) : E1 × D1) +
      (horCLM w) • (((0 : E1), d1Cov) : E1 × D1) = _
    apply Prod.ext <;> simp
  rw [he]; ext <;> simp [fromTanN, horCLM, verCLM, d1Cov_e1Vec]

private lemma liouvilleForm_N1 (z : N1) (w : E1 × D1) :
    liouvilleForm 1 M1 z w = fibCoord z * (fromTanN w).1 := by
  unfold liouvilleForm
  rw [mfderiv_proj_N1]
  have hsm := (z.snd : D1).map_smul (fromE1 w.1) e1Vec
  have heq : (z.snd : D1) w.1 = (z.snd : D1) (fromE1 w.1 • e1Vec) :=
    congrArg (fun v : E1 => (z.snd : D1) v) (e1_decomp w.1)
  have hz : (z.snd : D1) w.1 = fromE1 w.1 * (z.snd : D1) e1Vec := heq.trans hsm
  exact hz.trans (mul_comm _ _)

private lemma isCanonicalSymplectic_canOmega : IsCanonicalSymplecticForm 1 M1 canOmega := by
  refine ⟨fun U V hU hV => ?_, fun U V W hU hV hW z => ?_⟩
  · have hu := (isSmoothVF_N1_iff U).1 hU
    have hv := (isSmoothVF_N1_iff V).1 hV
    have heq : (fun y => canOmega y (U y) (V y)) = fun y =>
        (fromTanN (U y)).1 * (fromTanN (V y)).2 - (fromTanN (U y)).2 * (fromTanN (V y)).1 :=
      funext fun y => canOmega_apply y (U y) (V y)
    rw [heq]
    exact ((cm_fst hu).mul (cm_snd hv)).sub ((cm_snd hu).mul (cm_fst hv))
  · obtain ⟨p, rfl⟩ := covN_surjective z
    have hu := (isSmoothVF_N1_iff U).1 hU
    have hv := (isSmoothVF_N1_iff V).1 hV
    have hlV : ContMDiff IN 𝓘(ℝ) ∞ (fun y => liouvilleForm 1 M1 y (V y)) := by
      have he : (fun y => liouvilleForm 1 M1 y (V y)) =
          fun y => fibCoord y * (fromTanN (V y)).1 :=
        funext fun y => liouvilleForm_N1 y (V y)
      rw [he]; exact contMDiff_fibCoord.mul (cm_fst hv)
    have hlU : ContMDiff IN 𝓘(ℝ) ∞ (fun y => liouvilleForm 1 M1 y (U y)) := by
      have he : (fun y => liouvilleForm 1 M1 y (U y)) =
          fun y => fibCoord y * (fromTanN (U y)).1 :=
        funext fun y => liouvilleForm_N1 y (U y)
      rw [he]; exact contMDiff_fibCoord.mul (cm_fst hu)
    -- Identify `(fromTanN (W (covN p))).1` by applying `hW.2` to a smooth bump `q` near `p.1`!
    set fLoc : N1 → ℝ := fun y =>
      open Classical in if y.proj ∈ (angleChart 0).source then
        Real.smoothTransition (2 - |fromE1 (angleChart 0 y.proj)|) * fromE1 (angleChart 0 y.proj)
      else 0
    -- Even simpler: shift `fQ(y) = ψ(q - p.1) * (q - p.1)` with `ψ = 1` on `[-1/2, 1/2]`, `0` outside `(-1, 1)`!
    set ψ : ℝ → ℝ := fun r =>
      Real.smoothTransition ((r + 1) / (1 / 2)) * Real.smoothTransition ((1 - r) / (1 / 2)) * r
    have hψ_smooth : ContDiff ℝ ∞ ψ :=
      ((Real.smoothTransition.contDiff.comp ((contDiff_id.add contDiff_const).div_const _)).mul
        (Real.smoothTransition.contDiff.comp ((contDiff_const.sub contDiff_id).div_const _))).mul
      contDiff_id
    have hψ_id : ∀ r, |r| ≤ 1 / 2 → ψ r = r := by
      intro r hr; rw [abs_le] at hr; dsimp [ψ]
      rw [Real.smoothTransition.one_of_one_le (by norm_num; linarith),
        Real.smoothTransition.one_of_one_le (by norm_num; linarith), one_mul, one_mul]
    have hψ_zero : ∀ r, 1 ≤ |r| → ψ r = 0 := by
      intro r hr; dsimp [ψ]
      rcases le_or_gt r 0 with hn | hp
      · rw [abs_of_nonpos hn] at hr
        rw [Real.smoothTransition.zero_of_nonpos (by norm_num; linarith), zero_mul, zero_mul]
      · rw [abs_of_pos hp] at hr
        have hz : Real.smoothTransition ((1 - r) / (1 / 2)) = 0 :=
          Real.smoothTransition.zero_of_nonpos (by norm_num; linarith)
        rw [hz, mul_zero, zero_mul]
    set perQ : ℝ → ℝ := fun q => ψ (q - p.1 - (⌊(q - p.1 + 2) / 4⌋ : ℝ) * 4)
    have hperQ_per : ∀ q (k : ℤ), perQ (q + (k : ℝ) * 4) = perQ q := by
      intro q k; dsimp [perQ]
      have harg : (q + (k : ℝ) * 4 - p.1 + 2) / 4 = (q - p.1 + 2) / 4 + (k : ℤ) := by ring
      rw [harg, Int.floor_add_intCast]; push_cast; congr 1; ring
    have hperQ_near : ∀ q, |q - p.1| < 1 / 2 → perQ q = q - p.1 := by
      intro q hq; rw [abs_lt] at hq; dsimp [perQ]
      have hfl : ⌊(q - p.1 + 2) / 4⌋ = 0 :=
        Int.floor_eq_iff.2 ⟨by norm_num; linarith, by norm_num; linarith⟩
      rw [hfl]; simp only [Int.cast_zero, zero_mul, sub_zero]
      exact hψ_id _ (abs_le.2 ⟨le_of_lt hq.1, le_of_lt hq.2⟩)
    have hperQ_smooth : ContDiff ℝ ∞ perQ := by
      rw [contDiff_iff_contDiffAt]; intro q
      set k : ℤ := ⌊(q - p.1 + 2) / 4⌋
      set r := q - p.1 - (k : ℝ) * 4
      have hr1 : -2 ≤ r := by have := Int.floor_le ((q - p.1 + 2) / 4); dsimp [r, k] at *; linarith
      have hr2 : r < 2 := by
        have := Int.lt_floor_add_one ((q - p.1 + 2) / 4); dsimp [r, k] at *; linarith
      by_cases hmid : -3 / 2 < r ∧ r < 3 / 2
      · have hev : perQ =ᶠ[nhds q] fun s => ψ (s - p.1 - (k : ℝ) * 4) := by
          filter_upwards [Metric.ball_mem_nhds q (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
          dsimp [perQ]
          have hfl : ⌊(s - p.1 + 2) / 4⌋ = k :=
            Int.floor_eq_iff.2 ⟨by dsimp [r] at hmid; linarith, by dsimp [r] at hmid; linarith⟩
          rw [hfl]
        exact ((hψ_smooth.comp ((contDiff_id.sub contDiff_const).sub contDiff_const)).contDiffAt
          ).congr_of_eventuallyEq hev
      · have hev : perQ =ᶠ[nhds q] fun _ => (0 : ℝ) := by
          filter_upwards [Metric.ball_mem_nhds q (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
          rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hs
          dsimp [perQ]
          set ks : ℤ := ⌊(s - p.1 + 2) / 4⌋
          set rs := s - p.1 - (ks : ℝ) * 4
          refine hψ_zero rs ?_
          have hdiff : rs - r = (s - q) - ((ks - k : ℤ) : ℝ) * 4 := by
            dsimp [rs, r]; push_cast; ring
          have hrs1 : -2 ≤ rs := by
            have := Int.floor_le ((s - p.1 + 2) / 4); dsimp [rs, ks] at *; linarith
          have hrs2 : rs < 2 := by
            have := Int.lt_floor_add_one ((s - p.1 + 2) / 4); dsimp [rs, ks] at *; linarith
          by_cases hk0 : ks = k
          · have : ks - k = 0 := sub_eq_zero.2 hk0
            rw [this] at hdiff; simp at hdiff
            by_cases hl : r ≤ -3 / 2
            · rw [abs_of_nonpos (by linarith)]; linarith
            · have : 3 / 2 ≤ r := by
                by_contra hlt; exact hmid ⟨lt_of_not_ge hl, lt_of_not_ge hlt⟩
              rw [abs_of_nonneg (by linarith)]; linarith
          · have hge1 : (1 : ℝ) ≤ |(ks - k : ℤ)| := by
              have : (1 : ℤ) ≤ |ks - k| := Int.one_le_abs (sub_ne_zero.2 hk0)
              exact_mod_cast this
            rcases le_or_gt (ks - k) 0 with hkn | hkp
            · have hle : ((ks - k : ℤ) : ℝ) ≤ -1 := by
                have : ks - k ≤ -1 := by
                  rcases lt_or_eq_of_le hkn with hlt | heq
                  · omega
                  · exact absurd (sub_eq_zero.1 heq) hk0
                exact_mod_cast this
              clear hge1
              have : 1 ≤ rs := by linarith
              rw [abs_of_nonneg (by linarith)]; exact this
            · have hge : (1 : ℝ) ≤ ((ks - k : ℤ) : ℝ) := by
                have : (1 : ℤ) ≤ ks - k := by omega
                exact_mod_cast this
              clear hge1
              have : rs ≤ -1 := by linarith
              rw [abs_of_nonpos (by linarith)]; linarith
        exact contDiffAt_const.congr_of_eventuallyEq hev
    clear fLoc
    set fN : N1 → ℝ := fun y =>
      Quotient.liftOn' y.proj perQ (fun a b hab => by
        obtain ⟨k, hk⟩ := (coe_eq_iff a b).1
          (QuotientAddGroup.eq.2 (QuotientAddGroup.leftRel_apply.1 hab))
        rw [show a = b + (k : ℝ) * 4 by linarith, hperQ_per])
    have hfN_cov : fN ∘ covN = fun r : ℝ × ℝ => perQ r.1 := rfl
    have hfN_smooth : ContMDiff IN 𝓘(ℝ) ∞ fN :=
      contMDiff_N1_iff_cov.2 (by rw [hfN_cov]; exact hperQ_smooth.comp contDiff_fst)
    have hbr := hW.2 fN hfN_smooth (covN p)
    -- Compute `pderiv1 (fN ∘ covN) r = 1`, `pderiv2 (fN ∘ covN) r = 0` for `|r.1 - p.1| < 1/4`
    have hpd_fN : ∀ r : ℝ × ℝ, |r.1 - p.1| < 1 / 4 →
        pderiv1 (fN ∘ covN) r = 1 ∧ pderiv2 (fN ∘ covN) r = 0 := by
      intro r hr
      refine ⟨?_, ?_⟩
      · unfold pderiv1
        have hev : (fun s : ℝ => perQ s) =ᶠ[nhds r.1] fun s => s - p.1 := by
          filter_upwards [Metric.ball_mem_nhds r.1 (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
          rw [Metric.mem_ball, Real.dist_eq] at hs
          exact hperQ_near s (by rw [abs_lt] at hr hs ⊢; exact ⟨by linarith, by linarith⟩)
        change deriv perQ r.1 = 1
        rw [hev.deriv_eq]; exact (((hasDerivAt_id r.1).sub_const p.1).deriv).trans (by norm_num)
      · unfold pderiv2
        change deriv (fun _ : ℝ => perQ r.1) r.2 = 0
        exact deriv_const r.2 (perQ r.1)
    set u1 : ℝ × ℝ → ℝ := fun r => (fromTanN (U (covN r))).1
    set u2 : ℝ × ℝ → ℝ := fun r => (fromTanN (U (covN r))).2
    set v1 : ℝ × ℝ → ℝ := fun r => (fromTanN (V (covN r))).1
    set v2 : ℝ × ℝ → ℝ := fun r => (fromTanN (V (covN r))).2
    have hu1s : ContDiff ℝ ∞ u1 := contMDiff_iff_contDiff.1 ((cm_fst hu).comp contMDiff_covN)
    have hu2s : ContDiff ℝ ∞ u2 := contMDiff_iff_contDiff.1 ((cm_snd hu).comp contMDiff_covN)
    have hv1s : ContDiff ℝ ∞ v1 := contMDiff_iff_contDiff.1 ((cm_fst hv).comp contMDiff_covN)
    have hv2s : ContDiff ℝ ∞ v2 := contMDiff_iff_contDiff.1 ((cm_snd hv).comp contMDiff_covN)
    have hdfV_s : ContMDiff IN 𝓘(ℝ) ∞ (fun y => dirDeriv IN fN y (V y)) := by
      refine contMDiff_N1_iff_cov.2 ?_
      have heq : ((fun y => dirDeriv IN fN y (V y)) ∘ covN) =
          fun r => pderiv1 (fN ∘ covN) r * v1 r + pderiv2 (fN ∘ covN) r * v2 r :=
        funext fun r => dirDeriv_N1_cov hfN_smooth r (V (covN r))
      rw [heq]
      have hfc : ContDiff ℝ ∞ (fN ∘ covN) := by rw [hfN_cov]; exact hperQ_smooth.comp contDiff_fst
      exact ((contDiff_pderiv1 hfc).mul hv1s).add ((contDiff_pderiv2 hfc).mul hv2s)
    have hdfU_s : ContMDiff IN 𝓘(ℝ) ∞ (fun y => dirDeriv IN fN y (U y)) := by
      refine contMDiff_N1_iff_cov.2 ?_
      have heq : ((fun y => dirDeriv IN fN y (U y)) ∘ covN) =
          fun r => pderiv1 (fN ∘ covN) r * u1 r + pderiv2 (fN ∘ covN) r * u2 r :=
        funext fun r => dirDeriv_N1_cov hfN_smooth r (U (covN r))
      rw [heq]
      have hfc : ContDiff ℝ ∞ (fN ∘ covN) := by rw [hfN_cov]; exact hperQ_smooth.comp contDiff_fst
      exact ((contDiff_pderiv1 hfc).mul hu1s).add ((contDiff_pderiv2 hfc).mul hu2s)
    have hp0 := hpd_fN p (by simp)
    rw [dirDeriv_N1_cov hfN_smooth p (W (covN p)), hp0.1, hp0.2, one_mul, zero_mul, add_zero,
      dirDeriv_N1_cov hdfV_s p (U (covN p)), dirDeriv_N1_cov hdfU_s p (V (covN p))] at hbr
    have hpd_df : ∀ (g : N1 → ℝ) (_hg : ContMDiff IN 𝓘(ℝ) ∞ g) (h : ℝ × ℝ → ℝ),
        (∀ r : ℝ × ℝ, |r.1 - p.1| < 1 / 4 → g (covN r) = h r) →
        pderiv1 (g ∘ covN) p = pderiv1 h p ∧ pderiv2 (g ∘ covN) p = pderiv2 h p := by
      intro g _ h hloc
      refine ⟨?_, ?_⟩
      · unfold pderiv1
        refine Filter.EventuallyEq.deriv_eq ?_
        filter_upwards [Metric.ball_mem_nhds p.1 (by norm_num : (0 : ℝ) < 1 / 4)] with s hs
        rw [Metric.mem_ball, Real.dist_eq] at hs; exact hloc (s, p.2) hs
      · unfold pderiv2
        refine Filter.EventuallyEq.deriv_eq ?_
        exact Filter.Eventually.of_forall fun s => hloc (p.1, s) (by simp)
    have hdV_loc := hpd_df _ hdfV_s v1 (fun r hr => by
      rw [dirDeriv_N1_cov hfN_smooth r (V (covN r)), (hpd_fN r hr).1, (hpd_fN r hr).2]; ring)
    have hdU_loc := hpd_df _ hdfU_s u1 (fun r hr => by
      rw [dirDeriv_N1_cov hfN_smooth r (U (covN r)), (hpd_fN r hr).1, (hpd_fN r hr).2]; ring)
    rw [hdV_loc.1, hdV_loc.2, hdU_loc.1, hdU_loc.2] at hbr
    -- Now expand RHS of `IsCanonicalSymplecticForm`:
    rw [dirDeriv_N1_cov hlV p (U (covN p)), dirDeriv_N1_cov hlU p (V (covN p)),
      liouvilleForm_N1 (covN p) (W (covN p)), hbr, canOmega_apply (covN p) (U (covN p)) (V (covN p))]
    have hfib_cov : ∀ r : ℝ × ℝ, fibCoord (covN r) = r.2 := fibCoord_covN
    have hlV_cov : ((fun y => liouvilleForm 1 M1 y (V y)) ∘ covN) = fun r => r.2 * v1 r :=
      funext fun r => (liouvilleForm_N1 (covN r) (V (covN r))).trans (by rw [hfib_cov])
    have hlU_cov : ((fun y => liouvilleForm 1 M1 y (U y)) ∘ covN) = fun r => r.2 * u1 r :=
      funext fun r => (liouvilleForm_N1 (covN r) (U (covN r))).trans (by rw [hfib_cov])
    have hp1_lV : pderiv1 (fun r : ℝ × ℝ => r.2 * v1 r) p = p.2 * pderiv1 v1 p := by
      unfold pderiv1
      have hv1d := ((hv1s.comp (contDiff_id.prodMk (contDiff_const (c := p.2)))).differentiable
        smooth_ne_zero p.1).hasDerivAt
      exact (hv1d.const_mul p.2).deriv
    have hp2_lV : pderiv2 (fun r : ℝ × ℝ => r.2 * v1 r) p = v1 p + p.2 * pderiv2 v1 p := by
      unfold pderiv2
      have hv1d := ((hv1s.comp ((contDiff_const (c := p.1)).prodMk contDiff_id)).differentiable
        smooth_ne_zero p.2).hasDerivAt
      have h := ((hasDerivAt_id p.2).mul hv1d).deriv
      change deriv (fun s : ℝ => s * v1 (p.1, s)) p.2 =
        1 * v1 p + p.2 * pderiv2 v1 p at h
      rw [one_mul] at h; exact h
    have hp1_lU : pderiv1 (fun r : ℝ × ℝ => r.2 * u1 r) p = p.2 * pderiv1 u1 p := by
      unfold pderiv1
      have hu1d := ((hu1s.comp (contDiff_id.prodMk (contDiff_const (c := p.2)))).differentiable
        smooth_ne_zero p.1).hasDerivAt
      exact (hu1d.const_mul p.2).deriv
    have hp2_lU : pderiv2 (fun r : ℝ × ℝ => r.2 * u1 r) p = u1 p + p.2 * pderiv2 u1 p := by
      unfold pderiv2
      have hu1d := ((hu1s.comp ((contDiff_const (c := p.1)).prodMk contDiff_id)).differentiable
        smooth_ne_zero p.2).hasDerivAt
      have h := ((hasDerivAt_id p.2).mul hu1d).deriv
      change deriv (fun s : ℝ => s * u1 (p.1, s)) p.2 =
        1 * u1 p + p.2 * pderiv2 u1 p at h
      rw [one_mul] at h; exact h
    rw [hlV_cov, hlU_cov, hp1_lV, hp2_lV, hp1_lU, hp2_lU, hfib_cov]
    change (fromTanN (U (covN p))).1 * (fromTanN (V (covN p))).2 -
        (fromTanN (U (covN p))).2 * (fromTanN (V (covN p))).1 =
      -(p.2 * pderiv1 v1 p * u1 p + (v1 p + p.2 * pderiv2 v1 p) * u2 p -
        (p.2 * pderiv1 u1 p * v1 p + (u1 p + p.2 * pderiv2 u1 p) * v2 p) -
        p.2 * (pderiv1 v1 p * u1 p + pderiv2 v1 p * u2 p -
          (pderiv1 u1 p * v1 p + pderiv2 u1 p * v2 p)))
    change u1 p * v2 p - u2 p * v1 p = _
    ring

private lemma isSasaki_canGHat : IsSasakiMetric 1 M1 roundG roundNabla canGHat := by
  refine ⟨⟨fun U V hU hV => ?_, fun z w₁ w₂ => ?_, fun z w hw => ?_⟩, ?_⟩
  · have hu := (isSmoothVF_N1_iff U).1 hU
    have hv := (isSmoothVF_N1_iff V).1 hV
    have heq : (fun y => canGHat y (U y) (V y)) = fun y =>
        (fromTanN (U y)).1 * (fromTanN (V y)).1 + (fromTanN (U y)).2 * (fromTanN (V y)).2 :=
      funext fun y => canGHat_apply y (U y) (V y)
    rw [heq]; exact ((cm_fst hu).mul (cm_fst hv)).add ((cm_snd hu).mul (cm_snd hv))
  · rw [canGHat_apply z w₁ w₂, canGHat_apply z w₂ w₁]; ring
  · rw [canGHat_apply z w w]
    have hne : fromTanN w ≠ (0, 0) := fun h => hw (fromTanN_inj (a := w) (b := (0 : E1 × D1)) h)
    rcases not_and_or.1 (fun h : (fromTanN w).1 = 0 ∧ (fromTanN w).2 = 0 =>
      hne (Prod.ext h.1 h.2)) with h1 | h2
    · exact add_pos_of_pos_of_nonneg (mul_self_pos.2 h1) (mul_self_nonneg _)
    · exact add_pos_of_nonneg_of_pos (mul_self_nonneg _) (mul_self_pos.2 h2)
  · intro z w₁ w₂ β₁ β₂ u₁ u₂ hβ₁ hβ₂ hu₁ hu₂
    have hvert : ∀ (w : E1 × D1) (β : CF1 z.proj) (u : E1),
        IsVerticalCovDeriv 1 M1 roundNabla z w β →
        (∀ y : E1, roundG z.proj u y = β y) → fromE1 u = (fromTanN w).2 := by
      intro w β u hβ hu
      obtain ⟨p, hp⟩ := covN_surjective z
      set dw := fromTanN w
      set γ : ℝ → N1 := fun s => covN (p.1 + s * dw.1, p.2 + s * dw.2)
      have hγ_s : ContMDiff 𝓘(ℝ) IN ∞ γ :=
        contMDiff_covN.comp (contMDiff_iff_contDiff.2
          ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk
           (contDiff_const.add (contDiff_id.mul contDiff_const))))
      have hγ0 : γ 0 = z := by dsimp [γ]; simp [hp]
      have hγv : curveVelocity IN γ 0 = w := by
        set lin : ℝ → ℝ × ℝ := fun s => (p.1 + s * dw.1, p.2 + s * dw.2)
        have hlin : ContDiff ℝ ∞ lin :=
          ((contDiff_const.add (contDiff_id.mul contDiff_const)).prodMk
           (contDiff_const.add (contDiff_id.mul contDiff_const)))
        have hcv : cvel lin 0 = dw := Prod.ext
          ((((hasDerivAt_id (0 : ℝ)).mul_const dw.1).const_add p.1 |>.congr_deriv (by ring)).deriv)
          ((((hasDerivAt_id (0 : ℝ)).mul_const dw.2).const_add p.2 |>.congr_deriv (by ring)).deriv)
        change curveVelocity IN (covN ∘ lin) 0 = w
        rw [curveVelocity_covN hlin 0, hcv]; exact toTanN_fromTanN w
      set U : VectorField (𝓡 1) M1 := fun _ => w.1
      set V : VectorField (𝓡 1) M1 := fun _ => e1Vec
      have hUs : IsSmoothVectorField (𝓡 1) U :=
        (isSmoothVF_M1_iff U).2 (contMDiff_const (c := fromE1 w.1))
      have hVs : IsSmoothVectorField (𝓡 1) V :=
        (isSmoothVF_M1_iff V).2 (contMDiff_const (c := fromE1 e1Vec))
      have hUz : U z.proj = mfderiv IN (𝓡 1) TotalSpace.proj z w := by
        rw [mfderiv_proj_N1]; rfl
      have hval := hβ γ hγ_s hγ0 hγv U V hUs hVs hUz
      have hnab : roundNabla U V z.proj = 0 := by
        change toE1 (mfderiv (𝓡 1) 𝓘(ℝ) (fun _ : M1 => (1 : ℝ)) z.proj w.1) = 0
        rw [mfderiv_const]; ext i; fin_cases i; rfl
      have hγeval : (fun s : ℝ => (γ s).snd (V (γ s).proj)) = fun s => p.2 + s * dw.2 := by
        ext s; change ((p.2 + s * dw.2) • d1Cov) e1Vec = p.2 + s * dw.2
        rw [smul_apply, smul_eq_mul, d1Cov_e1Vec, mul_one]
      rw [hnab, map_zero, sub_zero, hγeval] at hval
      have hd : deriv (fun s : ℝ => p.2 + s * dw.2) 0 = dw.2 :=
        ((((hasDerivAt_id (0 : ℝ)).mul_const dw.2).const_add p.2).congr_deriv (by ring)).deriv
      rw [hd] at hval
      have hu1' := hu e1Vec
      change fromE1 u * 1 = β e1Vec at hu1'
      rw [mul_one, show β e1Vec = β (V z.proj) from rfl, hval] at hu1'
      exact hu1'
    have h1 := hvert w₁ β₁ u₁ hβ₁ hu₁
    have h2 := hvert w₂ β₂ u₂ hβ₂ hu₂
    rw [canGHat_apply z w₁ w₂, mfderiv_proj_N1]
    change (fromTanN w₁).1 * (fromTanN w₂).1 + (fromTanN w₁).2 * (fromTanN w₂).2 =
      fromE1 (w₁ : E1 × D1).1 * fromE1 (w₂ : E1 × D1).1 + fromE1 u₁ * fromE1 u₂
    rw [h1, h2]; rfl

private lemma isCanonicalACS_canJHat : IsCanonicalSasakiACS 1 M1 canOmega canGHat canJHat := by
  refine ⟨fun U hU => ?_, fun z w => ?_, fun z w₁ w₂ => ?_⟩
  · rw [isSmoothVF_N1_iff]
    have hu := (isSmoothVF_N1_iff U).1 hU
    have heq : (fun z => fromTanN (canJHat z (U z))) =
        fun z => (-(fromTanN (U z)).2, (fromTanN (U z)).1) :=
      funext fun z => fromTanN_canJHat z (U z)
    rw [heq]; exact ((contDiff_neg.contMDiff.comp (cm_snd hu))).prodMk_space (cm_fst hu)
  · apply fromTanN_inj
    have hn : fromTanN (-(w : E1 × D1)) = -fromTanN w := fromTanN.map_neg w
    rw [fromTanN_canJHat z (canJHat z w), fromTanN_canJHat z w]
    exact (Prod.ext (by simp) (by simp)).trans hn.symm
  · rw [canOmega_apply z w₁ (canJHat z w₂), fromTanN_canJHat z w₂, canGHat_apply z w₁ w₂]; ring

private noncomputable def circleSasaki : CotangentSasakiData 1 M1 roundG where
  nabla := roundNabla
  omega := canOmega
  gHat := canGHat
  JHat := canJHat
  isLeviCivita := isLeviCivita_roundNabla
  isSymplectic := isCanonicalSymplectic_canOmega
  isSasaki := isSasaki_canGHat
  isCanonicalACS := isCanonicalACS_canJHat

/-- Explicit countable chart-compact exhaustion of `N1 = T*M1`. -/
private noncomputable def exhBasePt (i : ℕ) : N1 :=
  if i % 2 = 0 then covN (0, 0) else covN (2, 0)

private noncomputable def exhCompact (i : ℕ) : Set (E1 × D1) :=
  (toE1 '' Set.Icc (-3 / 2 : ℝ) (3 / 2)) ×ˢ Metric.closedBall (0 : D1) (((i / 2 : ℕ) : ℝ) + 1)

private lemma two_not_mem_angleChart_zero : ((2 : ℝ) : M1) ∉ (angleChart 0).source := by
  rintro ⟨a, ha, ha_eq⟩
  obtain ⟨k, hk⟩ := (coe_eq_iff a 2).1 ha_eq
  have h1 : (-1 : ℝ) < (k : ℝ) := by linarith [ha.1]
  have h2 : (k : ℝ) < 0 := by linarith [ha.2]
  have hk1 : (-1 : ℤ) < k := by exact_mod_cast h1
  have hk2 : k < (0 : ℤ) := by exact_mod_cast h2
  omega

private noncomputable def circleExh : ChartCompactExhaustion IN N1 where
  chart i := chartAt (ModelProd E1 D1) (exhBasePt i)
  compactSet i := exhCompact i
  chart_mem i := chart_mem_atlas _ _
  isCompact_set i := by
    have : FiniteDimensional ℝ D1 := inferInstance
    have : ProperSpace D1 := FiniteDimensional.proper ℝ D1
    exact (isCompact_Icc.image contDiff_toE1.continuous).prod (isCompact_closedBall _ _)
  subset_target i := by
    rintro ⟨v, α⟩ ⟨⟨r, hr, rfl⟩, _⟩
    have htar : (chartAt (ModelProd E1 D1) (exhBasePt i)).target =
        (chartAt E1 (exhBasePt i).proj).target ×ˢ (Set.univ : Set D1) := chartAt_N1_target _
    obtain ⟨c, _, hc⟩ := chartAt_M1_eq (exhBasePt i).proj
    refine ⟨(toE1 r, α), ?_, rfl⟩
    rw [htar, hc]
    exact ⟨⟨by change -2 < r; linarith [hr.1], by change r < 2; linarith [hr.2]⟩, trivial⟩
  covers z := by
    obtain ⟨q, hq⟩ := QuotientAddGroup.mk_surjective z.proj
    set α0 : D1 := z.snd
    obtain ⟨m, hm⟩ := exists_nat_gt ‖α0‖
    set k : ℤ := ⌊(q + 2) / 4⌋
    set r : ℝ := q - (k : ℝ) * 4
    have hr1 : -2 ≤ r := by have := Int.floor_le ((q + 2) / 4); dsimp [r, k] at *; linarith
    have hr2 : r < 2 := by have := Int.lt_floor_add_one ((q + 2) / 4); dsimp [r, k] at *; linarith
    have hzproj : z.proj = (r : M1) := by rw [← hq]; exact (coe_eq_iff q r).2 ⟨k, by dsimp [r]; ring⟩
    have hint_part : ∀ (s : ℝ) (idx : ℕ), s ∈ Set.Ioo (-3 / 2 : ℝ) (3 / 2) → m ≤ idx / 2 →
        (toE1 s, α0) ∈ interior (exhCompact idx) := by
      intro s idx hs hmi
      have hopen : IsOpen ((fromE1 ⁻¹' Set.Ioo (-3 / 2 : ℝ) (3 / 2)) ×ˢ
          Metric.ball (0 : D1) (((idx / 2 : ℕ) : ℝ) + 1)) :=
        (isOpen_Ioo.preimage contDiff_fromE1.continuous).prod Metric.isOpen_ball
      have hsub : (fromE1 ⁻¹' Set.Ioo (-3 / 2 : ℝ) (3 / 2)) ×ˢ
          Metric.ball (0 : D1) (((idx / 2 : ℕ) : ℝ) + 1) ⊆ exhCompact idx := by
        rintro ⟨v, α⟩ ⟨hv, hα⟩
        exact ⟨⟨fromE1 v, ⟨le_of_lt hv.1, le_of_lt hv.2⟩, toE1_fromE1 v⟩,
          Metric.ball_subset_closedBall hα⟩
      refine interior_maximal hsub hopen ⟨hs, ?_⟩
      rw [Metric.mem_ball, dist_zero_right]
      have : (m : ℝ) ≤ ((idx / 2 : ℕ) : ℝ) := Nat.cast_le.2 hmi
      linarith
    have hc0 : chartAt E1 (covN (0, 0)).proj = angleChart 0 :=
      if_pos ⟨0, ⟨by norm_num, by norm_num⟩, rfl⟩
    have hc2 : chartAt E1 (covN (2, 0)).proj = angleChart 2 :=
      if_neg two_not_mem_angleChart_zero
    by_cases hmid : -5 / 4 < r ∧ r < 5 / 4
    · refine ⟨2 * m, ?_, ?_⟩
      · have he : exhBasePt (2 * m) = covN (0, 0) := by simp [exhBasePt]
        rw [he, chartAt_N1_source, Set.mem_preimage, hc0, hzproj]
        exact ⟨r, ⟨by linarith, by linarith⟩, rfl⟩
      · have he : exhBasePt (2 * m) = covN (0, 0) := by simp [exhBasePt]
        have hsrc : z.proj ∈ (chartAt E1 (covN (0, 0)).proj).source := by
          rw [hc0, hzproj]; exact ⟨r, ⟨by linarith, by linarith⟩, rfl⟩
        change chartAt (ModelProd E1 D1) (exhBasePt (2 * m)) z ∈ interior (exhCompact (2 * m))
        rw [he, chartAt_N1_apply _ z hsrc, hc0, hzproj,
          angleChart_apply 0 r ⟨by linarith, by linarith⟩, sub_zero]
        exact hint_part r (2 * m) ⟨by linarith, by linarith⟩ (by omega)
    · set r' : ℝ := if r ≤ -5 / 4 then r + 4 else r
      have hr' : r' ∈ Set.Ioo (3 / 4 : ℝ) (13 / 4) := by
        dsimp [r']; split_ifs with h
        · exact ⟨by linarith, by linarith⟩
        · have : 5 / 4 ≤ r := by by_contra hlt; exact hmid ⟨lt_of_not_ge h, lt_of_not_ge hlt⟩
          exact ⟨by linarith, by linarith⟩
      have hz' : z.proj = (r' : M1) := by
        rw [hzproj]; dsimp [r']; split_ifs
        · exact (coe_eq_iff r (r + 4)).2 ⟨-1, by push_cast; ring⟩
        · rfl
      refine ⟨2 * m + 1, ?_, ?_⟩
      · have he : exhBasePt (2 * m + 1) = covN (2, 0) := by
          unfold exhBasePt; rw [if_neg (by omega)]
        rw [he, chartAt_N1_source, Set.mem_preimage, hc2, hz']
        exact ⟨r', ⟨by linarith [hr'.1], by linarith [hr'.2]⟩, rfl⟩
      · have he : exhBasePt (2 * m + 1) = covN (2, 0) := by
          unfold exhBasePt; rw [if_neg (by omega)]
        have hsrc : z.proj ∈ (chartAt E1 (covN (2, 0)).proj).source := by
          rw [hc2, hz']; exact ⟨r', ⟨by linarith [hr'.1], by linarith [hr'.2]⟩, rfl⟩
        change chartAt (ModelProd E1 D1) (exhBasePt (2 * m + 1)) z ∈
          interior (exhCompact (2 * m + 1))
        rw [he, chartAt_N1_apply _ z hsrc, hc2, hz',
          angleChart_apply 2 r' ⟨by linarith [hr'.1], by linarith [hr'.2]⟩]
        exact hint_part (r' - 2) (2 * m + 1)
          ⟨by linarith [hr'.1], by linarith [hr'.2]⟩ (by omega)

/-! ### Stacked scaled mushroom almost complex structure `J₀ ∈ J` -/

private noncomputable def scaleD (k : ℕ) : ℝ := (1 / 2 : ℝ) ^ (k + 1)
private noncomputable def centerP (k : ℕ) : ℝ := 4 * ((k : ℝ) + 1)

private lemma scaleD_pos (k : ℕ) : 0 < scaleD k := by unfold scaleD; positivity
private lemma scaleD_le_half (k : ℕ) : scaleD k ≤ 1 / 2 := by
  unfold scaleD
  calc (1 / 2 : ℝ) ^ (k + 1) = (1 / 2) ^ k * (1 / 2) := pow_succ _ _
    _ ≤ 1 * (1 / 2) := mul_le_mul_of_nonneg_right (pow_le_one₀ (by norm_num) (by norm_num))
        (by norm_num)
    _ = 1 / 2 := one_mul _

private noncomputable def rescaledPt (k : ℕ) (z : N1) : ℝ × ℝ :=
  (fromE1 (angleChart 0 z.proj) / scaleD k, (fibCoord z - centerP k) / scaleD k)

private def inPatch (k : ℕ) (z : N1) : Prop :=
  z.proj ∈ (angleChart 0).source ∧ |fibCoord z - centerP k| < 3 / 2

private lemma inPatch_unique {k₁ k₂ : ℕ} {z : N1}
    (h1 : |fibCoord z - centerP k₁| < 2) (h2 : |fibCoord z - centerP k₂| < 2) : k₁ = k₂ := by
  by_contra hne
  have hdiff : |(centerP k₁) - (centerP k₂)| < 4 := by
    rw [abs_lt] at h1 h2 ⊢; exact ⟨by linarith, by linarith⟩
  unfold centerP at hdiff
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have : (k₁ : ℝ) + 1 ≤ k₂ := by exact_mod_cast hlt
    rw [abs_lt] at hdiff; linarith
  · have : (k₂ : ℝ) + 1 ≤ k₁ := by exact_mod_cast hgt
    rw [abs_lt] at hdiff; linarith

private noncomputable def patchField (hij : ℝ × ℝ → ℝ) (defVal : ℝ) (z : N1) : ℝ :=
  open Classical in
  if h : ∃ k : ℕ, inPatch k z then hij (rescaledPt h.choose z) else defVal

private lemma patchField_on_patch {hij : ℝ × ℝ → ℝ} {defVal : ℝ} (k : ℕ) {z : N1}
    (hz : inPatch k z) : patchField hij defVal z = hij (rescaledPt k z) := by
  have hex : ∃ m : ℕ, inPatch m z := ⟨k, hz⟩
  unfold patchField; rw [dif_pos hex]
  have heq : hex.choose = k :=
    inPatch_unique (lt_trans hex.choose_spec.2 (by norm_num)) (lt_trans hz.2 (by norm_num))
  rw [heq]

private lemma patchField_eq_def {hij : ℝ × ℝ → ℝ} {defVal : ℝ}
    (houter : ∀ y : ℝ × ℝ, 9 / 16 ≤ y.1 ^ 2 + y.2 ^ 2 → hij y = defVal)
    {z : N1}
    (hout : ∀ k : ℕ, inPatch k z → 9 / 16 ≤ (rescaledPt k z).1 ^ 2 + (rescaledPt k z).2 ^ 2) :
    patchField hij defVal z = defVal := by
  unfold patchField
  split_ifs with hex
  · exact houter _ (hout hex.choose hex.choose_spec)
  · rfl

private lemma contMDiff_patchField {hij : ℝ × ℝ → ℝ} {defVal : ℝ}
    (hsmooth : ContDiff ℝ ∞ hij)
    (houter : ∀ y : ℝ × ℝ, 9 / 16 ≤ y.1 ^ 2 + y.2 ^ 2 → hij y = defVal) :
    ContMDiff IN 𝓘(ℝ) ∞ (patchField hij defVal) := by
  refine contMDiff_N1_iff_cov.2 ?_
  rw [contDiff_iff_contDiffAt]
  intro p
  by_cases hk : ∃ k : ℕ, |p.2 - centerP k| ≤ 1
  · obtain ⟨k, hkp⟩ := hk
    set j : ℤ := ⌊(p.1 + 2) / 4⌋
    set r : ℝ := p.1 - (j : ℝ) * 4
    have hr1 : -2 ≤ r := by have := Int.floor_le ((p.1 + 2) / 4); dsimp [r, j] at *; linarith
    have hr2 : r < 2 := by
      have := Int.lt_floor_add_one ((p.1 + 2) / 4); dsimp [r, j] at *; linarith
    by_cases hqr : |r| ≤ 1
    · have hev : (patchField hij defVal ∘ covN) =ᶠ[nhds p] fun x : ℝ × ℝ =>
          hij ((x.1 - (j : ℝ) * 4) / scaleD k, (x.2 - centerP k) / scaleD k) := by
        filter_upwards [Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx
        simp only [Real.dist_eq] at hx
        have hxr : x.1 - (j : ℝ) * 4 ∈ Set.Ioo ((0 : ℝ) - 2) ((0 : ℝ) + 2) := by
          rw [abs_le] at hqr; rw [abs_lt] at hx
          exact ⟨by dsimp [r] at hqr; linarith, by dsimp [r] at hqr; linarith⟩
        have hcoe : (x.1 : M1) = ((x.1 - (j : ℝ) * 4 : ℝ) : M1) :=
          (coe_eq_iff _ _).2 ⟨j, by ring⟩
        have hfib : fibCoord (covN x) = x.2 := fibCoord_covN _
        have hin : inPatch k (covN x) := by
          refine ⟨?_, ?_⟩
          · change (x.1 : M1) ∈ _; rw [hcoe]; exact ⟨_, hxr, rfl⟩
          · rw [hfib]; have hx2 := abs_lt.1 hx.2; rw [abs_le] at hkp; rw [abs_lt]
            exact ⟨by linarith, by linarith⟩
        simp only [Function.comp_apply, patchField_on_patch k hin, rescaledPt, hfib]
        have hfx : fromE1 (angleChart 0 (covN x).proj) = x.1 - (j : ℝ) * 4 := by
          change fromE1 (angleChart 0 (x.1 : M1)) = _
          rw [hcoe, angleChart_apply 0 _ hxr, sub_zero, fromE1_toE1]
        rw [hfx]
      have harg : ContDiff ℝ ∞ (fun x : ℝ × ℝ =>
          ((x.1 - (j : ℝ) * 4) / scaleD k, (x.2 - centerP k) / scaleD k)) :=
        (((contDiff_fst.sub contDiff_const).div_const _).prodMk
          ((contDiff_snd.sub contDiff_const).div_const _))
      exact ((hsmooth.comp harg).contDiffAt).congr_of_eventuallyEq hev
    · push Not at hqr
      have hev : (patchField hij defVal ∘ covN) =ᶠ[nhds p] fun _ => defVal := by
        filter_upwards [Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
        rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx
        simp only [Real.dist_eq] at hx
        refine patchField_eq_def houter (fun m hm => ?_)
        obtain ⟨a, ha, ha_eq⟩ := hm.1
        change (a : M1) = (x.1 : M1) at ha_eq
        have hch : fromE1 (angleChart 0 (covN x).proj) = a := by
          change fromE1 (angleChart 0 (x.1 : M1)) = a
          rw [← ha_eq, angleChart_apply 0 a ha, sub_zero, fromE1_toE1]
        -- Show `3/4 ≤ |a|` since `1 < |r|`, `|x.1 - p.1| < 1/4`, `a ≡ x.1 (mod 4)`, `a ∈ (-2, 2)`
        obtain ⟨l, hl⟩ := (coe_eq_iff a (x.1 - (j : ℝ) * 4)).1
          (ha_eq.trans ((coe_eq_iff x.1 _).2 ⟨j, by ring⟩))
        have hge : (3 / 4 : ℝ) ≤ |a| := by
          by_cases hl0 : l = 0
          · rw [hl0] at hl; simp at hl
            have hdiff : |a - r| < 1 / 4 := by
              rw [show a - r = x.1 - p.1 by dsimp [r]; linarith]; exact hx.1
            rw [abs_lt] at hdiff
            rcases lt_or_ge r 0 with hrn | hrp
            · rw [abs_of_neg hrn] at hqr; rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg hrp] at hqr; rw [abs_of_nonneg (by linarith)]; linarith
          · have h1 : (1 : ℤ) ≤ |l| := Int.one_le_abs hl0
            have h1r : (1 : ℝ) ≤ |(l : ℝ)| := by exact_mod_cast h1
            have hxr1 : -9 / 4 < x.1 - (j : ℝ) * 4 := by
              rw [abs_lt] at hx; dsimp [r] at hr1; linarith
            have hxr2 : x.1 - (j : ℝ) * 4 < 9 / 4 := by
              rw [abs_lt] at hx; dsimp [r] at hr2; linarith
            rcases lt_or_ge l 0 with hln | hlp
            · rw [abs_of_neg (by exact_mod_cast hln)] at h1r
              rw [abs_of_nonpos (by linarith)]; linarith
            · rw [abs_of_nonneg (by exact_mod_cast hlp)] at h1r
              rw [abs_of_nonneg (by linarith)]; linarith
        have hsc : scaleD m ≤ 1 / 2 := scaleD_le_half m
        have hsp : 0 < scaleD m := scaleD_pos m
        have hq1 : (3 / 2 : ℝ) ≤ |a| / scaleD m := by
          rw [le_div_iff₀ hsp]; linarith
        dsimp [rescaledPt]; rw [hch, div_pow, ← sq_abs a, ← div_pow]
        nlinarith [sq_nonneg ((fibCoord (covN x) - centerP m) / scaleD m)]
      exact contDiffAt_const.congr_of_eventuallyEq hev
  · push Not at hk
    have hev : (patchField hij defVal ∘ covN) =ᶠ[nhds p] fun _ => defVal := by
      filter_upwards [Metric.ball_mem_nhds p (by norm_num : (0 : ℝ) < 1 / 4)] with x hx
      rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff] at hx
      simp only [Real.dist_eq] at hx
      refine patchField_eq_def houter (fun m _ => ?_)
      have hfib : fibCoord (covN x) = x.2 := fibCoord_covN _
      have hge : (3 / 4 : ℝ) ≤ |x.2 - centerP m| := by
        have hm := hk m; have hx2 := abs_lt.1 hx.2
        rcases lt_or_ge (p.2 - centerP m) 0 with hn | hp
        · rw [abs_of_neg hn] at hm; rw [abs_of_nonpos (by linarith)]; linarith
        · rw [abs_of_nonneg hp] at hm; rw [abs_of_nonneg (by linarith)]; linarith
      have hq2 : (3 / 2 : ℝ) ≤ |x.2 - centerP m| / scaleD m := by
        rw [le_div_iff₀ (scaleD_pos m)]; linarith [scaleD_le_half m]
      dsimp [rescaledPt]; rw [hfib, div_pow (x.2 - centerP m), ← sq_abs (x.2 - centerP m), ← div_pow]
      nlinarith [sq_nonneg (fromE1 (angleChart 0 (covN x).proj) / scaleD m)]
    exact contDiffAt_const.congr_of_eventuallyEq hev

private noncomputable def aJ : N1 → ℝ := patchField h11 1
private noncomputable def bJ : N1 → ℝ := patchField h12 0
private noncomputable def dJ : N1 → ℝ := patchField h22 1

private lemma aJ_bJ_dJ_is_h (z : N1) : ∃ y : ℝ × ℝ, aJ z = h11 y ∧ bJ z = h12 y ∧ dJ z = h22 y := by
  by_cases h : ∃ k : ℕ, inPatch k z
  · obtain ⟨k, hk⟩ := h
    exact ⟨rescaledPt k z, patchField_on_patch k hk, patchField_on_patch k hk,
      patchField_on_patch k hk⟩
  · refine ⟨(1, 0), ?_⟩
    obtain ⟨ha, hb, hd⟩ := h_outer (y := (1, 0)) (by norm_num)
    unfold aJ bJ dJ patchField
    rw [dif_neg h, dif_neg h, dif_neg h, ha, hb, hd]
    exact ⟨rfl, rfl, rfl⟩

private noncomputable def J0 : TimeDepEndField IN N1 :=
  fun _ z =>
    (((-bJ z) • horCLM + (-dJ z) • verCLM).smulRight ((e1Vec, (0 : D1)) : E1 × D1) +
    ((aJ z) • horCLM + (bJ z) • verCLM).smulRight (((0 : E1), d1Cov) : E1 × D1) :
      E1 × D1 →L[ℝ] E1 × D1)

private lemma fromTanN_J0 (t : ℝ) (z : N1) (w : E1 × D1) :
    fromTanN (J0 t z w) =
      (-bJ z * (fromTanN w).1 - dJ z * (fromTanN w).2,
        aJ z * (fromTanN w).1 + bJ z * (fromTanN w).2) := by
  have he : (J0 t z w : E1 × D1) =
      ((-bJ z * horCLM w + -dJ z * verCLM w) • e1Vec,
       (aJ z * horCLM w + bJ z * verCLM w) • d1Cov) := by
    change ((-bJ z) * horCLM w + (-dJ z) * verCLM w) • ((e1Vec, (0 : D1)) : E1 × D1) +
      (aJ z * horCLM w + bJ z * verCLM w) • (((0 : E1), d1Cov) : E1 × D1) = _
    apply Prod.ext <;> simp
  rw [he]; apply Prod.ext
  · simp [fromTanN, horCLM, verCLM, d1Cov_e1Vec]; ring
  · simp [fromTanN, horCLM, verCLM, d1Cov_e1Vec]

private lemma J0_mem_space (Mh : ℝ)
    (hMh_ge : 2 ≤ Mh)
    (hMh : ∀ y u : ℝ × ℝ,
      Mh⁻¹ * (u.1 ^ 2 + u.2 ^ 2) ≤ hQuad y u ∧ hQuad y u ≤ Mh * (u.1 ^ 2 + u.2 ^ 2)) :
    J0 ∈ compatibleACSSpace 1 M1 circleSasaki := by
  have ha_s : ContMDiff IN 𝓘(ℝ) ∞ aJ :=
    contMDiff_patchField contDiff_h11 (fun y hy => (h_outer hy).1)
  have hb_s : ContMDiff IN 𝓘(ℝ) ∞ bJ :=
    contMDiff_patchField contDiff_h12 (fun y hy => (h_outer hy).2.1)
  have hd_s : ContMDiff IN 𝓘(ℝ) ∞ dJ :=
    contMDiff_patchField contDiff_h22 (fun y hy => (h_outer hy).2.2)
  refine ⟨?_, fun _ _ => rfl, fun t => ⟨?_, ?_, ?_⟩, ⟨2 * Mh, by linarith, fun t z w => ?_⟩⟩
  · intro U hU
    have hu := (isSmoothVF_N1_iff U).1 hU
    have hcomp : IsSmoothVectorField IN (fun z => J0 0 z (U z)) := by
      rw [isSmoothVF_N1_iff]
      have heq : (fun z => fromTanN (J0 0 z (U z))) = fun z =>
          (-bJ z * (fromTanN (U z)).1 - dJ z * (fromTanN (U z)).2,
            aJ z * (fromTanN (U z)).1 + bJ z * (fromTanN (U z)).2) :=
        funext fun z => fromTanN_J0 0 z (U z)
      rw [heq]
      exact ((((contDiff_neg.contMDiff.comp hb_s).mul (cm_fst hu)).sub
        (hd_s.mul (cm_snd hu))).prodMk_space
        ((ha_s.mul (cm_fst hu)).add (hb_s.mul (cm_snd hu))))
    exact hcomp.comp contMDiff_snd
  · intro z w
    obtain ⟨y, ha, hb, hd⟩ := aJ_bJ_dJ_is_h z
    have hdet := h_det_eq_one y
    apply fromTanN_inj
    have hn : fromTanN (-(w : E1 × D1)) = -fromTanN w := fromTanN.map_neg w
    rw [fromTanN_J0 t z (J0 t z w), fromTanN_J0 t z w, ha, hb, hd]
    refine (Prod.ext ?_ ?_).trans hn.symm
    · dsimp
      calc -h12 y * (-h12 y * (fromTanN w).1 - h22 y * (fromTanN w).2) -
            h22 y * (h11 y * (fromTanN w).1 + h12 y * (fromTanN w).2)
          = -(h11 y * h22 y - h12 y ^ 2) * (fromTanN w).1 := by ring
        _ = -(fromTanN w).1 := by rw [hdet]; ring
    · dsimp
      calc h11 y * (-h12 y * (fromTanN w).1 - h22 y * (fromTanN w).2) +
            h12 y * (h11 y * (fromTanN w).1 + h12 y * (fromTanN w).2)
          = -(h11 y * h22 y - h12 y ^ 2) * (fromTanN w).2 := by ring
        _ = -(fromTanN w).2 := by rw [hdet]; ring
  · intro z w₁ w₂
    change canOmega z w₁ (J0 t z w₂) = canOmega z w₂ (J0 t z w₁)
    rw [canOmega_apply z w₁ (J0 t z w₂), canOmega_apply z w₂ (J0 t z w₁),
      fromTanN_J0 t z w₂, fromTanN_J0 t z w₁]; ring
  · intro z w hw
    obtain ⟨y, ha, hb, hd⟩ := aJ_bJ_dJ_is_h z
    change 0 < canOmega z w (J0 t z w)
    rw [canOmega_apply z w (J0 t z w), fromTanN_J0 t z w, ha, hb, hd]
    have hq : (fromTanN w).1 * (h11 y * (fromTanN w).1 + h12 y * (fromTanN w).2) -
        (fromTanN w).2 * (-h12 y * (fromTanN w).1 - h22 y * (fromTanN w).2) =
        hQuad y (fromTanN w) := by unfold hQuad; ring
    rw [hq]
    have hne : (fromTanN w).1 ^ 2 + (fromTanN w).2 ^ 2 > 0 := by
      by_contra hle
      have h1 : (fromTanN w).1 = 0 := by nlinarith [sq_nonneg (fromTanN w).1, sq_nonneg (fromTanN w).2]
      have h2 : (fromTanN w).2 = 0 := by nlinarith [sq_nonneg (fromTanN w).1, sq_nonneg (fromTanN w).2]
      exact hw (fromTanN_inj (a := w) (b := (0 : E1 × D1)) (Prod.ext h1 h2))
    exact lt_of_lt_of_le (mul_pos (inv_pos.2 (by linarith)) hne) (hMh y (fromTanN w)).1
  · obtain ⟨y, ha, hb, hd⟩ := aJ_bJ_dJ_is_h z
    have h11_le : h11 y ≤ Mh := by simpa [hQuad] using (hMh y (1, 0)).2
    have h22_le : h22 y ≤ Mh := by simpa [hQuad] using (hMh y (0, 1)).2
    have hdet := h_det_eq_one y
    have h11_nn : 0 ≤ h11 y := by simpa [hQuad] using le_trans (by positivity) (hMh y (1, 0)).1
    have h22_nn : 0 ≤ h22 y := by simpa [hQuad] using le_trans (by positivity) (hMh y (0, 1)).1
    set d : E1 × D1 := (J0 t z w : E1 × D1) - (canJHat z w : E1 × D1)
    change canGHat z d d ≤ (2 * Mh) ^ 2 * canGHat z w w
    have hfd : fromTanN d = fromTanN (J0 t z w) - fromTanN (canJHat z w) :=
      fromTanN.map_sub (J0 t z w) (canJHat z w)
    rw [canGHat_apply z d d, canGHat_apply z w w, hfd,
      fromTanN_J0 t z w, fromTanN_canJHat z w, ha, hb, hd]
    set u1 := (fromTanN w).1
    set u2 := (fromTanN w).2
    have htr : h11 y + h22 y ≤ 2 * Mh := by linarith
    have htr_nn : 0 ≤ h11 y + h22 y := by linarith
    have hid : 2 * h12 y ^ 2 + (1 - h22 y) ^ 2 + (h11 y - 1) ^ 2 =
        (h11 y + h22 y) ^ 2 - 2 * (h11 y + h22 y) := by
      have : h12 y ^ 2 = h11 y * h22 y - 1 := by linarith [hdet]
      rw [this]; ring
    have hfrob : 2 * h12 y ^ 2 + (1 - h22 y) ^ 2 + (h11 y - 1) ^ 2 ≤ (2 * Mh) ^ 2 := by
      calc 2 * h12 y ^ 2 + (1 - h22 y) ^ 2 + (h11 y - 1) ^ 2
          ≤ (h11 y + h22 y) ^ 2 := by linarith [hid, htr_nn]
        _ ≤ (2 * Mh) ^ 2 := pow_le_pow_left₀ htr_nn htr 2
    have hcs1 : (-h12 y * u1 - h22 y * u2 - -u2) ^ 2 ≤
        (h12 y ^ 2 + (1 - h22 y) ^ 2) * (u1 ^ 2 + u2 ^ 2) := by
      have : (h12 y ^ 2 + (1 - h22 y) ^ 2) * (u1 ^ 2 + u2 ^ 2) -
          (-h12 y * u1 - h22 y * u2 - -u2) ^ 2 =
          (-h12 y * u2 - (1 - h22 y) * u1) ^ 2 := by ring
      linarith [sq_nonneg (-h12 y * u2 - (1 - h22 y) * u1)]
    have hcs2 : (h11 y * u1 + h12 y * u2 - u1) ^ 2 ≤
        ((h11 y - 1) ^ 2 + h12 y ^ 2) * (u1 ^ 2 + u2 ^ 2) := by
      have : ((h11 y - 1) ^ 2 + h12 y ^ 2) * (u1 ^ 2 + u2 ^ 2) -
          (h11 y * u1 + h12 y * u2 - u1) ^ 2 =
          ((h11 y - 1) * u2 - h12 y * u1) ^ 2 := by ring
      linarith [sq_nonneg ((h11 y - 1) * u2 - h12 y * u1)]
    simp only [Prod.fst_sub, Prod.snd_sub]
    calc (-h12 y * u1 - h22 y * u2 - -u2) * (-h12 y * u1 - h22 y * u2 - -u2) +
          (h11 y * u1 + h12 y * u2 - u1) * (h11 y * u1 + h12 y * u2 - u1)
        ≤ (2 * h12 y ^ 2 + (1 - h22 y) ^ 2 + (h11 y - 1) ^ 2) * (u1 ^ 2 + u2 ^ 2) := by
          linarith [hcs1, hcs2]
      _ ≤ (2 * Mh) ^ 2 * (u1 ^ 2 + u2 ^ 2) :=
          mul_le_mul_of_nonneg_right hfrob (add_nonneg (sq_nonneg u1) (sq_nonneg u2))
      _ = (2 * Mh) ^ 2 * (u1 * u1 + u2 * u2) := by ring

/-! ### Covering path lifting for `M1 = ℝ / 4ℤ` and `N1 = T*M1` -/

private lemma lift_curve_M1 {γ : ℝ → M1} (hγ : ContMDiff 𝓘(ℝ) (𝓡 1) ∞ γ)
    (q₀ : ℝ) (hq₀ : (q₀ : M1) = γ 0) :
    ∃ q : ℝ → ℝ, ContDiff ℝ ∞ q ∧ q 0 = q₀ ∧ ∀ t : ℝ, (q t : M1) = γ t := by
  -- Lift on `ℝ` directly by integrating the smooth velocity `v(t) = fromE1 (curveVelocity (𝓡 1) γ t)`!
  set v : ℝ → ℝ := fun t => fromE1 (curveVelocity (𝓡 1) γ t)
  have hv_cont : Continuous v := by
    rw [continuous_iff_continuousAt]; intro t₀
    obtain ⟨c, _, hc⟩ := chartAt_M1_eq (γ t₀)
    have hmem : ∀ᶠ t in nhds t₀, γ t ∈ (angleChart c).source :=
      hγ.continuous.continuousAt.preimage_mem_nhds
        ((angleChart c).open_source.mem_nhds (by rw [← hc]; exact mem_chart_source E1 _))
    set loc : ℝ → ℝ := fun t => c + fromE1 (angleChart c (γ t))
    have hloc_cd : ContDiffAt ℝ ∞ loc t₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E1) ∞ (chartAt E1 (γ t₀) ∘ γ) t₀ :=
        (contMDiffAt_extChartAt (I := 𝓡 1) (x := γ t₀)).comp t₀ (hγ t₀)
      rw [hc] at h1
      exact contDiffAt_const.add
        ((contDiff_fromE1.contDiffAt).comp t₀ (contMDiffAt_iff_contDiffAt.1 h1))
    have hev_γ : γ =ᶠ[nhds t₀] fun t => (loc t : M1) := by
      filter_upwards [hmem] with t ht
      exact ((angleChart c).left_inv ht).symm
    have hev_v : v =ᶠ[nhds t₀] deriv loc := by
      have hloc_ev : ∀ᶠ t in nhds t₀, ContDiffAt ℝ (2 : WithTop ℕ∞) loc t :=
        (hloc_cd.of_le two_le_smooth).eventually (by norm_num)
      obtain ⟨U, hU_sub, hU_open, ht₀U⟩ := mem_nhds_iff.1 (Filter.inter_mem hmem hloc_ev)
      filter_upwards [hU_open.mem_nhds ht₀U] with t htU
      have ht := hU_sub htU
      have heq_nhds : γ =ᶠ[nhds t] ((fun r : ℝ => (r : M1)) ∘ loc) := by
        filter_upwards [hU_open.mem_nhds htU] with s hs
        exact ((angleChart c).left_inv (hU_sub hs).1).symm
      have hcd_t : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) (2 : WithTop ℕ∞) loc t :=
        contMDiffAt_iff_contDiffAt.2 ht.2
      have h1 : fromE1 (mfderiv 𝓘(ℝ) (𝓡 1) γ t (1 : ℝ)) =
          fromE1 (mfderiv 𝓘(ℝ) (𝓡 1) ((fun r : ℝ => (r : M1)) ∘ loc) t (1 : ℝ)) :=
        congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] E1 => fromE1 (L (1 : ℝ))) heq_nhds.mfderiv_eq
      have h2 : mfderiv 𝓘(ℝ) (𝓡 1) ((fun r : ℝ => (r : M1)) ∘ loc) t (1 : ℝ) =
          mfderiv 𝓘(ℝ) (𝓡 1) ((↑) : ℝ → M1) (loc t) (mfderiv 𝓘(ℝ) 𝓘(ℝ) loc t (1 : ℝ)) :=
        congrArg (fun L => L (1 : ℝ))
          (mfderiv_comp t (contMDiff_coe_M1.mdifferentiable smooth_ne_zero _)
            (hcd_t.mdifferentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)))
      have ht2 : ContDiffAt ℝ (2 : WithTop ℕ∞) loc t := ht.2
      have hdt : DifferentiableAt ℝ loc t :=
        ht2.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
      have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ) loc t (1 : ℝ) = deriv loc t :=
        (congrArg (fun L : ℝ →L[ℝ] ℝ => L (1 : ℝ)) (mfderiv_eq_fderiv (f := loc) (x := t))).trans
          (by rw [hdt.hasDerivAt.hasFDerivAt.fderiv]; simp)
      dsimp [v, curveVelocity]
      rw [h1, h2, hd, mfderiv_coe_M1]
      change fromE1 (deriv loc t • e1Vec) = deriv loc t
      simp [e1Vec, fromE1, toE1]
    have hloc1 : ContDiffAt ℝ ((0 : ℕ) + 1) loc t₀ := hloc_cd.of_le one_le_smooth
    obtain ⟨f', ⟨u_nh, hu_nh, hf'_u⟩, hf'_cd⟩ := contDiffAt_succ_iff_hasFDerivAt.1 hloc1
    have hev_d : deriv loc =ᶠ[nhds t₀] fun t => f' t 1 := by
      filter_upwards [hu_nh] with t ht
      exact (hf'_u t ht).hasDerivAt.deriv
    have hf'_ca : ContinuousAt (fun t => f' t 1) t₀ :=
      ((ContinuousLinearMap.apply ℝ ℝ (1 : ℝ)).continuous.continuousAt).comp hf'_cd.continuousAt
    exact hf'_ca.congr_of_eventuallyEq (hev_v.trans hev_d)
  set q : ℝ → ℝ := fun t => q₀ + ∫ s in (0 : ℝ)..t, v s
  have hq_deriv : ∀ t : ℝ, HasDerivAt q (v t) t := fun t =>
    ((intervalIntegral.integral_hasDerivAt_right (hv_cont.intervalIntegrable 0 t)
      (hv_cont.stronglyMeasurableAtFilter _ _) hv_cont.continuousAt).const_add q₀).congr_deriv
      (by ring)
  -- Local agreement `(q t : M1) = γ t` is clopen on connected `ℝ`!
  have hmatch : ∀ t : ℝ, (q t : M1) = γ t := by
    set S : Set ℝ := {t : ℝ | (q t : M1) = γ t}
    have hS_closed : IsClosed S := isClosed_eq
      (continuous_coe_M1.comp (continuous_iff_continuousAt.2 fun t => (hq_deriv t).continuousAt))
      hγ.continuous
    have hS_open : IsOpen S := by
      rw [isOpen_iff_mem_nhds]; intro t₀ ht₀
      obtain ⟨c, _, hc⟩ := chartAt_M1_eq (γ t₀)
      set loc : ℝ → ℝ := fun t => c + fromE1 (angleChart c (γ t))
      have hloc_cd : ContDiffAt ℝ ∞ loc t₀ := by
        have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E1) ∞ (chartAt E1 (γ t₀) ∘ γ) t₀ :=
          (contMDiffAt_extChartAt (I := 𝓡 1) (x := γ t₀)).comp t₀ (hγ t₀)
        rw [hc] at h1
        exact contDiffAt_const.add
          ((contDiff_fromE1.contDiffAt).comp t₀ (contMDiffAt_iff_contDiffAt.1 h1))
      have hloc_ev : ∀ᶠ t in nhds t₀, ContDiffAt ℝ (2 : WithTop ℕ∞) loc t :=
        (hloc_cd.of_le two_le_smooth).eventually (by norm_num)
      have hmem : ∀ᶠ t in nhds t₀,
          γ t ∈ (angleChart c).source ∧ ContDiffAt ℝ (2 : WithTop ℕ∞) loc t :=
        Filter.inter_mem (hγ.continuous.continuousAt.preimage_mem_nhds
          ((angleChart c).open_source.mem_nhds (by rw [← hc]; exact mem_chart_source E1 _)))
          hloc_ev
      obtain ⟨δ, hδ, hball⟩ := Metric.mem_nhds_iff.1 hmem
      have hsame_deriv : ∀ t ∈ Metric.ball t₀ δ, HasDerivAt (fun s => q s - loc s) 0 t := by
        intro t ht
        have heq_nhds : γ =ᶠ[nhds t] ((fun r : ℝ => (r : M1)) ∘ loc) := by
          filter_upwards [Metric.isOpen_ball.mem_nhds ht] with s hs
          exact ((angleChart c).left_inv (hball hs).1).symm
        have hcd_t : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ) (2 : WithTop ℕ∞) loc t :=
          contMDiffAt_iff_contDiffAt.2 (hball ht).2
        have h1 : fromE1 (mfderiv 𝓘(ℝ) (𝓡 1) γ t (1 : ℝ)) =
            fromE1 (mfderiv 𝓘(ℝ) (𝓡 1) ((fun r : ℝ => (r : M1)) ∘ loc) t (1 : ℝ)) :=
          congrArg (fun L : TangentSpace 𝓘(ℝ) t →L[ℝ] E1 => fromE1 (L (1 : ℝ)))
            heq_nhds.mfderiv_eq
        have h2 : mfderiv 𝓘(ℝ) (𝓡 1) ((fun r : ℝ => (r : M1)) ∘ loc) t (1 : ℝ) =
            mfderiv 𝓘(ℝ) (𝓡 1) ((↑) : ℝ → M1) (loc t) (mfderiv 𝓘(ℝ) 𝓘(ℝ) loc t (1 : ℝ)) :=
          congrArg (fun L => L (1 : ℝ))
            (mfderiv_comp t (contMDiff_coe_M1.mdifferentiable smooth_ne_zero _)
              (hcd_t.mdifferentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)))
        have ht2 : ContDiffAt ℝ (2 : WithTop ℕ∞) loc t := (hball ht).2
        have hdt : DifferentiableAt ℝ loc t :=
        ht2.differentiableAt (by norm_num : (2 : WithTop ℕ∞) ≠ 0)
        have hd : mfderiv 𝓘(ℝ) 𝓘(ℝ) loc t (1 : ℝ) = deriv loc t :=
          (congrArg (fun L : ℝ →L[ℝ] ℝ => L (1 : ℝ)) (mfderiv_eq_fderiv (f := loc) (x := t))).trans
            (by rw [hdt.hasDerivAt.hasFDerivAt.fderiv]; simp)
        have hvt : v t = deriv loc t := by
          dsimp [v, curveVelocity]; rw [h1, h2, hd, mfderiv_coe_M1]
          change fromE1 (deriv loc t • e1Vec) = deriv loc t
          simp [e1Vec, fromE1, toE1]
        exact ((hq_deriv t).sub hdt.hasDerivAt).congr_deriv (by rw [hvt, sub_self])
      filter_upwards [Metric.ball_mem_nhds t₀ hδ] with t ht
      have hconst : q t - loc t = q t₀ - loc t₀ :=
        (convex_ball t₀ δ).is_const_of_fderivWithin_eq_zero
          (fun s hs => ((hsame_deriv s hs).differentiableAt).differentiableWithinAt)
          (fun s hs => by
            rw [((hsame_deriv s hs).hasFDerivAt.hasFDerivWithinAt).fderivWithin
              (Metric.isOpen_ball.uniqueDiffWithinAt hs)]
            ext; simp) ht (Metric.mem_ball_self hδ)
      have h0eq : (q t₀ : M1) = (loc t₀ : M1) :=
        ht₀.trans ((angleChart c).left_inv (hball (Metric.mem_ball_self hδ)).1).symm
      obtain ⟨k, hk⟩ := (coe_eq_iff (q t₀) (loc t₀)).1 h0eq
      have hteq : (q t : M1) = (loc t : M1) := (coe_eq_iff (q t) (loc t)).2 ⟨k, by linarith⟩
      exact hteq.trans ((angleChart c).left_inv (hball ht).1)
    have h0S : (0 : ℝ) ∈ S := by show (q 0 : M1) = γ 0; simp [q, hq₀]
    have huniv : S = Set.univ := IsClopen.eq_univ ⟨hS_closed, hS_open⟩ ⟨0, h0S⟩
    exact fun t => Set.eq_univ_iff_forall.1 huniv t
  -- Smoothness of `q`: locally `q t = loc t + const`!
  have hq_smooth : ContDiff ℝ ∞ q := by
    rw [contDiff_iff_contDiffAt]; intro t₀
    obtain ⟨c, _, hc⟩ := chartAt_M1_eq (γ t₀)
    set loc : ℝ → ℝ := fun t => c + fromE1 (angleChart c (γ t))
    have hloc_cd : ContDiffAt ℝ ∞ loc t₀ := by
      have h1 : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, E1) ∞ (chartAt E1 (γ t₀) ∘ γ) t₀ :=
        (contMDiffAt_extChartAt (I := 𝓡 1) (x := γ t₀)).comp t₀ (hγ t₀)
      rw [hc] at h1
      exact contDiffAt_const.add
        ((contDiff_fromE1.contDiffAt).comp t₀ (contMDiffAt_iff_contDiffAt.1 h1))
    obtain ⟨k, hk⟩ := (coe_eq_iff (q t₀) (loc t₀)).1
      ((hmatch t₀).trans ((angleChart c).left_inv (by rw [← hc]; exact mem_chart_source E1 _)).symm)
    have hq_cont : ContinuousAt q t₀ := (hq_deriv t₀).continuousAt
    have hloc_cont : ContinuousAt loc t₀ := hloc_cd.continuousAt
    have hsrc : ∀ᶠ t in nhds t₀, γ t ∈ (angleChart c).source :=
      hγ.continuous.continuousAt.preimage_mem_nhds
        ((angleChart c).open_source.mem_nhds (by rw [← hc]; exact mem_chart_source E1 _))
    have hev : q =ᶠ[nhds t₀] fun t => loc t + (k : ℝ) * 4 := by
      filter_upwards [hsrc, (hq_cont.sub hloc_cont).preimage_mem_nhds
        (Metric.ball_mem_nhds (q t₀ - loc t₀) zero_lt_one)] with t ht hnear
      obtain ⟨l, hl⟩ := (coe_eq_iff (q t) (loc t)).1
        ((hmatch t).trans ((angleChart c).left_inv ht).symm)
      simp only [Set.mem_preimage, Pi.sub_apply, Metric.mem_ball, Real.dist_eq, abs_lt] at hnear
      have hlk1 : (-1 : ℝ) < (l - k : ℤ) := by push_cast; linarith
      have hlk2 : ((l - k : ℤ) : ℝ) < 1 := by push_cast; linarith
      have hlk : l = k := by
        have a : (-1 : ℤ) < l - k := by exact_mod_cast hlk1
        have b : l - k < 1 := by exact_mod_cast hlk2
        omega
      rw [hlk] at hl; linarith
    exact (hloc_cd.add contDiffAt_const).congr_of_eventuallyEq hev
  exact ⟨q, hq_smooth, by simp [q], hmatch⟩

private lemma lift_curve_N1 {γ : ℝ → N1} (hγ : ContMDiff 𝓘(ℝ) IN ∞ γ)
    (p₀ : ℝ × ℝ) (hp₀ : covN p₀ = γ 0) :
    ∃ c : ℝ → ℝ × ℝ, ContDiff ℝ ∞ c ∧ c 0 = p₀ ∧ (∀ t : ℝ, covN (c t) = γ t) ∧
      (∀ t : ℝ, curveVelocity IN γ t = toTanN (cvel c t)) := by
  have hp01 : (p₀.1 : M1) = (γ 0).proj := congrArg TotalSpace.proj hp₀
  obtain ⟨q, hq_s, hq0, hqm⟩ := lift_curve_M1 (contMDiff_proj_N1.comp hγ) p₀.1 hp01
  set p : ℝ → ℝ := fun t => fibCoord (γ t)
  have hp_s : ContDiff ℝ ∞ p := contMDiff_iff_contDiff.1 (contMDiff_fibCoord.comp hγ)
  have hp02 : p 0 = p₀.2 := by
    dsimp [p]; rw [← hp₀, fibCoord_covN]
  have hcov : ∀ t : ℝ, covN (q t, p t) = γ t := by
    intro t
    have h1 : (q t : M1) = (γ t).proj := hqm t
    cases hγt : γ t with | mk x α =>
      rw [hγt] at h1; dsimp at h1; subst h1
      dsimp [covN, p, fibCoord]; rw [hγt]; congr 1; exact (d1_decomp α).symm
  refine ⟨fun t => (q t, p t), hq_s.prodMk hp_s, Prod.ext hq0 hp02, hcov, fun t => ?_⟩
  have hfun : γ = covN ∘ fun s => (q s, p s) := funext fun s => (hcov s).symm
  rw [hfun]; exact curveVelocity_covN (hq_s.prodMk hp_s) t

private lemma covN_inj_local {x y : ℝ × ℝ} (hcov : covN x = covN y)
    (hx : |x.1| < 2) (hy : |y.1| < 2) : x = y := by
  have h1 : x.1 = y.1 := coe_injOn_Ioo 0
    (by rw [abs_lt] at hx; exact ⟨by linarith, by linarith⟩)
    (by rw [abs_lt] at hy; exact ⟨by linarith, by linarith⟩)
    (congrArg TotalSpace.proj hcov)
  have h2 : x.2 = y.2 := by
    have := congrArg fibCoord hcov
    rwa [fibCoord_covN, fibCoord_covN] at this
  exact Prod.ext h1 h2

/-- Helper: any geodesic `γ` on `N1` lifts to an Euler-Lagrange curve `c` on `ℝ × ℝ`. -/
private lemma lift_geodesic_N1 (G : FlatMetric) {g : TensorField2 IN N1}
    (hg_cov : ∀ x u v : ℝ × ℝ, g (covN x) (toTanN u) (toTanN v) = fBilin G x u v)
    {γ : ℝ → N1} (hgeo : IsGeodesic IN g γ) (x₀ : ℝ × ℝ) (hγ0 : γ 0 = covN x₀) :
    ∃ c : ℝ → ℝ × ℝ, SatisfiesEL G c ∧ c 0 = x₀ ∧
      toTanN (cvel c 0) = curveVelocity IN γ 0 ∧ ∀ t : ℝ, covN (c t) = γ t := by
  obtain ⟨c, hc_s, hc0, hccov, hcvel⟩ := lift_curve_N1 hgeo.1 x₀ hγ0.symm
  refine ⟨c, ?_, hc0, (hcvel 0).symm, hccov⟩
  refine satisfiesEL_of_stationary G hc_s (fun η hη hη0 hη1 => ?_)
  set Γ₀ : ℝ × ℝ → ℝ × ℝ := fun p => c p.2 + p.1 • η p.2
  have hΓ₀_cd : ContDiff ℝ ∞ Γ₀ :=
    (hc_s.comp contDiff_snd).add (contDiff_fst.smul (hη.comp contDiff_snd))
  have hΓ_s : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) IN ∞ (covN ∘ Γ₀) := by
    have hid : ContMDiff (𝓘(ℝ).prod 𝓘(ℝ)) 𝓘(ℝ, ℝ × ℝ) ∞ (fun p : ℝ × ℝ => p) :=
      contMDiff_fst.prodMk_space contMDiff_snd
    exact contMDiff_covN.comp ((contMDiff_iff_contDiff.2 hΓ₀_cd).comp hid)
  set Γ : ℝ × ℝ → N1 := covN ∘ Γ₀
  have h0 := hgeo.2 Γ hΓ_s
    (fun t => by change covN (c t + (0 : ℝ) • η t) = γ t; rw [zero_smul, add_zero]; exact hccov t)
    (fun s =>
      ⟨by
        change covN (c 0 + s • η 0) = γ 0
        have hz : s • η 0 = 0 := by rw [hη0]; exact smul_zero s
        rw [hz, add_zero]; exact hccov 0,
       by
        change covN (c 1 + s • η 1) = γ 1
        have hz : s • η 1 = 0 := by rw [hη1]; exact smul_zero s
        rw [hz, add_zero]; exact hccov 1⟩)
  have hfun : (fun s : ℝ => ∫ t in (0 : ℝ)..1,
      g (Γ (s, t)) (curveVelocity IN (fun τ => Γ (s, τ)) t)
        (curveVelocity IN (fun τ => Γ (s, τ)) t)) =
      fun s : ℝ => ∫ t in (0 : ℝ)..1,
        fQuad G (c t + s • η t) (cvel (fun τ => c τ + s • η τ) t) := by
    ext s; refine intervalIntegral.integral_congr (fun t _ => ?_)
    set cs : ℝ → ℝ × ℝ := fun τ => c τ + s • η τ
    have hcs : ContDiff ℝ ∞ cs := hc_s.add (hη.const_smul s)
    change g (covN (cs t)) (curveVelocity IN (covN ∘ cs) t) (curveVelocity IN (covN ∘ cs) t) =
      fQuad G (cs t) (cvel cs t)
    rw [curveVelocity_covN hcs t]; exact hg_cov (cs t) (cvel cs t) (cvel cs t)
  rwa [hfun] at h0

/-- Gronwall continuity of the endpoint `v ↦ c_v(1)` for Euler-Lagrange curves with `c_v(0) = x₀`,
`cvel c_v 0 = v` on an open set `U`. -/
private lemma el_endpoint_continuousOn (G : FlatMetric) (x₀ : ℝ × ℝ) {U : Set (ℝ × ℝ)}
    (hUopen : IsOpen U) {E : ℝ × ℝ → ℝ × ℝ}
    (hE_geo : ∀ v ∈ U, ∃ c : ℝ → ℝ × ℝ,
      SatisfiesEL G c ∧ c 0 = x₀ ∧ cvel c 0 = v ∧ c 1 = E v) :
    ContinuousOn E U := by
  intro v₀ hv₀
  obtain ⟨c₀, hc₀, hc₀0, hc₀v, hc₀1⟩ := hE_geo v₀ hv₀
  have hc₀_cont : ContinuousOn (fun t => ‖(c₀ t, cvel c₀ t)‖) (Set.Icc 0 1) :=
    continuous_norm.comp_continuousOn
      (fun t ht => (satisfiesEL_ode G hc₀ ht).continuousAt.continuousWithinAt)
  obtain ⟨tm, _, htm⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩ hc₀_cont
  set R : ℝ := ‖(c₀ tm, cvel c₀ tm)‖ + 2
  obtain ⟨K, hK, hgr⟩ := satisfiesEL_gronwall_upto G R (by dsimp [R]; positivity)
  rw [Metric.continuousWithinAt_iff]
  intro ε hε
  have hη_pos : 0 < min 1 (ε / 2) / (Real.exp K + 1) :=
    div_pos (lt_min zero_lt_one (half_pos hε)) (by positivity)
  obtain ⟨δ₁, hδ₁, _⟩ := Metric.isOpen_iff.1 hUopen v₀ hv₀
  refine ⟨min δ₁ (min 1 (ε / 2) / (Real.exp K + 1)), lt_min hδ₁ hη_pos, fun v hvU hdv => ?_⟩
  obtain ⟨cv, hcv, hcv0, hcvv, hcv1⟩ := hE_geo v hvU
  have hlt_dv : dist v v₀ < min 1 (ε / 2) / (Real.exp K + 1) :=
    lt_of_lt_of_le hdv (min_le_right _ _)
  have hinit_eq : ‖(cv 0, cvel cv 0) - (c₀ 0, cvel c₀ 0)‖ = dist v v₀ := by
    rw [hcv0, hc₀0, hcvv, hc₀v, Prod.norm_def]; simp [dist_eq_norm]
  have hstay : ∀ t ∈ Set.Icc (0 : ℝ) 1, ‖(cv t, cvel cv t)‖ ≤ R := by
    by_contra hnot; push Not at hnot
    obtain ⟨tb, htb, hgt⟩ := hnot
    set bad : Set ℝ := {t ∈ Set.Icc (0 : ℝ) 1 | R ≤ ‖(cv t, cvel cv t)‖}
    have hbad_closed : IsClosed bad := by
      have hcont : ContinuousOn (fun t => ‖(cv t, cvel cv t)‖) (Set.Icc 0 1) :=
        continuous_norm.comp_continuousOn
          (fun t ht => (satisfiesEL_ode G hcv ht).continuousAt.continuousWithinAt)
      rw [isClosed_iff_clusterPt]; intro t hcl
      have htI : t ∈ Set.Icc (0 : ℝ) 1 :=
        isClosed_Icc.closure_subset
          (closure_mono (fun s hs => hs.1) (mem_closure_iff_clusterPt.2 hcl))
      refine ⟨htI, ?_⟩
      by_contra hltR; push Not at hltR
      have hev := (hcont t htI).eventually (isOpen_Iio.mem_nhds hltR)
      rw [eventually_nhdsWithin_iff] at hev
      obtain ⟨s, hs1, hs2⟩ := hcl.neBot.nonempty_of_mem
        (Filter.inter_mem_inf hev (Filter.mem_principal_self bad))
      exact not_lt.2 hs2.2 (hs1 hs2.1)
    set u := sInf bad
    have hbad_bdd : BddBelow bad := ⟨0, fun t ht => ht.1.1⟩
    have hu_mem : u ∈ bad := hbad_closed.csInf_mem ⟨tb, htb, le_of_lt hgt⟩ hbad_bdd
    have hmem_u : ∀ s ∈ Set.Icc (0 : ℝ) u,
        (cv s, cvel cv s) ∈ Metric.closedBall 0 R ∧
        (c₀ s, cvel c₀ s) ∈ Metric.closedBall 0 R := by
      intro s hs
      have hsI : s ∈ Set.Icc (0 : ℝ) 1 := ⟨hs.1, le_trans hs.2 hu_mem.1.2⟩
      refine ⟨?_, ?_⟩
      · rw [Metric.mem_closedBall, dist_zero_right]
        rcases lt_or_eq_of_le hs.2 with hlt | rfl
        · by_contra hge; push Not at hge
          exact not_lt.2 (csInf_le hbad_bdd ⟨hsI, le_of_lt hge⟩) hlt
        · have hu2 := hu_mem.2
          have hpos : 0 < u := by
            rcases eq_or_lt_of_le hu_mem.1.1 with h0 | hp
            · exfalso
              have h0le := htm (show (0 : ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl, zero_le_one⟩)
              have htri : ‖(cv 0, cvel cv 0)‖ ≤
                  ‖(c₀ 0, cvel c₀ 0)‖ + ‖(cv 0, cvel cv 0) - (c₀ 0, cvel c₀ 0)‖ := by
                simpa using norm_add_le (c₀ 0, cvel c₀ 0) ((cv 0, cvel cv 0) - (c₀ 0, cvel c₀ 0))
              have hd1 : dist v v₀ < 1 := lt_of_lt_of_le hlt_dv
                (le_trans (div_le_self (by positivity) (by linarith [Real.exp_pos K]))
                  (min_le_left _ _))
              rw [hinit_eq] at htri
              have h0le' : ‖(c₀ 0, cvel c₀ 0)‖ ≤ ‖(c₀ tm, cvel c₀ tm)‖ := h0le
              have hu2' : ‖(c₀ tm, cvel c₀ tm)‖ + 2 ≤ ‖(cv 0, cvel cv 0)‖ := by
                have h := hu2; rw [← h0] at h; exact h
              linarith
            · exact hp
          have hseq : Filter.Tendsto (fun m : ℕ => u * (1 - 1 / ((m : ℝ) + 2)))
              Filter.atTop (nhds u) := by
            have h0 : Filter.Tendsto (fun m : ℕ => (1 : ℝ) / ((m : ℝ) + 2))
                Filter.atTop (nhds 0) :=
              (tendsto_one_div_add_atTop_nhds_zero_nat.comp
                (Filter.tendsto_add_atTop_nat 1)).congr
                (fun m => by dsimp; rw [Nat.cast_add, Nat.cast_one]; ring)
            simpa using ((tendsto_const_nhds (x := (1 : ℝ))).sub h0).const_mul u
          have hca : ContinuousAt (fun r => ‖(cv r, cvel cv r)‖) u :=
            continuous_norm.continuousAt.comp (satisfiesEL_ode G hcv hu_mem.1).continuousAt
          refine le_of_tendsto (hca.tendsto.comp hseq) (Filter.Eventually.of_forall fun m => ?_)
          dsimp
          have hp1 : 0 < (1 : ℝ) / ((m : ℝ) + 2) := by positivity
          have hl1 : (1 : ℝ) / ((m : ℝ) + 2) < 1 := (div_lt_one (by positivity)).2 (by linarith)
          have hlt_u : u * (1 - 1 / ((m : ℝ) + 2)) < u :=
            mul_lt_of_lt_one_right hpos (by linarith)
          by_contra hge; push Not at hge
          exact not_lt.2 (csInf_le hbad_bdd
            ⟨⟨mul_nonneg hu_mem.1.1 (by linarith),
              mul_le_one₀ hu_mem.1.2 (by linarith) (by linarith)⟩, le_of_lt hge⟩) hlt_u
      · rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (htm hsI) (by dsimp [R]; linarith)
    have hb := hgr u hu_mem.1 cv c₀ hcv hc₀ hmem_u u ⟨hu_mem.1.1, le_rfl⟩
    rw [hinit_eq] at hb
    have hexp_le : Real.exp (K * u) ≤ Real.exp K :=
      Real.exp_le_exp.2 (mul_le_of_le_one_right hK hu_mem.1.2)
    have hlt1 : ‖(cv u, cvel cv u) - (c₀ u, cvel c₀ u)‖ < 1 := by
      calc ‖(cv u, cvel cv u) - (c₀ u, cvel c₀ u)‖
          ≤ Real.exp K * dist v v₀ :=
            le_trans hb (mul_le_mul_of_nonneg_right hexp_le dist_nonneg)
        _ ≤ Real.exp K * (1 / (Real.exp K + 1)) :=
            mul_le_mul_of_nonneg_left (le_trans (le_of_lt hlt_dv)
              (div_le_div_of_nonneg_right (min_le_left _ _) (by positivity)))
              (le_of_lt (Real.exp_pos K))
        _ < 1 := by rw [mul_one_div, div_lt_one (by positivity)]; linarith
    have htri : ‖(cv u, cvel cv u)‖ ≤
        ‖(c₀ u, cvel c₀ u)‖ + ‖(cv u, cvel cv u) - (c₀ u, cvel c₀ u)‖ := by
      simpa using norm_add_le (c₀ u, cvel c₀ u) ((cv u, cvel cv u) - (c₀ u, cvel c₀ u))
    have hc0u : ‖(c₀ u, cvel c₀ u)‖ ≤ ‖(c₀ tm, cvel c₀ tm)‖ := htm hu_mem.1
    have hu2 : ‖(c₀ tm, cvel c₀ tm)‖ + 2 ≤ ‖(cv u, cvel cv u)‖ := hu_mem.2
    linarith
  have hbound := hgr 1 ⟨zero_le_one, le_rfl⟩ cv c₀ hcv hc₀ (fun t ht =>
    ⟨by rw [Metric.mem_closedBall, dist_zero_right]; exact hstay t ht,
     by rw [Metric.mem_closedBall, dist_zero_right]
        exact le_trans (htm ht) (by dsimp [R]; linarith)⟩)
    1 ⟨zero_le_one, le_rfl⟩
  rw [mul_one, hinit_eq, hcv1, hc₀1] at hbound
  have hd1 : dist (E v) (E v₀) ≤ ‖(E v, cvel cv 1) - (E v₀, cvel c₀ 1)‖ := by
    rw [dist_eq_norm, Prod.norm_def]; exact le_max_left _ _
  calc dist (E v) (E v₀) ≤ Real.exp K * dist v v₀ := le_trans hd1 hbound
    _ ≤ Real.exp K * ((ε / 2) / (Real.exp K + 1)) :=
        mul_le_mul_of_nonneg_left (le_trans (le_of_lt hlt_dv)
          (div_le_div_of_nonneg_right (min_le_right _ _) (by positivity)))
          (le_of_lt (Real.exp_pos K))
    _ ≤ ε / 2 := by
        rw [mul_comm, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [Real.exp_pos K]
    _ < ε := half_lt_self hε

/-- Helper upgrading a continuous covering lift `E : ℝ × ℝ → ℝ × ℝ` of `expMap ∘ toTanN` to `C^∞`. -/
private lemma smooth_lift_of_continuous {U : Set (ℝ × ℝ)} (hUopen : IsOpen U)
    {F : ℝ × ℝ → N1} (hFs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) IN ∞ F U)
    {E : ℝ × ℝ → ℝ × ℝ} (hE_cont : ContinuousOn E U)
    (hE_cov : ∀ v ∈ U, covN (E v) = F v) :
    ContDiffOn ℝ ∞ E U := by
  intro v₀ hv₀
  set z₁ := F v₀
  obtain ⟨c, _, hc⟩ := chartAt_M1_eq z₁.proj
  set locSec : N1 → ℝ × ℝ := fun y =>
    (c + fromE1 (chartAt (ModelProd E1 D1) z₁ y).1, (chartAt (ModelProd E1 D1) z₁ y).2 e1Vec)
  have hF_ca : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) IN ∞ F v₀ := hFs.contMDiffAt (hUopen.mem_nhds hv₀)
  have hloc_ca : ContDiffAt ℝ ∞ (locSec ∘ F) v₀ := by
    have hch' : ContDiffAt ℝ ∞ (extChartAt IN z₁ ∘ F) v₀ :=
      contMDiffAt_iff_contDiffAt.1 ((contMDiffAt_extChartAt (I := IN) (x := z₁)).comp v₀ hF_ca)
    exact (contDiffAt_const.add ((contDiff_fromE1.comp contDiff_fst).contDiffAt.comp v₀ hch')
      ).prodMk ((((ContinuousLinearMap.apply ℝ ℝ e1Vec).comp
        (ContinuousLinearMap.snd ℝ E1 D1)).contDiff.contDiffAt).comp v₀ hch')
  have hcov_loc : ∀ y ∈ (chartAt (ModelProd E1 D1) z₁).source, covN (locSec y) = y := by
    intro y hy
    have hyp : y.proj ∈ (chartAt E1 z₁.proj).source := by rwa [chartAt_N1_source] at hy
    refine N1_ext ?_ ?_
    · change ((c + fromE1 (chartAt (ModelProd E1 D1) z₁ y).1 : ℝ) : M1) = y.proj
      rw [chartAt_N1_apply z₁ y hyp, hc]; exact (angleChart c).left_inv (by rwa [← hc])
    · exact (fibCoord_covN (locSec y)).trans
        (by dsimp only [locSec]; rw [chartAt_N1_apply z₁ y hyp]; rfl)
  have h0cov : covN (E v₀) = covN (locSec z₁) :=
    (hE_cov v₀ hv₀).trans (hcov_loc z₁ (mem_chart_source _ z₁)).symm
  obtain ⟨k, hk⟩ := (coe_eq_iff (E v₀).1 (locSec z₁).1).1 (congrArg TotalSpace.proj h0cov)
  have hE_ca : ContinuousAt E v₀ := (hE_cont v₀ hv₀).continuousAt (hUopen.mem_nhds hv₀)
  have hsrc : ∀ᶠ v in nhds v₀, F v ∈ (chartAt (ModelProd E1 D1) z₁).source :=
    hF_ca.continuousAt.preimage_mem_nhds
      ((chartAt (ModelProd E1 D1) z₁).open_source.mem_nhds (mem_chart_source _ z₁))
  have hdiff_ca : ContinuousAt (fun v => (E v).1 - (locSec (F v)).1) v₀ :=
    (continuous_fst.continuousAt.comp hE_ca).sub
      (continuous_fst.continuousAt.comp hloc_ca.continuousAt)
  have hev : E =ᶠ[nhds v₀] fun v => locSec (F v) + ((k : ℝ) * 4, 0) := by
    filter_upwards [hUopen.mem_nhds hv₀, hsrc, hdiff_ca.preimage_mem_nhds
      (Metric.ball_mem_nhds ((E v₀).1 - (locSec z₁).1) zero_lt_one)] with v hv hvs hnear
    have hvc : covN (E v) = covN (locSec (F v)) := (hE_cov v hv).trans (hcov_loc _ hvs).symm
    obtain ⟨l, hl⟩ := (coe_eq_iff (E v).1 (locSec (F v)).1).1 (congrArg TotalSpace.proj hvc)
    have hn : |((E v).1 - (locSec (F v)).1) - ((E v₀).1 - (locSec z₁).1)| < 1 := by
      rwa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hnear
    rw [abs_lt] at hn
    have hlk : l = k := by
      have a : (-1 : ℤ) < l - k :=
        by exact_mod_cast (show (-1 : ℝ) < ((l - k : ℤ) : ℝ) by push_cast; linarith)
      have b : l - k < 1 :=
        by exact_mod_cast (show ((l - k : ℤ) : ℝ) < 1 by push_cast; linarith)
      omega
    rw [hlk] at hl
    have h2 : (E v).2 = (locSec (F v)).2 := by
      have := congrArg fibCoord hvc; rwa [fibCoord_covN, fibCoord_covN] at this
    ext <;> dsimp <;> linarith
  exact ((hloc_ca.add contDiffAt_const).congr_of_eventuallyEq hev).contDiffWithinAt

/-- Unique local smooth lift of an exponential map `expMap : E1 × D1 → N1` on the star-shaped
open ball `U = {v : ℝ × ℝ | fQuad G x₀ v < r ^ 2}`. -/
private lemma lift_expMap (G : FlatMetric) {g : TensorField2 IN N1}
    (hg_cov : ∀ x u v : ℝ × ℝ, g (covN x) (toTanN u) (toTanN v) = fBilin G x u v)
    (x₀ : ℝ × ℝ) {r : ℝ} (_hr : 0 < r) {expMap : E1 × D1 → N1}
    (hEsmooth : ContMDiffOn 𝓘(ℝ, E1 × D1) IN ∞ expMap (tangentBall IN g (covN x₀) r))
    (hEgeo : ∀ w ∈ tangentBall IN g (covN x₀) r, ∃ γ : ℝ → N1,
      IsGeodesic IN g γ ∧ γ 0 = covN x₀ ∧ curveVelocity IN γ 0 = w ∧ γ 1 = expMap w) :
    ∃ E : ℝ × ℝ → ℝ × ℝ,
      ContDiffOn ℝ ∞ E {v | fQuad G x₀ v < r ^ 2} ∧
      (∀ v, fQuad G x₀ v < r ^ 2 → covN (E v) = expMap (toTanN v)) ∧
      (∀ v, fQuad G x₀ v < r ^ 2 → ∃ c : ℝ → ℝ × ℝ,
        SatisfiesEL G c ∧ c 0 = x₀ ∧ cvel c 0 = v ∧ c 1 = E v) := by
  have hmem_tb : ∀ v : ℝ × ℝ, fQuad G x₀ v < r ^ 2 → toTanN v ∈ tangentBall IN g (covN x₀) r := by
    intro v hv; change g (covN x₀) (toTanN v) (toTanN v) < r ^ 2; rw [hg_cov]; exact hv
  have hgeo_lift : ∀ v : ℝ × ℝ, (hv : fQuad G x₀ v < r ^ 2) →
      ∃ c : ℝ → ℝ × ℝ, SatisfiesEL G c ∧ c 0 = x₀ ∧ cvel c 0 = v ∧
        covN (c 1) = expMap (toTanN v) := by
    intro v hv
    obtain ⟨hgeo, hγ0, hγv, hγ1⟩ := (hEgeo (toTanN v) (hmem_tb v hv)).choose_spec
    obtain ⟨c, hel, hc0, hcv0, hccov⟩ := lift_geodesic_N1 G hg_cov hgeo x₀ hγ0
    have hcv : cvel c 0 = v := by
      have h1 := congrArg fromTanN (hcv0.trans hγv)
      rwa [fromTanN_toTanN, fromTanN_toTanN] at h1
    exact ⟨c, hel, hc0, hcv, (hccov 1).trans hγ1⟩
  set U : Set (ℝ × ℝ) := {v | fQuad G x₀ v < r ^ 2}
  have hUopen : IsOpen U := isOpen_lt (continuous_fQuad_snd G x₀) continuous_const
  set E : ℝ × ℝ → ℝ × ℝ := fun v =>
    open Classical in if hv : v ∈ U then (hgeo_lift v hv).choose 1 else x₀
  have hE_cov : ∀ v ∈ U, covN (E v) = expMap (toTanN v) := by
    intro v hv; dsimp [E]; rw [dif_pos hv]; exact (hgeo_lift v hv).choose_spec.2.2.2
  have hE_geo : ∀ v ∈ U, ∃ c : ℝ → ℝ × ℝ,
      SatisfiesEL G c ∧ c 0 = x₀ ∧ cvel c 0 = v ∧ c 1 = E v := fun v hv =>
    let hs := (hgeo_lift v hv).choose_spec
    ⟨(hgeo_lift v hv).choose, hs.1, hs.2.1, hs.2.2.1, by dsimp [E]; rw [dif_pos hv]⟩
  have hFs : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) IN ∞ (expMap ∘ toTanN) U :=
    hEsmooth.comp toTanN.contDiff.contMDiff.contMDiffOn hmem_tb
  exact ⟨E, smooth_lift_of_continuous hUopen hFs
    (el_endpoint_continuousOn G x₀ hUopen hE_geo) hE_cov, hE_cov, hE_geo⟩

/-! ### Final metric perturbation bound and zero-injectivity-radius contradiction -/

private lemma canGHat_nonneg (z : N1) (w : E1 × D1) : 0 ≤ canGHat z w w := by
  rw [canGHat_apply z w w]
  exact add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)

private lemma cInftyLocDist_nonneg
    (J₁ J₂ : TimeDepEndField IN N1) :
    0 ≤ cInftyLocDist IN circleExh J₁ J₂ := by
  refine tsum_nonneg (fun p => mul_nonneg (by positivity) (le_min zero_le_one ?_))
  unfold chartSeminorm
  exact Real.sSup_nonneg (by
    rintro c (rfl | ⟨t, _, x, _, rfl⟩)
    · exact le_rfl
    · exact norm_nonneg (iteratedFDeriv ℝ p.2
        (localEndDiff IN (circleExh.chart p.1) J₁ J₂) (t, x)))

private lemma triangle_2d_sq {a b : ℝ × ℝ} {C₁ C₂ : ℝ} (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : a.1 * a.1 + a.2 * a.2 ≤ C₁ ^ 2) (h2 : b.1 * b.1 + b.2 * b.2 ≤ C₂ ^ 2) :
    Real.sqrt ((a - b).1 * (a - b).1 + (a - b).2 * (a - b).2) ≤ C₁ + C₂ := by
  have hcs : (a.1 * b.1 + a.2 * b.2) ^ 2 ≤ (C₁ * C₂) ^ 2 := by
    have h0 : (a.1 * a.1 + a.2 * a.2) * (b.1 * b.1 + b.2 * b.2) - (a.1 * b.1 + a.2 * b.2) ^ 2 =
        (a.1 * b.2 - a.2 * b.1) ^ 2 := by ring
    calc (a.1 * b.1 + a.2 * b.2) ^ 2
        ≤ (a.1 * a.1 + a.2 * a.2) * (b.1 * b.1 + b.2 * b.2) := by
          linarith [h0, sq_nonneg (a.1 * b.2 - a.2 * b.1)]
      _ ≤ C₁ ^ 2 * C₂ ^ 2 := mul_le_mul h1 h2
          (add_nonneg (mul_self_nonneg _) (mul_self_nonneg _)) (sq_nonneg C₁)
      _ = (C₁ * C₂) ^ 2 := by ring
  have hab : -(a.1 * b.1 + a.2 * b.2) ≤ C₁ * C₂ :=
    le_trans (neg_le_abs _) (by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg hC₁ hC₂)]
      exact Real.sqrt_le_sqrt hcs)
  rw [← Real.sqrt_sq (add_nonneg hC₁ hC₂)]
  refine Real.sqrt_le_sqrt ?_
  simp only [Prod.fst_sub, Prod.snd_sub]
  linarith [h1, h2, hab,
    show (a.1 - b.1) * (a.1 - b.1) + (a.2 - b.2) * (a.2 - b.2) =
      (a.1 * a.1 + a.2 * a.2) + (b.1 * b.1 + b.2 * b.2) - 2 * (a.1 * b.1 + a.2 * b.2) by ring,
    show (C₁ + C₂) ^ 2 = C₁ ^ 2 + C₂ ^ 2 + 2 * (C₁ * C₂) by ring]

private lemma canGHat_sub_triangle (y : N1) (a b c : E1 × D1) {C₁ C₂ : ℝ}
    (hC₁ : 0 ≤ C₁) (hC₂ : 0 ≤ C₂)
    (h1 : canGHat y (a - c) (a - c) ≤ C₁ ^ 2) (h2 : canGHat y (b - c) (b - c) ≤ C₂ ^ 2) :
    Real.sqrt (canGHat y (a - b) (a - b)) ≤ C₁ + C₂ := by
  rw [canGHat_apply y (a - c) (a - c)] at h1
  rw [canGHat_apply y (b - c) (b - c)] at h2
  have hsub : fromTanN (a - b) = fromTanN (a - c) - fromTanN (b - c) := by
    rw [← fromTanN.map_sub]; congr 1; abel
  rw [canGHat_apply y (a - b) (a - b), hsub]
  exact triangle_2d_sq hC₁ hC₂ h1 h2

private lemma supDist_bddAbove {J₁ J₂ : TimeDepEndField IN N1}
    (hJ₁ : J₁ ∈ compatibleACSSpace 1 M1 circleSasaki)
    (hJ₂ : J₂ ∈ compatibleACSSpace 1 M1 circleSasaki) :
    BddAbove (insert (0 : ℝ)
      {c : ℝ | ∃ (s : ℝ) (y : N1) (u : TangentSpace IN y),
        canGHat y u u = 1 ∧
          c = Real.sqrt (canGHat y (J₁ s y u - J₂ s y u) (J₁ s y u - J₂ s y u))}) := by
  obtain ⟨C₁, hC₁, hb₁⟩ := hJ₁.2.2.2
  obtain ⟨C₂, hC₂, hb₂⟩ := hJ₂.2.2.2
  refine ⟨C₁ + C₂, ?_⟩
  rintro c (rfl | ⟨s, y, u, hu1, rfl⟩)
  · linarith
  · have h1 : canGHat y (J₁ s y u - canJHat y u) (J₁ s y u - canJHat y u) ≤
        C₁ ^ 2 * canGHat y u u := hb₁ s y u
    rw [hu1, mul_one] at h1
    have h2 : canGHat y (J₂ s y u - canJHat y u) (J₂ s y u - canJHat y u) ≤
        C₂ ^ 2 * canGHat y u u := hb₂ s y u
    rw [hu1, mul_one] at h2
    exact canGHat_sub_triangle y (J₁ s y u) (J₂ s y u) (canJHat y u) hC₁ hC₂ h1 h2

private lemma supDist_scale_step {a b c s : ℝ} (hb : 0 < b) (ha : 0 ≤ a) (hs2 : s ^ 2 * b = 1)
    (hmem : Real.sqrt (s ^ 2 * a) ≤ c) : a ≤ c ^ 2 * b := by
  have hsq : s ^ 2 * a ≤ c ^ 2 := by
    have h := mul_self_le_mul_self (Real.sqrt_nonneg _) hmem
    rwa [← sq, ← sq, Real.sq_sqrt (mul_nonneg (sq_nonneg s) ha)] at h
  calc a = (s ^ 2 * b) * a := by rw [hs2, one_mul]
    _ = (s ^ 2 * a) * b := by ring
    _ ≤ c ^ 2 * b := mul_le_mul_of_nonneg_right hsq (le_of_lt hb)

private lemma bilin_smul_eq {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (s : ℝ) (u : V) :
    B (s • u) (s • u) = s ^ 2 * B u u := by
  simp only [map_smul, smul_apply, smul_eq_mul]; ring

private lemma bilin_smul_sub_eq {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (L₁ L₂ : V →L[ℝ] V) (s : ℝ) (w : V) :
    B (L₁ (s • w) - L₂ (s • w)) (L₁ (s • w) - L₂ (s • w)) =
      s ^ 2 * B (L₁ w - L₂ w) (L₁ w - L₂ w) := by
  rw [map_smul, map_smul, ← smul_sub]; exact bilin_smul_eq B s (L₁ w - L₂ w)

private lemma supDist_bound_pointwise {J₁ J₂ : TimeDepEndField IN N1}
    (hJ₁ : J₁ ∈ compatibleACSSpace 1 M1 circleSasaki)
    (hJ₂ : J₂ ∈ compatibleACSSpace 1 M1 circleSasaki)
    (t : ℝ) (z : N1) (w : TangentSpace IN z) :
    canGHat z (J₁ t z w - J₂ t z w) (J₁ t z w - J₂ t z w) ≤
      supDist IN canGHat J₁ J₂ ^ 2 * canGHat z w w := by
  have hbdd := supDist_bddAbove hJ₁ hJ₂
  by_cases hw : w = 0
  · subst hw; simp only [map_zero, sub_self, mul_zero, le_rfl]
  · have hpos : 0 < canGHat z w w := isSasaki_canGHat.1.2.2 z w hw
    set s : ℝ := (Real.sqrt (canGHat z w w))⁻¹
    have hs2 : s ^ 2 * canGHat z w w = 1 := by
      dsimp [s]; rw [inv_pow, Real.sq_sqrt (le_of_lt hpos), inv_mul_cancel₀ (ne_of_gt hpos)]
    have hsw : canGHat z (s • w) (s • w) = 1 := (bilin_smul_eq (canGHat z) s w).trans hs2
    have hmem : Real.sqrt (s ^ 2 * canGHat z (J₁ t z w - J₂ t z w) (J₁ t z w - J₂ t z w)) ≤
        supDist IN canGHat J₁ J₂ := by
      rw [← bilin_smul_sub_eq (canGHat z) (J₁ t z) (J₂ t z) s w]
      exact le_csSup hbdd (Set.mem_insert_of_mem 0 ⟨t, z, s • w, hsw, rfl⟩)
    exact supDist_scale_step hpos (canGHat_nonneg z (J₁ t z w - J₂ t z w)) hs2 hmem

private lemma bilip_algebra {Mh gw g0w ghw ghd om : ℝ} (hMh_ge : 2 ≤ Mh)
    (hnn_w : 0 ≤ ghw) (hd_le : ghd ≤ (1 / (4 * Mh)) ^ 2 * ghw)
    (hsub : gw - g0w = om) (hcs : om ^ 2 ≤ ghw * ghd) (hg0_lo : ghw ≤ Mh * g0w) :
    (1 / 2 : ℝ) * g0w ≤ gw ∧ gw ≤ 2 * g0w := by
  have hom_sq : (gw - g0w) ^ 2 ≤ ((1 / (4 * Mh)) * ghw) ^ 2 := by
    rw [hsub]
    calc om ^ 2 ≤ ghw * ((1 / (4 * Mh)) ^ 2 * ghw) :=
          le_trans hcs (mul_le_mul_of_nonneg_left hd_le hnn_w)
      _ = ((1 / (4 * Mh)) * ghw) ^ 2 := by ring
  have h1 : |gw - g0w| ≤ (1 / (4 * Mh)) * ghw := by
    rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (mul_nonneg (by positivity) hnn_w)]
    exact Real.sqrt_le_sqrt hom_sq
  have habs : |gw - g0w| ≤ (1 / 4) * g0w := by
    have hMne : Mh ≠ 0 := by linarith
    have hid : (1 / (4 * Mh)) * (Mh * g0w) = (1 / 4) * g0w := by field_simp
    exact le_trans h1 ((mul_le_mul_of_nonneg_left hg0_lo (by positivity)).trans_eq hid)
  have hg0_nn : 0 ≤ g0w := nonneg_of_mul_nonneg_right (le_trans hnn_w hg0_lo) (by linarith)
  rw [abs_le] at habs
  exact ⟨by linarith, by linarith⟩

private lemma canOmega_cs (z : N1) (u v : E1 × D1) :
    canOmega z u v ^ 2 ≤ canGHat z u u * canGHat z v v := by
  rw [canOmega_apply z u v, canGHat_apply z u u, canGHat_apply z v v]
  set a := fromTanN u; set b := fromTanN v
  linarith [sq_nonneg (a.1 * b.1 + a.2 * b.2),
    show (a.1 * a.1 + a.2 * a.2) * (b.1 * b.1 + b.2 * b.2) - (a.1 * b.2 - a.2 * b.1) ^ 2 =
      (a.1 * b.1 + a.2 * b.2) ^ 2 by ring]

private lemma canGHat_le_Mh_g0 (Mh : ℝ) (hMh_ge : 2 ≤ Mh)
    (hMh : ∀ y u : ℝ × ℝ,
      Mh⁻¹ * (u.1 ^ 2 + u.2 ^ 2) ≤ hQuad y u ∧ hQuad y u ≤ Mh * (u.1 ^ 2 + u.2 ^ 2))
    (z : N1) (w : E1 × D1) :
    canGHat z w w ≤ Mh * associatedMetric 1 M1 canOmega J0 0 z w w := by
  obtain ⟨y, ha, hb, hd⟩ := aJ_bJ_dJ_is_h z
  have hq : associatedMetric 1 M1 canOmega J0 0 z w w = hQuad y (fromTanN w) := by
    change canOmega z w (J0 0 z w) = _
    rw [canOmega_apply z w (J0 0 z w), fromTanN_J0 0 z w, ha, hb, hd]; unfold hQuad; ring
  rw [hq, canGHat_apply z w w]
  set a := fromTanN w
  exact (inv_mul_le_iff₀ (show (0 : ℝ) < Mh by linarith)).1
    (by linarith [(hMh y a).1, show a.1 ^ 2 = a.1 * a.1 by ring, show a.2 ^ 2 = a.2 * a.2 by ring])

private lemma bilip_near_J0 (Mh : ℝ) (hMh_ge : 2 ≤ Mh)
    (hMh : ∀ y u : ℝ × ℝ,
      Mh⁻¹ * (u.1 ^ 2 + u.2 ^ 2) ≤ hQuad y u ∧ hQuad y u ≤ Mh * (u.1 ^ 2 + u.2 ^ 2))
    {J' : TimeDepEndField IN N1}
    (hJ' : J' ∈ compatibleACSSpace 1 M1 circleSasaki)
    (hclose : supDist IN canGHat J' J0 < 1 / (4 * Mh))
    (z : N1) (w : TangentSpace IN z) :
    (1 / 2 : ℝ) * associatedMetric 1 M1 canOmega J0 0 z w w ≤
      associatedMetric 1 M1 canOmega J' 0 z w w ∧
    associatedMetric 1 M1 canOmega J' 0 z w w ≤
      2 * associatedMetric 1 M1 canOmega J0 0 z w w := by
  have hnn_w : 0 ≤ canGHat z w w := canGHat_nonneg z w
  have hsd_nn : 0 ≤ supDist IN canGHat J' J0 :=
    Real.sSup_nonneg (by rintro c (rfl | ⟨_, _, _, _, rfl⟩); exact le_rfl; exact Real.sqrt_nonneg _)
  have hd_le : canGHat z (J' 0 z w - J0 0 z w) (J' 0 z w - J0 0 z w) ≤
      (1 / (4 * Mh)) ^ 2 * canGHat z w w :=
    le_trans (supDist_bound_pointwise hJ' (J0_mem_space Mh hMh_ge hMh) 0 z w)
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hsd_nn (le_of_lt hclose) 2) hnn_w)
  have hsub : associatedMetric 1 M1 canOmega J' 0 z w w -
      associatedMetric 1 M1 canOmega J0 0 z w w = canOmega z w (J' 0 z w - J0 0 z w) :=
    ((canOmega z w).map_sub (J' 0 z w) (J0 0 z w)).symm
  exact bilip_algebra hMh_ge hnn_w hd_le hsub
    (canOmega_cs z w (J' 0 z w - J0 0 z w)) (canGHat_le_Mh_g0 Mh hMh_ge hMh z w)

private lemma pullback_entry_smooth {J' : TimeDepEndField IN N1}
    (hJ' : J' ∈ compatibleACSSpace 1 M1 circleSasaki) (u v : E1 × D1) :
    ContDiff ℝ ∞ (fun x : ℝ × ℝ => associatedMetric 1 M1 canOmega J' 0 (covN x) u v) := by
  have hU : IsSmoothVectorField IN (fun _ => v) :=
    (isSmoothVF_N1_iff _).2 (contMDiff_const (c := fromTanN v))
  have h0id : ContMDiff IN (𝓘(ℝ).prod IN) ∞ (fun z : N1 => ((0 : ℝ), z)) :=
    (contMDiff_const (c := (0 : ℝ))).prodMk contMDiff_id
  have hJvf := (isSmoothVF_N1_iff _).1 ((hJ'.1 _ hU).comp h0id)
  have hg_m : ContMDiff IN 𝓘(ℝ) ∞ (fun z => associatedMetric 1 M1 canOmega J' 0 z u v) := by
    have heq : (fun z => associatedMetric 1 M1 canOmega J' 0 z u v) = fun z =>
        (fromTanN u).1 * (fromTanN (J' 0 z v)).2 - (fromTanN u).2 * (fromTanN (J' 0 z v)).1 :=
      funext fun z => canOmega_apply z u (J' 0 z v)
    rw [heq]
    exact (contMDiff_const.mul (cm_snd hJvf)).sub (contMDiff_const.mul (cm_fst hJvf))
  exact contMDiff_iff_contDiff.1 (hg_m.comp contMDiff_covN)

private lemma symm_bilin_expand {V : Type*} [AddCommGroup V] [TopologicalSpace V] [Module ℝ V]
    (B : V →L[ℝ] V →L[ℝ] ℝ) (e1 e2 : V) (hsym : B e2 e1 = B e1 e2) (u v : ℝ × ℝ) :
    B (u.1 • e1 + u.2 • e2) (v.1 • e1 + v.2 • e2) =
      B e1 e1 * (u.1 * v.1) + B e1 e2 * (u.1 * v.2 + u.2 * v.1) + B e2 e2 * (u.2 * v.2) := by
  simp only [map_add, map_smul, add_apply, smul_apply, smul_eq_mul, hsym]; ring

private lemma exists_pullback_flatMetric {J' : TimeDepEndField IN N1}
    (hJ' : J' ∈ compatibleACSSpace 1 M1 circleSasaki) :
    ∃ G : FlatMetric, ∀ x u v : ℝ × ℝ,
      associatedMetric 1 M1 canOmega J' 0 (covN x) (toTanN u) (toTanN v) = fBilin G x u v := by
  let g := associatedMetric 1 M1 canOmega J' 0
  have hdec : ∀ (z : N1) (u : ℝ × ℝ),
      (u.1 • (toTanN (1, 0) : TangentSpace IN z) +
        u.2 • (toTanN (0, 1) : TangentSpace IN z)) = (toTanN u : TangentSpace IN z) := by
    intro z u
    rw [← toTanN.map_smul, ← toTanN.map_smul, ← toTanN.map_add]; congr 1; ext <;> simp
  have hexp : ∀ x u v : ℝ × ℝ, g (covN x) (toTanN u) (toTanN v) =
      g (covN x) (toTanN (1, 0)) (toTanN (1, 0)) * (u.1 * v.1) +
      g (covN x) (toTanN (1, 0)) (toTanN (0, 1)) * (u.1 * v.2 + u.2 * v.1) +
      g (covN x) (toTanN (0, 1)) (toTanN (0, 1)) * (u.2 * v.2) := by
    intro x u v
    have h := symm_bilin_expand (g (covN x)) (toTanN (1, 0)) (toTanN (0, 1))
      ((hJ'.2.2.1 0).2.1 (covN x) (toTanN (0, 1)) (toTanN (1, 0))) u v
    exact (congrArg₂ (fun a b => g (covN x) a b) (hdec (covN x) u).symm
      (hdec (covN x) v).symm).trans h
  refine ⟨{ g11 := fun x => g (covN x) (toTanN (1, 0)) (toTanN (1, 0))
            g12 := fun x => g (covN x) (toTanN (1, 0)) (toTanN (0, 1))
            g22 := fun x => g (covN x) (toTanN (0, 1)) (toTanN (0, 1))
            smooth11 := pullback_entry_smooth hJ' _ _
            smooth12 := pullback_entry_smooth hJ' _ _
            smooth22 := pullback_entry_smooth hJ' _ _
            pos_def := fun x u hu => by
              have hne : (toTanN u : TangentSpace IN (covN x)) ≠ 0 := fun h => hu (by
                have h1 := congrArg fromTanN (show (toTanN u : E1 × D1) = 0 from h)
                rwa [fromTanN_toTanN, map_zero] at h1)
              have hp : 0 < g (covN x) (toTanN u) (toTanN u) :=
                (hJ'.2.2.1 0).2.2 (covN x) (toTanN u) hne
              rw [hexp x u u] at hp
              linarith [hp, show u.1 * u.1 = u.1 ^ 2 by ring, show u.2 * u.2 = u.2 ^ 2 by ring,
                show u.1 * u.2 + u.2 * u.1 = 2 * u.1 * u.2 by ring] },
    fun x u v => (hexp x u v).trans (by unfold fBilin; ring)⟩

private noncomputable def waistP (δ cp s : ℝ) : ℝ × ℝ :=
  (δ * waistR * Real.cos s, cp + δ * waistR * Real.sin s)

private noncomputable def waistQ (δ cp s : ℝ) : ℝ × ℝ :=
  (-(δ * waistR * Real.cos s), cp - δ * waistR * Real.sin s)

private lemma curveLength_covN (G : FlatMetric) {g : TensorField2 IN N1}
    (hg_cov : ∀ x u v : ℝ × ℝ, g (covN x) (toTanN u) (toTanN v) = fBilin G x u v)
    {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c) :
    curveLength IN g (covN ∘ c) = ∫ t in (0 : ℝ)..1, Real.sqrt (fQuad G (c t) (cvel c t)) := by
  unfold curveLength
  refine intervalIntegral.integral_congr (fun t _ => ?_)
  congr 1; dsimp only [Function.comp]
  rw [curveVelocity_covN hc t]; exact hg_cov (c t) (cvel c t) (cvel c t)

private lemma flat_curveLength_le_waist (G : FlatMetric) {δ cp : ℝ}
    (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hg0_patch : ∀ x u : ℝ × ℝ, |x.1| < 2 → |x.2 - cp| < 3 / 2 →
      (1 / 2 : ℝ) * hQuad (x.1 / δ, (x.2 - cp) / δ) u ≤ fQuad G x u ∧
      fQuad G x u ≤ 2 * hQuad (x.1 / δ, (x.2 - cp) / δ) u)
    (s : ℝ) :
    (∫ t in (0 : ℝ)..1, Real.sqrt (fQuad G
      (δ * (waistR * Real.cos (s + π * t)), cp + δ * (waistR * Real.sin (s + π * t)))
      (cvel (fun τ => (δ * (waistR * Real.cos (s + π * τ)),
        cp + δ * (waistR * Real.sin (s + π * τ)))) t))) < (1 / 100) * δ := by
  have hwR := waistR_bounds
  set γ₀ : ℝ → ℝ × ℝ := fun t => (waistR * Real.cos (s + π * t), waistR * Real.sin (s + π * t))
  set c : ℝ → ℝ × ℝ := fun t => (δ * (γ₀ t).1, cp + δ * (γ₀ t).2)
  have hγ₀1 : ContDiff ℝ ∞ (fun t => (γ₀ t).1) :=
    contDiff_const.mul (Real.contDiff_cos.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hγ₀2 : ContDiff ℝ ∞ (fun t => (γ₀ t).2) :=
    contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.add (contDiff_const.mul contDiff_id)))
  have hc_s : ContDiff ℝ ∞ c :=
    (contDiff_const.mul hγ₀1).prodMk (contDiff_const.add (contDiff_const.mul hγ₀2))
  have hcv : ∀ t : ℝ, cvel c t = δ • cvel γ₀ t := fun t => Prod.ext
    ((((hγ₀1.differentiable smooth_ne_zero t).hasDerivAt).const_mul δ).deriv)
    (((((hγ₀2.differentiable smooth_ne_zero t).hasDerivAt).const_mul δ).const_add cp).deriv)
  have hdw : δ * waistR < 3 / 8 := by
    calc δ * waistR ≤ (1 / 2) * waistR := mul_le_mul_of_nonneg_right hδ_half (le_of_lt hwR.1)
      _ < (1 / 2) * (3 / 4) := mul_lt_mul_of_pos_left hwR.2 (by norm_num)
      _ = 3 / 8 := by norm_num
  have hpt : ∀ t : ℝ, Real.sqrt (fQuad G (c t) (cvel c t)) ≤
      (Real.sqrt 2 * δ) * Real.sqrt (hQuad (γ₀ t) (cvel γ₀ t)) := by
    intro t; rw [hcv t]
    have hc1 : |(c t).1| < 2 := by
      change |δ * (waistR * Real.cos (s + π * t))| < 2
      rw [← mul_assoc, abs_mul, abs_of_pos (mul_pos hδ_pos hwR.1)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.abs_cos_le_one _)
        (le_of_lt (mul_pos hδ_pos hwR.1))) (by linarith)
    have hc2 : |(c t).2 - cp| < 3 / 2 := by
      change |cp + δ * (waistR * Real.sin (s + π * t)) - cp| < 3 / 2
      rw [add_sub_cancel_left, ← mul_assoc, abs_mul, abs_of_pos (mul_pos hδ_pos hwR.1)]
      exact lt_of_le_of_lt (mul_le_mul_of_nonneg_left (Real.abs_sin_le_one _)
        (le_of_lt (mul_pos hδ_pos hwR.1))) (by linarith)
    have hup := (hg0_patch (c t) (δ • cvel γ₀ t) hc1 hc2).2
    have hdne : δ ≠ 0 := ne_of_gt hδ_pos
    have hresc : ((c t).1 / δ, ((c t).2 - cp) / δ) = γ₀ t := Prod.ext
      (by change δ * (γ₀ t).1 / δ = (γ₀ t).1; field_simp)
      (by change (cp + δ * (γ₀ t).2 - cp) / δ = (γ₀ t).2; rw [add_sub_cancel_left]; field_simp)
    have hsc : hQuad (γ₀ t) (δ • cvel γ₀ t) = δ ^ 2 * hQuad (γ₀ t) (cvel γ₀ t) := by
      unfold hQuad; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
    rw [hresc, hsc] at hup
    rw [show (Real.sqrt 2 * δ) * Real.sqrt (hQuad (γ₀ t) (cvel γ₀ t)) =
        Real.sqrt (2 * (δ ^ 2 * hQuad (γ₀ t) (cvel γ₀ t))) by
      rw [Real.sqrt_mul (by norm_num), Real.sqrt_mul (sq_nonneg δ),
        Real.sqrt_sq (le_of_lt hδ_pos), mul_assoc]]
    exact Real.sqrt_le_sqrt hup
  have hd1 := (hγ₀1.of_le one_le_smooth).continuous_deriv le_rfl
  have hd2 := (hγ₀2.of_le one_le_smooth).continuous_deriv le_rfl
  have hint1 : IntervalIntegrable (fun t => Real.sqrt (fQuad G (c t) (cvel c t)))
      MeasureTheory.volume 0 1 := by
    have hv1 := ((contDiff_fst.comp hc_s).of_le one_le_smooth).continuous_deriv le_rfl
    have hv2 := ((contDiff_snd.comp hc_s).of_le one_le_smooth).continuous_deriv le_rfl
    exact (((((G.smooth11.continuous.comp hc_s.continuous).mul hv1).mul hv1).add
      ((G.smooth12.continuous.comp hc_s.continuous).mul ((hv1.mul hv2).add (hv2.mul hv1)))).add
      (((G.smooth22.continuous.comp hc_s.continuous).mul hv2).mul hv2)).sqrt.intervalIntegrable 0 1
  have hint2 : IntervalIntegrable
      (fun t => (Real.sqrt 2 * δ) * Real.sqrt (hQuad (γ₀ t) (cvel γ₀ t)))
      MeasureTheory.volume 0 1 := by
    have hcγ₀ := hγ₀1.continuous.prodMk hγ₀2.continuous
    unfold hQuad
    exact (continuous_const.mul ((((contDiff_h11.continuous.comp hcγ₀).mul (hd1.pow 2)).add
      (((continuous_const.mul (contDiff_h12.continuous.comp hcγ₀)).mul hd1).mul hd2)).add
      ((contDiff_h22.continuous.comp hcγ₀).mul (hd2.pow 2))).sqrt).intervalIntegrable 0 1
  have hle : (∫ t in (0 : ℝ)..1, Real.sqrt (fQuad G (c t) (cvel c t))) ≤
      Real.sqrt 2 * δ * ∫ t in (0 : ℝ)..1, Real.sqrt (hQuad (γ₀ t) (cvel γ₀ t)) :=
    (intervalIntegral.integral_mono_on zero_le_one hint1 hint2 (fun t _ => hpt t)).trans_eq
      (intervalIntegral.integral_const_mul _ _)
  have hsemi := waist_semicircle_length s
  have hsqrt2 : Real.sqrt 2 * (7 / 1000) < 1 / 100 := by
    have : Real.sqrt 2 < 10 / 7 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 10 / 7)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  calc (∫ t in (0 : ℝ)..1, Real.sqrt (fQuad G (c t) (cvel c t)))
      ≤ Real.sqrt 2 * δ * (7 / 1000) :=
        le_trans hle (mul_le_mul_of_nonneg_left (le_of_lt hsemi) (by positivity))
    _ = (Real.sqrt 2 * (7 / 1000)) * δ := by ring
    _ < (1 / 100) * δ := mul_lt_mul_of_pos_right hsqrt2 hδ_pos

private lemma waist_riemDist_lt (G : FlatMetric) {g : TensorField2 IN N1}
    (hg_cov : ∀ x u v : ℝ × ℝ, g (covN x) (toTanN u) (toTanN v) = fBilin G x u v)
    {δ cp : ℝ} (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hg0_patch : ∀ x u : ℝ × ℝ, |x.1| < 2 → |x.2 - cp| < 3 / 2 →
      (1 / 2 : ℝ) * hQuad (x.1 / δ, (x.2 - cp) / δ) u ≤ fQuad G x u ∧
      fQuad G x u ≤ 2 * hQuad (x.1 / δ, (x.2 - cp) / δ) u)
    (s : ℝ) :
    riemDist IN g (covN (waistP δ cp s)) (covN (waistQ δ cp s)) <
      ENNReal.ofReal ((1 / 100) * δ) := by
  set c : ℝ → ℝ × ℝ := fun t =>
    (δ * (waistR * Real.cos (s + π * t)), cp + δ * (waistR * Real.sin (s + π * t)))
  have hc_s : ContDiff ℝ ∞ c :=
    (contDiff_const.mul (contDiff_const.mul
      (Real.contDiff_cos.comp (contDiff_const.add (contDiff_const.mul contDiff_id))))).prodMk
      (contDiff_const.add (contDiff_const.mul (contDiff_const.mul
        (Real.contDiff_sin.comp (contDiff_const.add (contDiff_const.mul contDiff_id))))))
  have hγ_s : ContMDiff 𝓘(ℝ) IN ∞ (covN ∘ c) :=
    contMDiff_covN.comp (contMDiff_iff_contDiff.2 hc_s)
  have hγ0 : (covN ∘ c) 0 = covN (waistP δ cp s) := by
    dsimp [c, waistP]; congr 1; apply Prod.ext <;> simp <;> ring
  have hγ1 : (covN ∘ c) 1 = covN (waistQ δ cp s) := by
    dsimp [c, waistQ]; congr 1
    apply Prod.ext <;> simp [Real.cos_add_pi, Real.sin_add_pi] <;> ring
  have hlt : curveLength IN g (covN ∘ c) < (1 / 100) * δ := by
    rw [curveLength_covN G hg_cov hc_s]
    exact flat_curveLength_le_waist G hδ_pos hδ_half hg0_patch s
  exact lt_of_le_of_lt (iInf_le _ ⟨covN ∘ c, hγ_s, hγ0, hγ1⟩)
    ((ENNReal.ofReal_lt_ofReal_iff (by positivity)).2 hlt)

private lemma short_el_confined (G : FlatMetric) {δ cp : ℝ}
    (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hg0_patch : ∀ x u : ℝ × ℝ, |x.1| < 2 → |x.2 - cp| < 3 / 2 →
      (1 / 2 : ℝ) * hQuad (x.1 / δ, (x.2 - cp) / δ) u ≤ fQuad G x u ∧
      fQuad G x u ≤ 2 * hQuad (x.1 / δ, (x.2 - cp) / δ) u)
    (s : ℝ) (c : ℝ → ℝ × ℝ) (hc : SatisfiesEL G c) (hc0 : c 0 = waistP δ cp s)
    (hcspeed : fQuad G (waistP δ cp s) (cvel c 0) ≤ ((1 / 100) * δ) ^ 2) :
    ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (c u).1 ^ 2 + ((c u).2 - cp) ^ 2 < ((3 / 4) * δ) ^ 2 ∧ c u ≠ (0, cp) := by
  have hwR := waistR_bounds
  let P := waistP δ cp
  -- Rescaled curve `y(t) := ((c t).1 / δ, ((c t).2 - cp) / δ)`
  set y : ℝ → ℝ × ℝ := fun t => ((c t).1 / δ, ((c t).2 - cp) / δ)
  have hy_s : ContDiff ℝ ∞ y :=
    (((contDiff_fst.comp hc.1).div_const δ).prodMk
      (((contDiff_snd.comp hc.1).sub contDiff_const).div_const δ))
  have hy0 : (y 0).1 ^ 2 + (y 0).2 ^ 2 = waistR ^ 2 := by
    have hdne : δ ≠ 0 := ne_of_gt hδ_pos
    dsimp [y]; rw [hc0]; dsimp [P, waistP]
    have h1 : δ * waistR * Real.cos s / δ = waistR * Real.cos s := by field_simp
    have h2 : (cp + δ * waistR * Real.sin s - cp) / δ = waistR * Real.sin s := by
      rw [add_sub_cancel_left]; field_simp
    rw [h1, h2]
    calc (waistR * Real.cos s) ^ 2 + (waistR * Real.sin s) ^ 2
        = waistR ^ 2 * (Real.cos s ^ 2 + Real.sin s ^ 2) := by ring
      _ = waistR ^ 2 := by rw [Real.cos_sq_add_sin_sq, mul_one]
  have hlen_sub : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      (∀ τ ∈ Set.Icc (0 : ℝ) u, (y τ).1 ^ 2 + (y τ).2 ^ 2 ≤ 9 / 16) →
      (∫ t in (0 : ℝ)..1, Real.sqrt (hQuad (y (u * t)) (cvel (fun r => y (u * r)) t))) ≤
        Real.sqrt 2 / 100 := by
    intro u hu hin
    set yu : ℝ → ℝ × ℝ := fun r => y (u * r)
    have hyu_s : ContDiff ℝ ∞ yu := hy_s.comp (contDiff_const.mul contDiff_id)
    have hpt : ∀ t ∈ Set.Icc (0 : ℝ) 1,
        Real.sqrt (hQuad (yu t) (cvel yu t)) ≤ Real.sqrt 2 / 100 := by
      intro t ht
      have hut : u * t ∈ Set.Icc (0 : ℝ) 1 := ⟨mul_nonneg hu.1 ht.1, mul_le_one₀ hu.2 ht.1 ht.2⟩
      have hinu := hin (u * t) ⟨mul_nonneg hu.1 ht.1, mul_le_of_le_one_right hu.1 ht.2⟩
      have hc1 : |(c (u * t)).1| < 2 := by
        have hsq : ((c (u * t)).1 / δ) ^ 2 ≤ 9 / 16 := by
          dsimp [y] at hinu; linarith [sq_nonneg (y (u * t)).2]
        have habs : |(c (u * t)).1 / δ| ≤ 3 / 4 := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
          exact Real.sqrt_le_sqrt (by linarith [hsq])
        rw [abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos] at habs; linarith
      have hc2 : |(c (u * t)).2 - cp| < 3 / 2 := by
        have hsq : (((c (u * t)).2 - cp) / δ) ^ 2 ≤ 9 / 16 := by
          dsimp [y] at hinu; linarith [sq_nonneg (y (u * t)).1]
        have habs : |((c (u * t)).2 - cp) / δ| ≤ 3 / 4 := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 3 / 4)]
          exact Real.sqrt_le_sqrt (by linarith [hsq])
        rw [abs_div, abs_of_pos hδ_pos, div_le_iff₀ hδ_pos] at habs; linarith
      have hc1d : HasDerivAt (fun r => (c (u * r)).1) ((cvel c (u * t)).1 * u) t :=
        ((contDiff_fst.comp hc.1).differentiable smooth_ne_zero (u * t)).hasDerivAt.comp t
          (((hasDerivAt_id t).const_mul u).congr_deriv (mul_one u))
      have hc2d : HasDerivAt (fun r => (c (u * r)).2) ((cvel c (u * t)).2 * u) t :=
        ((contDiff_snd.comp hc.1).differentiable smooth_ne_zero (u * t)).hasDerivAt.comp t
          (((hasDerivAt_id t).const_mul u).congr_deriv (mul_one u))
      have hvel : cvel (fun r => c (u * r)) t = δ • cvel yu t := by
        have hy1d : HasDerivAt (fun r => (c (u * r)).1 / δ) ((cvel c (u * t)).1 * u / δ) t :=
          hc1d.div_const δ
        have hy2d : HasDerivAt (fun r => ((c (u * r)).2 - cp) / δ)
            ((cvel c (u * t)).2 * u / δ) t :=
          (hc2d.sub_const cp).div_const δ
        have hdne : δ ≠ 0 := ne_of_gt hδ_pos
        apply Prod.ext
        · change deriv (fun r => (c (u * r)).1) t = δ * deriv (fun r => (c (u * r)).1 / δ) t
          rw [hc1d.deriv, hy1d.deriv]; field_simp
        · change deriv (fun r => (c (u * r)).2) t = δ * deriv (fun r => ((c (u * r)).2 - cp) / δ) t
          rw [hc2d.deriv, hy2d.deriv]; field_simp
      have hcu_vel : cvel (fun r => c (u * r)) t = u • cvel c (u * t) := by
        apply Prod.ext
        · change deriv (fun r => (c (u * r)).1) t = u * (cvel c (u * t)).1
          rw [hc1d.deriv]; ring
        · change deriv (fun r => (c (u * r)).2) t = u * (cvel c (u * t)).2
          rw [hc2d.deriv]; ring
      have hlo := (hg0_patch (c (u * t)) (δ • cvel yu t) hc1 hc2).1
      have hfq_le : fQuad G (c (u * t)) (δ • cvel yu t) ≤ ((1 / 100) * δ) ^ 2 := by
        rw [← hvel, hcu_vel]
        have hsc : fQuad G (c (u * t)) (u • cvel c (u * t)) =
            u ^ 2 * fQuad G (c (u * t)) (cvel c (u * t)) := by
          rw [fQuad_eq, fQuad_eq]
          simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
        rw [hsc, satisfiesEL_const_speed G hc hut, hc0]
        have hu2 : u ^ 2 ≤ 1 := by nlinarith [hu.1, hu.2]
        exact le_trans (mul_le_of_le_one_left (fQuad_nonneg G _ _) hu2) hcspeed
      have hsc_h : hQuad (yu t) (δ • cvel yu t) = δ ^ 2 * hQuad (yu t) (cvel yu t) := by
        unfold hQuad; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring
      change (1 / 2 : ℝ) * hQuad (yu t) (δ • cvel yu t) ≤ _ at hlo
      rw [hsc_h] at hlo
      have hhq_le : hQuad (yu t) (cvel yu t) ≤ (Real.sqrt 2 / 100) ^ 2 := by
        rw [div_pow, Real.sq_sqrt (by norm_num)]
        have h1 : δ ^ 2 * hQuad (yu t) (cvel yu t) ≤ δ ^ 2 * (2 / 100 ^ 2) := by linarith
        exact le_of_mul_le_mul_left h1 (sq_pos_of_pos hδ_pos)
      rw [← Real.sqrt_sq (show (0 : ℝ) ≤ Real.sqrt 2 / 100 by positivity)]
      exact Real.sqrt_le_sqrt hhq_le
    have hint : IntervalIntegrable (fun t => Real.sqrt (hQuad (yu t) (cvel yu t)))
        MeasureTheory.volume 0 1 := by
      have hd1 := ((contDiff_fst.comp hyu_s).of_le
        (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
      have hd2 := ((contDiff_snd.comp hyu_s).of_le
        (by exact_mod_cast le_top : (1 : WithTop ℕ∞) ≤ ∞)).continuous_deriv le_rfl
      unfold hQuad
      exact ((((contDiff_h11.continuous.comp hyu_s.continuous).mul (hd1.pow 2)).add
        (((continuous_const.mul (contDiff_h12.continuous.comp hyu_s.continuous)).mul hd1).mul
          hd2)).add
        ((contDiff_h22.continuous.comp hyu_s.continuous).mul (hd2.pow 2))).sqrt.intervalIntegrable
          0 1
    calc _ ≤ ∫ _ in (0 : ℝ)..1, (Real.sqrt 2 / 100) :=
          intervalIntegral.integral_mono_on zero_le_one hint intervalIntegrable_const hpt
      _ = Real.sqrt 2 / 100 := by simp
  -- First show `(y u).1^2 + (y u).2^2 < 9/16` for all `u ∈ [0, 1]`
  have hstay : ∀ u ∈ Set.Icc (0 : ℝ) 1, (y u).1 ^ 2 + (y u).2 ^ 2 < 9 / 16 := by
    by_contra hnot; push Not at hnot
    obtain ⟨ub, hub, hge⟩ := hnot
    have hfn_cont : Continuous (fun r => (y r).1 ^ 2 + (y r).2 ^ 2) :=
      ((continuous_fst.comp hy_s.continuous).pow 2).add
        ((continuous_snd.comp hy_s.continuous).pow 2)
    set bad : Set ℝ := {r ∈ Set.Icc (0 : ℝ) 1 | 9 / 16 ≤ (y r).1 ^ 2 + (y r).2 ^ 2}
    have hbad_cl : IsClosed bad := isClosed_Icc.inter (isClosed_Ici.preimage hfn_cont)
    have hbdd : BddBelow bad := ⟨0, fun r hr => hr.1.1⟩
    set u₀ := sInf bad
    have hu₀ : u₀ ∈ bad := hbad_cl.csInf_mem ⟨ub, hub, hge⟩ hbdd
    have hin : ∀ τ ∈ Set.Icc (0 : ℝ) u₀, (y τ).1 ^ 2 + (y τ).2 ^ 2 ≤ 9 / 16 := by
      intro τ hτ
      rcases lt_or_eq_of_le hτ.2 with hlt | rfl
      · by_contra hgt; push Not at hgt
        exact not_lt.2 (csInf_le hbdd ⟨⟨hτ.1, le_trans hτ.2 hu₀.1.2⟩, le_of_lt hgt⟩) hlt
      · have heq : (y u₀).1 ^ 2 + (y u₀).2 ^ 2 = 9 / 16 := by
          rcases lt_or_eq_of_le hu₀.2 with hgt | heq
          · exfalso
            have h0lt : (y 0).1 ^ 2 + (y 0).2 ^ 2 < 9 / 16 := by
              rw [hy0]; nlinarith [hwR.1, hwR.2]
            have hu0p : 0 < u₀ := by
              rcases eq_or_lt_of_le hu₀.1.1 with h0 | hp
              · rw [← h0] at hgt; linarith
              · exact hp
            obtain ⟨r, hr, hrv⟩ := intermediate_value_Icc (le_of_lt hu0p) hfn_cont.continuousOn
              ⟨le_of_lt h0lt, le_of_lt hgt⟩
            have hrl : r < u₀ := lt_of_le_of_ne hr.2 (fun h => by rw [h] at hrv; linarith)
            exact not_lt.2 (csInf_le hbdd ⟨⟨hr.1, le_trans hr.2 hu₀.1.2⟩, le_of_eq hrv.symm⟩) hrl
          · exact heq.symm
        exact le_of_eq heq
    have hhi : (∫ t in (0 : ℝ)..1,
        Real.sqrt (hQuad (y (u₀ * t)) (cvel (fun r => y (u₀ * r)) t))) ≤ Real.sqrt 2 / 100 :=
      hlen_sub u₀ hu₀.1 hin
    have hlo : (2 / 5 : ℝ) ≤ (∫ t in (0 : ℝ)..1,
        Real.sqrt (hQuad (y (u₀ * t)) (cvel (fun r => y (u₀ * r)) t))) :=
      outer_curve_length_lower
        ((hy_s.comp (contDiff_const.mul contDiff_id)).of_le one_le_smooth)
        (by simpa using hy0) (by simpa using hu₀.2)
    have hs2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith
  intro u hu
  refine ⟨?_, ?_⟩
  · have hlt := hstay u hu
    dsimp [y] at hlt
    rw [div_pow, div_pow, ← add_div, div_lt_iff₀ (sq_pos_of_pos hδ_pos)] at hlt
    linarith [hlt, show ((3 / 4 : ℝ) * δ) ^ 2 = 9 / 16 * δ ^ 2 by ring]
  · intro hcenter
    have hhi : (∫ t in (0 : ℝ)..1,
        Real.sqrt (hQuad (y (u * t)) (cvel (fun r => y (u * r)) t))) ≤ Real.sqrt 2 / 100 :=
      hlen_sub u hu (fun τ hτ => le_of_lt (hstay τ ⟨hτ.1, le_trans hτ.2 hu.2⟩))
    have hlo : (1 / 10 : ℝ) ≤ (∫ t in (0 : ℝ)..1,
        Real.sqrt (hQuad (y (u * t)) (cvel (fun r => y (u * r)) t))) :=
      bulb_curve_length_lower
        ((hy_s.comp (contDiff_const.mul contDiff_id)).of_le one_le_smooth)
        (by simpa using hy0)
        (by dsimp [y]; rw [mul_one, hcenter]; simp)
    have hs2 : Real.sqrt 2 < 2 := by
      rw [← Real.sqrt_sq (by norm_num : (0 : ℝ) ≤ 2)]
      exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    linarith

private lemma flat_prefix_length_le (G : FlatMetric) {c : ℝ → ℝ × ℝ} (hc : ContDiff ℝ ∞ c)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    (∫ τ in (0 : ℝ)..1, Real.sqrt (fQuad G (c (t * τ)) (cvel (fun r => c (t * r)) τ))) ≤
      ∫ r in (0 : ℝ)..1, Real.sqrt (fQuad G (c r) (cvel c r)) := by
  let spd : ℝ → ℝ := fun r => Real.sqrt (fQuad G (c r) (cvel c r))
  have hcont : Continuous spd := by
    have hd1 := ((contDiff_fst.comp hc).of_le one_le_smooth).continuous_deriv le_rfl
    have hd2 := ((contDiff_snd.comp hc).of_le one_le_smooth).continuous_deriv le_rfl
    exact (((((G.smooth11.continuous.comp hc.continuous).mul hd1).mul hd1).add
      ((G.smooth12.continuous.comp hc.continuous).mul ((hd1.mul hd2).add (hd2.mul hd1)))).add
      (((G.smooth22.continuous.comp hc.continuous).mul hd2).mul hd2)).sqrt
  have hpt : ∀ τ : ℝ, Real.sqrt (fQuad G (c (t * τ)) (cvel (fun r => c (t * r)) τ)) =
      t * spd (t * τ) := by
    intro τ
    have h1 := ((contDiff_fst.comp hc).differentiable smooth_ne_zero (t * τ)).hasDerivAt.comp
      τ (((hasDerivAt_id τ).const_mul t).congr_deriv (mul_one t))
    have h2 := ((contDiff_snd.comp hc).differentiable smooth_ne_zero (t * τ)).hasDerivAt.comp
      τ (((hasDerivAt_id τ).const_mul t).congr_deriv (mul_one t))
    have hcv : cvel (fun r => c (t * r)) τ = t • cvel c (t * τ) :=
      Prod.ext (h1.deriv.trans (mul_comm _ _)) (h2.deriv.trans (mul_comm _ _))
    rw [hcv, show fQuad G (c (t * τ)) (t • cvel c (t * τ)) =
        t ^ 2 * fQuad G (c (t * τ)) (cvel c (t * τ)) by
      rw [fQuad_eq, fQuad_eq]; simp only [Prod.smul_fst, Prod.smul_snd, smul_eq_mul]; ring,
      Real.sqrt_mul (sq_nonneg t), Real.sqrt_sq ht.1]
  have hlhs : (∫ τ in (0 : ℝ)..1, Real.sqrt (fQuad G (c (t * τ)) (cvel (fun r => c (t * r)) τ))) =
      ∫ r in (0 : ℝ)..t, spd r := by
    rw [intervalIntegral.integral_congr (fun τ _ => hpt τ), intervalIntegral.integral_const_mul]
    rcases eq_or_lt_of_le ht.1 with rfl | htp
    · simp
    · rw [intervalIntegral.integral_comp_mul_left spd (ne_of_gt htp), smul_eq_mul,
        ← mul_assoc, mul_inv_cancel₀ (ne_of_gt htp), one_mul, mul_zero, mul_one]
  rw [hlhs]
  have hsp := (intervalIntegral.integral_add_adjacent_intervals
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) 0 t)
    (hcont.intervalIntegrable (μ := MeasureTheory.volume) t 1)).symm
  have htail : 0 ≤ ∫ r in t..1, spd r :=
    intervalIntegral.integral_nonneg ht.2 (fun _ _ => Real.sqrt_nonneg _)
  change (∫ r in (0 : ℝ)..t, spd r) ≤ ∫ r in (0 : ℝ)..1, spd r
  linarith

private lemma curve_prefix_mem_metricBall (G : FlatMetric) {g : TensorField2 IN N1}
    (hg_cov : ∀ x u v : ℝ × ℝ, g (covN x) (toTanN u) (toTanN v) = fBilin G x u v)
    {x₀ : ℝ × ℝ} {rs : ℝ} (hrs_pos : 0 < rs) {γ : ℝ → N1}
    (hγ : ContMDiff 𝓘(ℝ) IN ∞ γ) (hγ0 : γ 0 = covN x₀) (hγlen : curveLength IN g γ < rs)
    {t : ℝ} (ht : t ∈ Set.Icc (0 : ℝ) 1) :
    γ t ∈ metricBall IN g (covN x₀) rs := by
  obtain ⟨c, hc_s, _, hc_cov, _⟩ := lift_curve_N1 hγ x₀ hγ0.symm
  have hγ_eq : γ = covN ∘ c := funext fun r => (hc_cov r).symm
  set ct : ℝ → ℝ × ℝ := fun τ => c (t * τ)
  have hct_s : ContDiff ℝ ∞ ct := hc_s.comp (contDiff_const.mul contDiff_id)
  have hγt_s : ContMDiff 𝓘(ℝ) IN ∞ (covN ∘ ct) :=
    contMDiff_covN.comp (contMDiff_iff_contDiff.2 hct_s)
  have hle : curveLength IN g (covN ∘ ct) ≤ curveLength IN g γ := by
    rw [curveLength_covN G hg_cov hct_s, hγ_eq, curveLength_covN G hg_cov hc_s]
    exact flat_prefix_length_le G hc_s ht
  have h0 : (covN ∘ ct) 0 = covN x₀ := by dsimp [ct]; rw [mul_zero, hc_cov 0, hγ0]
  have h1 : (covN ∘ ct) 1 = γ t := by dsimp [ct]; rw [mul_one, hc_cov t]
  change riemDist IN g (covN x₀) (γ t) < ENNReal.ofReal rs
  exact lt_of_le_of_lt (iInf_le _ ⟨covN ∘ ct, hγt_s, h0, h1⟩)
    ((ENNReal.ofReal_lt_ofReal_iff hrs_pos).2 (lt_of_le_of_lt hle hγlen))

private lemma covN_curve_length_eq (G : FlatMetric) {g : TensorField2 IN N1}
    (hg_cov : ∀ x u v : ℝ × ℝ, g (covN x) (toTanN u) (toTanN v) = fBilin G x u v)
    {x₀ : ℝ × ℝ} {rs : ℝ} {ES : ℝ × ℝ → ℝ × ℝ}
    (hES_s : ContDiffOn ℝ ∞ ES {v | fQuad G x₀ v < rs ^ 2})
    {ξ : ℝ → ℝ × ℝ} (hξ_s : ContDiffOn ℝ 1 ξ (Set.Icc 0 1))
    (hξ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, fQuad G x₀ (ξ t) < rs ^ 2)
    {γ : ℝ → N1} (hγ : ContMDiff 𝓘(ℝ) IN ∞ γ) (hγ0 : γ 0 = covN x₀)
    (hcov_Eξ : ∀ t ∈ Set.Icc (0 : ℝ) 1, covN (ES (ξ t)) = γ t) :
    (∫ t in (0 : ℝ)..1, Real.sqrt (fQuad G (ES (ξ t)) (cvel (fun τ => ES (ξ τ)) t))) =
      curveLength IN g γ := by
  obtain ⟨cγ, hcγ_s, _, hcγ_cov, _⟩ := lift_curve_N1 hγ x₀ hγ0.symm
  have hγ_eq : γ = covN ∘ cγ := funext fun r => (hcγ_cov r).symm
  rw [hγ_eq, curveLength_covN G hg_cov hcγ_s]
  have hUop : IsOpen {v | fQuad G x₀ v < rs ^ 2} :=
    isOpen_lt (continuous_fQuad_snd G x₀) continuous_const
  refine intervalIntegral.integral_congr_ae ?_
  have hn1 : ∀ᵐ t ∂MeasureTheory.volume, t ≠ (1 : ℝ) :=
    MeasureTheory.mem_ae_iff.2 (by simp [Set.compl_def])
  filter_upwards [hn1] with t ht1 ht
  rw [Set.uIoc_of_le zero_le_one] at ht
  have hioo : t ∈ Set.Ioo (0 : ℝ) 1 := ⟨ht.1, lt_of_le_of_ne ht.2 ht1⟩
  have ht' : t ∈ Set.Icc (0 : ℝ) 1 := ⟨le_of_lt hioo.1, le_of_lt hioo.2⟩
  set β : ℝ → ℝ × ℝ := fun τ => ES (ξ τ)
  have hEd : DifferentiableAt ℝ β t :=
    (((hES_s.contDiffAt (hUop.mem_nhds (hξ_mem t ht'))).differentiableAt smooth_ne_zero
      ).hasFDerivAt.comp_hasDerivWithinAt t
      (hξ_s.differentiableOn one_ne_zero t ht').hasDerivWithinAt).hasDerivAt
      (Icc_mem_nhds hioo.1 hioo.2) |>.differentiableAt
  have hcov_t : covN (β t) = covN (cγ t) := (hcov_Eξ t ht').trans (hcγ_cov t).symm
  obtain ⟨k, hk⟩ := (coe_eq_iff (β t).1 (cγ t).1).1 (congrArg TotalSpace.proj hcov_t)
  have hβ_ca : ContinuousAt β t := hEd.continuousAt
  have hc_ca : ContinuousAt cγ t := hcγ_s.continuous.continuousAt
  have hdiff_ca : ContinuousAt (fun τ => (β τ).1 - (cγ τ).1) t :=
    (continuous_fst.continuousAt.comp hβ_ca).sub (continuous_fst.continuousAt.comp hc_ca)
  have hev_shift : β =ᶠ[nhds t] fun τ => cγ τ + ((k : ℝ) * 4, 0) := by
    filter_upwards [Icc_mem_nhds hioo.1 hioo.2, hdiff_ca.preimage_mem_nhds
      (Metric.ball_mem_nhds ((β t).1 - (cγ t).1) zero_lt_one)] with τ hτ hnear
    have hcτ : covN (β τ) = covN (cγ τ) := (hcov_Eξ τ hτ).trans (hcγ_cov τ).symm
    obtain ⟨l, hl⟩ := (coe_eq_iff (β τ).1 (cγ τ).1).1 (congrArg TotalSpace.proj hcτ)
    have hn : |((β τ).1 - (cγ τ).1) - ((β t).1 - (cγ t).1)| < 1 := by
      rwa [Set.mem_preimage, Metric.mem_ball, Real.dist_eq] at hnear
    rw [abs_lt] at hn
    have hlk : l = k := by
      have a : (-1 : ℤ) < l - k :=
        by exact_mod_cast (show (-1 : ℝ) < ((l - k : ℤ) : ℝ) by push_cast; linarith)
      have b : l - k < 1 :=
        by exact_mod_cast (show ((l - k : ℤ) : ℝ) < 1 by push_cast; linarith)
      omega
    rw [hlk] at hl
    have h2 : (β τ).2 = (cγ τ).2 := by
      have := congrArg fibCoord hcτ; rwa [fibCoord_covN, fibCoord_covN] at this
    ext <;> dsimp <;> linarith
  have hvel_eq : cvel β t = cvel cγ t := Prod.ext
    (((Filter.EventuallyEq.fun_comp hev_shift Prod.fst).deriv_eq).trans (by
      change deriv (fun τ => (cγ τ).1 + (k : ℝ) * 4) t = deriv (fun τ => (cγ τ).1) t
      exact deriv_add_const _))
    (((Filter.EventuallyEq.fun_comp hev_shift Prod.snd).deriv_eq).trans (by
      change deriv (fun τ => (cγ τ).2 + 0) t = deriv (fun τ => (cγ τ).2) t
      simp))
  congr 1; rw [hvel_eq]
  change fBilin G (β t) (cvel cγ t) (cvel cγ t) = fBilin G (cγ t) (cvel cγ t) (cvel cγ t)
  rw [← hg_cov (β t) (cvel cγ t) (cvel cγ t), ← hg_cov (cγ t) (cvel cγ t) (cvel cγ t)]
  exact congrArg (fun z : N1 => g z (toTanN (cvel cγ t)) (toTanN (cvel cγ t))) hcov_t

private lemma normal_ball_zero_eq (G : FlatMetric) {x₀ : ℝ × ℝ} {rs : ℝ} (hrs_pos : 0 < rs)
    {ES : ℝ × ℝ → ℝ × ℝ} {expS : E1 × D1 → N1}
    (hES_cov : ∀ v, fQuad G x₀ v < rs ^ 2 → covN (ES v) = expS (toTanN v))
    (hES_geo : ∀ v, fQuad G x₀ v < rs ^ 2 → ∃ c : ℝ → ℝ × ℝ,
      SatisfiesEL G c ∧ c 0 = x₀ ∧ cvel c 0 = v ∧ c 1 = ES v) :
    expS 0 = covN x₀ := by
  have h0fq : fQuad G x₀ (0, 0) < rs ^ 2 := by rw [fQuad_eq]; simp [sq_pos_of_pos hrs_pos]
  obtain ⟨cz, hcz, hcz0, hczv, hcz1⟩ := hES_geo (0, 0) h0fq
  have hcst : SatisfiesEL G (fun _ => x₀) := ⟨contDiff_const, fun _ _ => by
    have hv0 : cvel (fun _ => x₀) = fun _ => (0, 0) := by ext <;> simp [cvel]
    have hm1 : mom1 G (fun _ => x₀) = fun _ => 0 := by ext; simp [mom1, hv0]
    have hm2 : mom2 G (fun _ => x₀) = fun _ => 0 := by ext; simp [mom2, hv0]
    rw [hm1, hm2, hv0]; simp [qforce1, qforce2]⟩
  have heq1 : cz 1 = x₀ := (satisfiesEL_unique G hcz hcst hcz0
    (by rw [hczv]; ext <;> simp [cvel]) 1 ⟨zero_le_one, le_rfl⟩).1
  have hcov0 := hES_cov (0, 0) h0fq
  rw [← hcz1, heq1, show toTanN (0, 0) = (0 : E1 × D1) from toTanN.map_zero] at hcov0
  exact hcov0.symm

private lemma exists_short_waist_geo (G : FlatMetric) {g : TensorField2 IN N1}
    (hg_cov : ∀ x u v : ℝ × ℝ, g (covN x) (toTanN u) (toTanN v) = fBilin G x u v)
    {r₀ δ cp : ℝ} (hr₀_pos : 0 < r₀) (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2)
    (hk_small : (1 / 50 : ℝ) * δ < r₀)
    (hnormal : ∀ z : N1, ∃ rz : ℝ, r₀ < rz ∧ IsNormalGeodesicBall IN g z rz)
    (hdist_PQ : ∀ s : ℝ,
      riemDist IN g (covN (waistP δ cp s)) (covN (waistQ δ cp s)) <
        ENNReal.ofReal ((1 / 100) * δ))
    (hgeo_confined : ∀ (s : ℝ) (c : ℝ → ℝ × ℝ), SatisfiesEL G c → c 0 = waistP δ cp s →
      fQuad G (waistP δ cp s) (cvel c 0) ≤ ((1 / 100) * δ) ^ 2 →
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (c u).1 ^ 2 + ((c u).2 - cp) ^ 2 < ((3 / 4) * δ) ^ 2 ∧ c u ≠ (0, cp))
    (s : ℝ) :
    ∃ (rs : ℝ) (expS : E1 × D1 → N1) (v : ℝ × ℝ) (c : ℝ → ℝ × ℝ),
      r₀ < rs ∧
      Set.InjOn expS (tangentBall IN g (covN (waistP δ cp s)) rs) ∧
      (∀ u : ℝ × ℝ, fQuad G (waistP δ cp s) u < rs ^ 2 → ∃ cu : ℝ → ℝ × ℝ,
        SatisfiesEL G cu ∧ cu 0 = waistP δ cp s ∧ cvel cu 0 = u ∧
          expS (toTanN u) = covN (cu 1)) ∧
      fQuad G (waistP δ cp s) v ≤ ((1 / 100) * δ) ^ 2 ∧
      SatisfiesEL G c ∧ c 0 = waistP δ cp s ∧ cvel c 0 = v ∧ c 1 = waistQ δ cp s ∧
      expS (toTanN v) = covN (waistQ δ cp s) := by
  have hwR := waistR_bounds
  let P := waistP δ cp
  let Q := waistQ δ cp
  obtain ⟨rs, hrs, expS, logS, hgeoS, hexpS_s, hlogS_s, hbijS, hleftS, hrightS⟩ :=
    hnormal (covN (P s))
  have hrs_pos : 0 < rs := lt_trans hr₀_pos hrs
  obtain ⟨ES, hES_s, hES_cov, hES_geo⟩ := lift_expMap G hg_cov (P s) hrs_pos hexpS_s hgeoS
  have hQ_mb : covN (Q s) ∈ metricBall IN g (covN (P s)) rs := by
    change riemDist IN g (covN (P s)) (covN (Q s)) < ENNReal.ofReal rs
    exact lt_trans (hdist_PQ s) (ENNReal.ofReal_lt_ofReal_iff hrs_pos |>.2 (by linarith))
  set w := logS (covN (Q s))
  have hw_tb : w ∈ tangentBall IN g (covN (P s)) rs := by
    obtain ⟨w', hw', hw'_eq⟩ := hbijS.surjOn hQ_mb
    have : w = w' := by dsimp [w]; rw [← hw'_eq, hleftS w' hw']
    rwa [this]
  set v := fromTanN w
  have htv : toTanN v = w := toTanN_fromTanN w
  have hv_lt : fQuad G (P s) v < rs ^ 2 := by
    have : g (covN (P s)) (toTanN v) (toTanN v) < rs ^ 2 := by rw [htv]; exact hw_tb
    rwa [hg_cov] at this
  -- Use `flat_gauss_length_lower` to prove `√(fQuad G (P s) v) ≤ (1 / 100) * δ`!
  have hv_le : Real.sqrt (fQuad G (P s) v) ≤ (1 / 100) * δ := by
    have hle_len : ∀ γ : ℝ → N1, ContMDiff 𝓘(ℝ) IN ∞ γ →
        γ 0 = covN (P s) → γ 1 = covN (Q s) → curveLength IN g γ < rs →
        Real.sqrt (fQuad G (P s) v) ≤ curveLength IN g γ := by
      intro γ hγ hγ0 hγ1 hγlen
      have hγ_mb : ∀ t ∈ Set.Icc (0 : ℝ) 1, γ t ∈ metricBall IN g (covN (P s)) rs :=
        fun t ht => curve_prefix_mem_metricBall G hg_cov hrs_pos hγ hγ0 hγlen ht
      set ξ : ℝ → ℝ × ℝ := fun t => fromTanN (logS (γ t))
      have hξ_s : ContDiffOn ℝ 1 ξ (Set.Icc 0 1) := by
        have hm : ContMDiffOn 𝓘(ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ ξ (Set.Icc 0 1) :=
          fromTanN.contDiff.contMDiff.comp_contMDiffOn
            (hlogS_s.comp hγ.contMDiffOn hγ_mb)
        exact (contMDiffOn_iff_contDiffOn.1 hm).of_le one_le_smooth
      have hξ_mem : ∀ t ∈ Set.Icc (0 : ℝ) 1, fQuad G (P s) (ξ t) < rs ^ 2 := by
        intro t ht
        obtain ⟨wt, hwt, hwt_eq⟩ := hbijS.surjOn (hγ_mb t ht)
        have hlogt : logS (γ t) = wt := by rw [← hwt_eq, hleftS wt hwt]
        have htw : toTanN (ξ t) = wt := by dsimp [ξ]; rw [hlogt]; exact toTanN_fromTanN wt
        have hlt_g : g (covN (P s)) (toTanN (ξ t)) (toTanN (ξ t)) < rs ^ 2 := by
          rw [htw]; exact hwt
        rwa [hg_cov] at hlt_g
      have hξ0 : ξ 0 = (0, 0) := by
        have h0tb : (0 : TangentSpace IN (covN (P s))) ∈ tangentBall IN g (covN (P s)) rs := by
          change g (covN (P s)) 0 0 < rs ^ 2; simp [sq_pos_of_pos hrs_pos]
        have hexp0 : expS 0 = covN (P s) := normal_ball_zero_eq G hrs_pos hES_cov hES_geo
        have hl0 : logS (expS 0) = 0 := hleftS 0 h0tb
        dsimp [ξ]; rw [hγ0, ← hexp0, hl0]; exact fromTanN.map_zero
      have hξ1 : ξ 1 = v := by dsimp [ξ, v, w]; rw [hγ1]
      have hgauss := flat_gauss_length_lower G (P s) hrs_pos hES_s hES_geo hξ_s hξ_mem hξ0
      rw [hξ1] at hgauss
      have hcov_Eξ : ∀ t ∈ Set.Icc (0 : ℝ) 1, covN (ES (ξ t)) = γ t := fun t ht => by
        rw [hES_cov (ξ t) (hξ_mem t ht), show toTanN (ξ t) = logS (γ t) from toTanN_fromTanN _,
          hrightS _ (hγ_mb t ht)]
      rwa [covN_curve_length_eq G hg_cov hES_s hξ_s hξ_mem hγ hγ0 hcov_Eξ] at hgauss
    -- Take `γ` from `riemDist IN g (covN (P s)) (covN (Q s)) < ENNReal.ofReal ((1/100)*δ)`!
    obtain ⟨⟨γ, hγ_s, hγ0, hγ1⟩, hγ_lt⟩ := iInf_lt_iff.1 (hdist_PQ s)
    have hlen_lt : curveLength IN g γ < (1 / 100) * δ :=
      (ENNReal.ofReal_lt_ofReal_iff (by positivity)).1 hγ_lt
    exact le_trans (hle_len γ hγ_s hγ0 hγ1 (by linarith)) (le_of_lt hlen_lt)
  have hv_sq : fQuad G (P s) v ≤ ((1 / 100) * δ) ^ 2 := by
    have := mul_self_le_mul_self (Real.sqrt_nonneg _) hv_le
    rwa [← sq, ← sq, Real.sq_sqrt (fQuad_nonneg G _ _)] at this
  obtain ⟨c, hc, hc0, hcv, hc1⟩ := hES_geo v hv_lt
  have hexp_v : expS (toTanN v) = covN (Q s) := by
    rw [htv]; exact hrightS _ hQ_mb
  have hcov1 : covN (c 1) = covN (Q s) := by
    rw [hc1, hES_cov v hv_lt, hexp_v]
  have hc1_conf := (hgeo_confined s c hc hc0 (by rwa [hcv]) 1 ⟨zero_le_one, le_rfl⟩).1
  have hc1_abs : |(c 1).1| < 2 := by
    have : (c 1).1 ^ 2 < ((3 / 4) * δ) ^ 2 := by linarith [sq_nonneg ((c 1).2 - cp)]
    have habs : |(c 1).1| < (3 / 4) * δ := by
      rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (show (0 : ℝ) ≤ (3 / 4) * δ by positivity)]
      exact Real.sqrt_lt_sqrt (sq_nonneg _) this
    linarith
  have hQ_abs : |(Q s).1| < 2 := by
    change |-(δ * waistR * Real.cos s)| < 2
    rw [abs_neg, abs_mul, abs_of_pos (mul_pos hδ_pos hwR.1)]
    have hdw : δ * waistR < 3 / 8 := by
      calc δ * waistR ≤ (1 / 2) * waistR :=
            mul_le_mul_of_nonneg_right hδ_half (le_of_lt hwR.1)
        _ < (1 / 2) * (3 / 4) := mul_lt_mul_of_pos_left hwR.2 (by norm_num)
        _ = 3 / 8 := by norm_num
    calc δ * waistR * |Real.cos s|
        ≤ δ * waistR * 1 :=
          mul_le_mul_of_nonneg_left (Real.abs_cos_le_one s) (le_of_lt (mul_pos hδ_pos hwR.1))
      _ < 2 := by linarith
  have hc1_eq : c 1 = Q s := covN_inj_local hcov1 hc1_abs hQ_abs
  refine ⟨rs, expS, v, c, hrs, hbijS.injOn, fun u hu => ?_, hv_sq, hc, hc0, hcv, hc1_eq, hexp_v⟩
  obtain ⟨cu, h1, h2, h3, h4⟩ := hES_geo u hu
  exact ⟨cu, h1, h2, h3, by rw [← hES_cov u hu, h4]⟩

private lemma short_geo_joint_cont (G : FlatMetric) {g : TensorField2 IN N1}
    (hg_cov : ∀ x u v : ℝ × ℝ, g (covN x) (toTanN u) (toTanN v) = fBilin G x u v)
    {Mh r₀ δ cp : ℝ} (hMh_ge : 2 ≤ Mh) (hr₀_pos : 0 < r₀)
    (hδ_pos : 0 < δ) (hδ_half : δ ≤ 1 / 2) (hk_small : (1 / 50 : ℝ) * δ < r₀)
    (hG_global_lo : ∀ x u : ℝ × ℝ, (2 * Mh)⁻¹ * (u.1 ^ 2 + u.2 ^ 2) ≤ fQuad G x u)
    (hgeo_confined : ∀ (s : ℝ) (c : ℝ → ℝ × ℝ), SatisfiesEL G c → c 0 = waistP δ cp s →
      fQuad G (waistP δ cp s) (cvel c 0) ≤ ((1 / 100) * δ) ^ 2 →
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (c u).1 ^ 2 + ((c u).2 - cp) ^ 2 < ((3 / 4) * δ) ^ 2 ∧ c u ≠ (0, cp))
    {rsF : ℝ → ℝ} {expF : ℝ → E1 × D1 → N1} {vF : ℝ → ℝ × ℝ} {cF : ℝ → ℝ → ℝ × ℝ}
    (hspec : ∀ s : ℝ,
      r₀ < rsF s ∧
      Set.InjOn (expF s) (tangentBall IN g (covN (waistP δ cp s)) (rsF s)) ∧
      (∀ u : ℝ × ℝ, fQuad G (waistP δ cp s) u < rsF s ^ 2 → ∃ cu : ℝ → ℝ × ℝ,
        SatisfiesEL G cu ∧ cu 0 = waistP δ cp s ∧ cvel cu 0 = u ∧
          expF s (toTanN u) = covN (cu 1)) ∧
      fQuad G (waistP δ cp s) (vF s) ≤ ((1 / 100) * δ) ^ 2 ∧
      SatisfiesEL G (cF s) ∧ cF s 0 = waistP δ cp s ∧ cvel (cF s) 0 = vF s ∧
      cF s 1 = waistQ δ cp s ∧ expF s (toTanN (vF s)) = covN (waistQ δ cp s)) :
    ContinuousOn (fun p : ℝ × ℝ => cF p.1 p.2) (Set.Icc 0 π ×ˢ Set.Icc 0 1) := by
  let P := waistP δ cp
  let Q := waistQ δ cp
  set R₀ : ℝ := |cp| + 2 + Real.sqrt (2 * Mh) * δ
  have hphase_le : ∀ (s : ℝ) (t : ℝ), t ∈ Set.Icc (0 : ℝ) 1 →
      (cF s t, cvel (cF s) t) ∈ Metric.closedBall (0 : (ℝ × ℝ) × (ℝ × ℝ)) R₀ := by
    intro s t ht
    obtain ⟨_, _, _, hv_sq, hc, hc0, hcv, _, _⟩ := hspec s
    have hconf := (hgeo_confined s (cF s) hc hc0 (by rwa [hcv]) t ht).1
    have hspd : fQuad G (cF s t) (cvel (cF s) t) ≤ ((1 / 100) * δ) ^ 2 := by
      rw [satisfiesEL_const_speed G hc ht, hc0, hcv]; exact hv_sq
    have hv_norm : (cvel (cF s) t).1 ^ 2 + (cvel (cF s) t).2 ^ 2 ≤
        (Real.sqrt (2 * Mh) * δ) ^ 2 := by
      have hlo := hG_global_lo (cF s t) (cvel (cF s) t)
      have hMp : 0 < 2 * Mh := by linarith
      rw [mul_pow, Real.sq_sqrt (le_of_lt hMp)]
      have : (cvel (cF s) t).1 ^ 2 + (cvel (cF s) t).2 ^ 2 ≤ 2 * Mh * ((1 / 100) * δ) ^ 2 :=
        (inv_mul_le_iff₀ hMp).1 (le_trans hlo hspd)
      nlinarith [sq_nonneg δ]
    have hc_norm : ‖cF s t‖ ≤ |cp| + 2 := by
      rw [Prod.norm_def, max_le_iff]
      simp only [Real.norm_eq_abs]
      have h1 : |(cF s t).1| ≤ 1 := by nlinarith [sq_abs (cF s t).1, sq_nonneg ((cF s t).2 - cp), hδ_half]
      have h2 : |(cF s t).2 - cp| ≤ 1 := by nlinarith [sq_abs ((cF s t).2 - cp), sq_nonneg (cF s t).1, hδ_half]
      have h3 : |(cF s t).2| ≤ |cp| + 1 := by
        calc |(cF s t).2| = |((cF s t).2 - cp) + cp| := by ring_nf
          _ ≤ |(cF s t).2 - cp| + |cp| := abs_add_le _ _
          _ ≤ |cp| + 1 := by linarith
      exact ⟨by linarith [abs_nonneg cp], by linarith⟩
    have hvn : ‖cvel (cF s) t‖ ≤ Real.sqrt (2 * Mh) * δ := by
      have hnn : 0 ≤ Real.sqrt (2 * Mh) * δ := by positivity
      rw [Prod.norm_def, max_le_iff]; simp only [Real.norm_eq_abs]
      refine ⟨?_, ?_⟩
      · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (cvel (cF s) t).2])
      · rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq hnn]
        exact Real.sqrt_le_sqrt (by nlinarith [sq_nonneg (cvel (cF s) t).1])
    rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff]
    dsimp [R₀]
    exact ⟨by linarith [show 0 ≤ Real.sqrt (2 * Mh) * δ by positivity],
      by linarith [abs_nonneg cp]⟩
  obtain ⟨K, hK, hgr⟩ := satisfiesEL_gronwall G R₀ (by dsimp [R₀]; positivity)
  have hP_cont : Continuous P :=
    (continuous_const.mul Real.continuous_cos).prodMk
      (continuous_const.add (continuous_const.mul Real.continuous_sin))
  have hQ_cont : Continuous Q :=
    (continuous_const.mul Real.continuous_cos).neg.prodMk
      (continuous_const.sub (continuous_const.mul Real.continuous_sin))
  -- Continuity of `vF : ℝ → ℝ × ℝ` by sequential compactness + Gronwall + injectivity of `expF`!
  have hvF_cont : Continuous vF := by
    rw [continuous_iff_continuousAt]; intro s₀
    by_contra hnot
    rw [Metric.continuousAt_iff] at hnot; push Not at hnot
    obtain ⟨ε, hε, hbad⟩ := hnot
    have hseq : ∀ m : ℕ, ∃ sm : ℝ, dist sm s₀ < 1 / ((m : ℝ) + 1) ∧ ε ≤ dist (vF sm) (vF s₀) :=
      fun m => hbad (1 / ((m : ℝ) + 1)) (by positivity)
    choose sm hsm_d hsm_far using hseq
    have hsm_tend : Filter.Tendsto sm Filter.atTop (nhds s₀) := by
      rw [Metric.tendsto_atTop]
      intro η hη
      obtain ⟨M, hM⟩ := exists_nat_gt (1 / η)
      refine ⟨M, fun m hm => lt_trans (hsm_d m) ?_⟩
      rw [div_lt_iff₀ (by positivity)]
      have h1 : 1 < (M : ℝ) * η := (div_lt_iff₀ hη).1 hM
      have h2 : (M : ℝ) ≤ m := by exact_mod_cast hm
      nlinarith
    have hvm_mem : ∀ m : ℕ, vF (sm m) ∈ Metric.closedBall (0 : ℝ × ℝ) R₀ := by
      intro m
      have hp := hphase_le (sm m) 0 ⟨le_rfl, zero_le_one⟩
      rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff,
        (hspec (sm m)).2.2.2.2.2.2.1] at hp
      rw [Metric.mem_closedBall, dist_zero_right]; exact hp.2
    obtain ⟨vStar, _, φ, hφ_mono, hφ_tend⟩ :=
      (isCompact_closedBall (0 : ℝ × ℝ) R₀).tendsto_subseq hvm_mem
    have hsmφ : Filter.Tendsto (sm ∘ φ) Filter.atTop (nhds s₀) :=
      hsm_tend.comp hφ_mono.tendsto_atTop
    -- `fQuad G (P s₀) vStar ≤ ((1/100)*δ)^2 < (rsF s₀)^2`
    have hfq_cont : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => fQuad G p.1 p.2) := by
      have hx : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.1) := continuous_fst
      have hv1 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.1) :=
        continuous_fst.comp continuous_snd
      have hv2 : Continuous (fun p : (ℝ × ℝ) × (ℝ × ℝ) => p.2.2) :=
        continuous_snd.comp continuous_snd
      exact ((((G.smooth11.continuous.comp hx).mul hv1).mul hv1).add
        ((G.smooth12.continuous.comp hx).mul ((hv1.mul hv2).add (hv2.mul hv1)))).add
        (((G.smooth22.continuous.comp hx).mul hv2).mul hv2)
    have hvStar_sq : fQuad G (P s₀) vStar ≤ ((1 / 100) * δ) ^ 2 :=
      le_of_tendsto (hfq_cont.continuousAt.tendsto.comp
        ((hP_cont.continuousAt.tendsto.comp hsmφ).prodMk_nhds hφ_tend))
        (Filter.Eventually.of_forall fun m => (hspec (sm (φ m))).2.2.2.1)
    obtain ⟨hrs0, hinj0, hgeo0, hv0_sq, _, _, _, _, hexp0⟩ := hspec s₀
    have hvStar_lt : fQuad G (P s₀) vStar < rsF s₀ ^ 2 := by
      have : (1 / 100) * δ < rsF s₀ := by linarith
      exact lt_of_le_of_lt hvStar_sq (pow_lt_pow_left₀ this (by positivity) (by norm_num))
    obtain ⟨cStar, hcStar, hcStar0, hcStarv, hexpStar⟩ := hgeo0 vStar hvStar_lt
    -- Bound phase space of `cStar` by `R₀` as well, then Gronwall gives `cF (sm (φ m)) 1 → cStar 1`!
    obtain ⟨ts, _, hts⟩ := isCompact_Icc.exists_isMaxOn ⟨0, le_rfl, zero_le_one⟩
      (continuous_norm.comp_continuousOn
        (fun t ht => (satisfiesEL_ode G hcStar ht).continuousAt.continuousWithinAt))
    set R₁ : ℝ := max R₀ ‖(cStar ts, cvel cStar ts)‖
    obtain ⟨K₁, _, hgr₁⟩ := satisfiesEL_gronwall G R₁
      (le_trans (by dsimp [R₀]; positivity) (le_max_left _ _))
    have hc1_tend : Filter.Tendsto (fun m => cF (sm (φ m)) 1) Filter.atTop (nhds (cStar 1)) := by
      rw [Metric.tendsto_atTop]; intro η hη
      have hinit_t : Filter.Tendsto
          (fun m => Real.exp K₁ * ‖(P (sm (φ m)), vF (sm (φ m))) - (P s₀, vStar)‖)
          Filter.atTop (nhds 0) := by
        simpa using (continuous_norm.continuousAt.tendsto.comp
          (((hP_cont.continuousAt.tendsto.comp hsmφ).prodMk_nhds hφ_tend).sub_const
            (P s₀, vStar))).const_mul (Real.exp K₁)
      obtain ⟨M, hM⟩ := (Metric.tendsto_atTop.1 hinit_t) η hη
      refine ⟨M, fun m hm => ?_⟩
      have hb := hgr₁ (cF (sm (φ m))) cStar (hspec (sm (φ m))).2.2.2.2.1 hcStar
        (fun t ht => ⟨Metric.closedBall_subset_closedBall (le_max_left _ _)
          (hphase_le (sm (φ m)) t ht),
          by rw [Metric.mem_closedBall, dist_zero_right]; exact le_trans (hts ht) (le_max_right _ _)⟩)
        1 ⟨zero_le_one, le_rfl⟩
      rw [mul_one, (hspec (sm (φ m))).2.2.2.2.2.1, (hspec (sm (φ m))).2.2.2.2.2.2.1,
        hcStar0, hcStarv] at hb
      have hd1 : dist (cF (sm (φ m)) 1) (cStar 1) ≤
          ‖(cF (sm (φ m)) 1, cvel (cF (sm (φ m))) 1) - (cStar 1, cvel cStar 1)‖ := by
        rw [dist_eq_norm, Prod.norm_def]; exact le_max_left _ _
      have hlt := hM m hm
      rw [Real.dist_eq, sub_zero, abs_of_nonneg (by positivity)] at hlt
      exact lt_of_le_of_lt (le_trans hd1 hb) hlt
    have hc1_Q : Filter.Tendsto (fun m => cF (sm (φ m)) 1) Filter.atTop (nhds (Q s₀)) := by
      have heq : (fun m => cF (sm (φ m)) 1) = fun m => Q (sm (φ m)) :=
        funext fun m => (hspec (sm (φ m))).2.2.2.2.2.2.2.1
      rw [heq]; exact hQ_cont.continuousAt.tendsto.comp hsmφ
    have hcStar1 : cStar 1 = Q s₀ := tendsto_nhds_unique hc1_tend hc1_Q
    rw [hcStar1] at hexpStar
    have hv0_lt : fQuad G (P s₀) (vF s₀) < rsF s₀ ^ 2 :=
      lt_of_le_of_lt hv0_sq (pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num))
    have htv_eq : toTanN vStar = toTanN (vF s₀) := hinj0
      (by change g _ _ _ < _; rwa [hg_cov])
      (by change g _ _ _ < _; rwa [hg_cov])
      (hexpStar.trans hexp0.symm)
    have hv_eq : vStar = vF s₀ := by
      simpa [fromTanN_toTanN] using congrArg fromTanN htv_eq
    have hfar : ε ≤ dist vStar (vF s₀) :=
      ge_of_tendsto' (hφ_tend.dist tendsto_const_nhds) (fun m => hsm_far (φ m))
    rw [hv_eq, dist_self] at hfar; linarith
  -- Joint continuity of `(s, u) ↦ cF s u` on `[0, π] × [0, 1]` by Gronwall + uniform speed!
  have hcF_cont : ContinuousOn (fun p : ℝ × ℝ => cF p.1 p.2)
      (Set.Icc 0 π ×ˢ Set.Icc 0 1) := by
    intro p₀ hp₀
    rw [Metric.continuousWithinAt_iff]; intro ε hε
    have hinit_c : Continuous (fun s => (P s, vF s)) := hP_cont.prodMk hvF_cont
    obtain ⟨δ₁, hδ₁, hδ₁_b⟩ := Metric.continuousAt_iff.1 (hinit_c.continuousAt (x := p₀.1))
      (ε / (2 * (Real.exp K + 1))) (by positivity)
    set δ₂ : ℝ := ε / (2 * (R₀ + 1))
    have hδ₂ : 0 < δ₂ := div_pos hε (by dsimp [R₀]; positivity)
    refine ⟨min δ₁ δ₂, lt_min hδ₁ hδ₂, fun p hp hdp => ?_⟩
    rw [Prod.dist_eq, max_lt_iff] at hdp
    have hd_s : dist (cF p.1 p.2) (cF p₀.1 p.2) < ε / 2 := by
      have hb := hgr (cF p.1) (cF p₀.1) (hspec p.1).2.2.2.2.1 (hspec p₀.1).2.2.2.2.1
        (fun t ht => ⟨hphase_le p.1 t ht, hphase_le p₀.1 t ht⟩) p.2 hp.2
      rw [(hspec p.1).2.2.2.2.2.1, (hspec p.1).2.2.2.2.2.2.1,
        (hspec p₀.1).2.2.2.2.2.1, (hspec p₀.1).2.2.2.2.2.2.1] at hb
      have hexp_le : Real.exp (K * p.2) ≤ Real.exp K :=
        Real.exp_le_exp.2 (mul_le_of_le_one_right hK hp.2.2)
      have hd1 : dist (cF p.1 p.2) (cF p₀.1 p.2) ≤
          ‖(cF p.1 p.2, cvel (cF p.1) p.2) - (cF p₀.1 p.2, cvel (cF p₀.1) p.2)‖ := by
        rw [dist_eq_norm, Prod.norm_def]; exact le_max_left _ _
      have hi : ‖(P p.1, vF p.1) - (P p₀.1, vF p₀.1)‖ < ε / (2 * (Real.exp K + 1)) := by
        simpa [dist_eq_norm] using hδ₁_b (lt_of_lt_of_le hdp.1 (min_le_left _ _))
      calc dist (cF p.1 p.2) (cF p₀.1 p.2)
          ≤ Real.exp K * ‖(P p.1, vF p.1) - (P p₀.1, vF p₀.1)‖ :=
            le_trans hd1 (le_trans hb (mul_le_mul_of_nonneg_right hexp_le (norm_nonneg _)))
        _ ≤ Real.exp K * (ε / (2 * (Real.exp K + 1))) :=
            mul_le_mul_of_nonneg_left (le_of_lt hi) (le_of_lt (Real.exp_pos K))
        _ < ε / 2 := by
            rw [mul_div_assoc', div_lt_iff₀ (by positivity)]
            nlinarith [Real.exp_pos K]
    have hd_u : dist (cF p₀.1 p.2) (cF p₀.1 p₀.2) < ε / 2 := by
      have hlip : ‖cF p₀.1 p.2 - cF p₀.1 p₀.2‖ ≤ R₀ * ‖p.2 - p₀.2‖ :=
        (convex_Icc (0 : ℝ) 1).norm_image_sub_le_of_norm_deriv_le
          (fun t _ => (hspec p₀.1).2.2.2.2.1.1.differentiable smooth_ne_zero t)
          (fun t ht => by
            have hc_p := (hspec p₀.1).2.2.2.2.1.1
            have hd : HasDerivAt (cF p₀.1) (cvel (cF p₀.1) t) t := hd_prod
              (((contDiff_fst.comp hc_p).differentiable smooth_ne_zero t).hasDerivAt)
              (((contDiff_snd.comp hc_p).differentiable smooth_ne_zero t).hasDerivAt)
            rw [hd.deriv]
            have hp' := hphase_le p₀.1 t ht
            rw [Metric.mem_closedBall, dist_zero_right, Prod.norm_def, max_le_iff] at hp'
            exact hp'.2) hp₀.2 hp.2
      have hdu : ‖p.2 - p₀.2‖ < δ₂ := by
        simpa [dist_eq_norm] using lt_of_lt_of_le hdp.2 (min_le_right _ _)
      have hR₀_nn : 0 ≤ R₀ := by dsimp [R₀]; positivity
      rw [dist_eq_norm]
      calc ‖cF p₀.1 p.2 - cF p₀.1 p₀.2‖ ≤ R₀ * δ₂ :=
            le_trans hlip (mul_le_mul_of_nonneg_left (le_of_lt hdu) hR₀_nn)
        _ < ε / 2 := by
            dsimp [δ₂]; rw [mul_div_assoc', div_lt_iff₀ (by positivity)]; nlinarith
    exact lt_of_le_of_lt (dist_triangle (cF p.1 p.2) (cF p₀.1 p.2) (cF p₀.1 p₀.2)) (by linarith)

  exact hcF_cont

private lemma g0_patch_quad (k : ℕ) {x : ℝ × ℝ} (u : ℝ × ℝ)
    (hx1 : |x.1| < 2) (hx2 : |x.2 - centerP k| < 3 / 2) :
    associatedMetric 1 M1 canOmega J0 0 (covN x) (toTanN u) (toTanN u) =
      hQuad (x.1 / scaleD k, (x.2 - centerP k) / scaleD k) u := by
  have hxr : x.1 ∈ Set.Ioo ((0 : ℝ) - 2) ((0 : ℝ) + 2) := by
    rw [abs_lt] at hx1; exact ⟨by linarith, by linarith⟩
  have hfib : fibCoord (covN x) = x.2 := fibCoord_covN x
  have hin : inPatch k (covN x) := ⟨⟨x.1, hxr, rfl⟩, by rwa [hfib]⟩
  have hres : rescaledPt k (covN x) = (x.1 / scaleD k, (x.2 - centerP k) / scaleD k) := by
    dsimp [rescaledPt]; rw [hfib]; congr 2
    change fromE1 (angleChart 0 (x.1 : M1)) = x.1
    rw [angleChart_apply 0 x.1 hxr, sub_zero, fromE1_toE1]
  change canOmega (covN x) (toTanN u) (J0 0 (covN x) (toTanN u)) = _
  rw [canOmega_apply (covN x) (toTanN u) (J0 0 (covN x) (toTanN u)),
    fromTanN_J0 0 (covN x) (toTanN u), fromTanN_toTanN]
  unfold aJ bJ dJ
  rw [patchField_on_patch k hin, patchField_on_patch k hin, patchField_on_patch k hin, hres]
  unfold hQuad; ring

private lemma g0_global_lower {Mh : ℝ}
    (hMh : ∀ y u : ℝ × ℝ,
      Mh⁻¹ * (u.1 ^ 2 + u.2 ^ 2) ≤ hQuad y u ∧ hQuad y u ≤ Mh * (u.1 ^ 2 + u.2 ^ 2))
    (x u : ℝ × ℝ) :
    Mh⁻¹ * (u.1 ^ 2 + u.2 ^ 2) ≤
      associatedMetric 1 M1 canOmega J0 0 (covN x) (toTanN u) (toTanN u) := by
  obtain ⟨y, ha, hb, hd⟩ := aJ_bJ_dJ_is_h (covN x)
  have heq : associatedMetric 1 M1 canOmega J0 0 (covN x) (toTanN u) (toTanN u) = hQuad y u := by
    change canOmega (covN x) (toTanN u) (J0 0 (covN x) (toTanN u)) = _
    rw [canOmega_apply (covN x) (toTanN u) (J0 0 (covN x) (toTanN u)),
      fromTanN_J0 0 (covN x) (toTanN u), fromTanN_toTanN, ha, hb, hd]; unfold hQuad; ring
  rw [heq]; exact (hMh y u).1

private lemma antipodal_geo_contradiction (G : FlatMetric) {g : TensorField2 IN N1}
    (hg_cov : ∀ x u v : ℝ × ℝ, g (covN x) (toTanN u) (toTanN v) = fBilin G x u v)
    {r₀ δ cp : ℝ} (hδ_pos : 0 < δ) (hk_small : (1 / 50 : ℝ) * δ < r₀)
    (hgeo_confined : ∀ (s : ℝ) (c : ℝ → ℝ × ℝ), SatisfiesEL G c → c 0 = waistP δ cp s →
      fQuad G (waistP δ cp s) (cvel c 0) ≤ ((1 / 100) * δ) ^ 2 →
      ∀ u ∈ Set.Icc (0 : ℝ) 1,
        (c u).1 ^ 2 + ((c u).2 - cp) ^ 2 < ((3 / 4) * δ) ^ 2 ∧ c u ≠ (0, cp))
    {rsF : ℝ → ℝ} {expF : ℝ → E1 × D1 → N1} {vF : ℝ → ℝ × ℝ} {cF : ℝ → ℝ → ℝ × ℝ}
    (hspec : ∀ s : ℝ,
      r₀ < rsF s ∧
      Set.InjOn (expF s) (tangentBall IN g (covN (waistP δ cp s)) (rsF s)) ∧
      (∀ u : ℝ × ℝ, fQuad G (waistP δ cp s) u < rsF s ^ 2 → ∃ cu : ℝ → ℝ × ℝ,
        SatisfiesEL G cu ∧ cu 0 = waistP δ cp s ∧ cvel cu 0 = u ∧
          expF s (toTanN u) = covN (cu 1)) ∧
      fQuad G (waistP δ cp s) (vF s) ≤ ((1 / 100) * δ) ^ 2 ∧
      SatisfiesEL G (cF s) ∧ cF s 0 = waistP δ cp s ∧ cvel (cF s) 0 = vF s ∧
      cF s 1 = waistQ δ cp s ∧ expF s (toTanN (vF s)) = covN (waistQ δ cp s))
    (hcF_cont : ContinuousOn (fun p : ℝ × ℝ => cF p.1 p.2) (Set.Icc 0 π ×ˢ Set.Icc 0 1)) :
    False := by
  let P := waistP δ cp
  let Q := waistQ δ cp
  have hwR := waistR_bounds
  -- Build the punctured-plane antipodal homotopy `H : [0, π] × [0, 1] → ℂ \ {0}`!
  set H : ℝ × ℝ → ℂ := fun p =>
    (((cF p.1 p.2).1 / δ : ℝ) : ℂ) + ((((cF p.1 p.2).2 - cp) / δ : ℝ) : ℂ) * Complex.I
  have hH_cont : ContinuousOn H (Set.Icc 0 π ×ˢ Set.Icc 0 1) := by
    have h1 : ContinuousOn (fun p : ℝ × ℝ => (cF p.1 p.2).1 / δ) (Set.Icc 0 π ×ˢ Set.Icc 0 1) :=
      (continuous_fst.comp_continuousOn hcF_cont).div_const δ
    have h2 : ContinuousOn (fun p : ℝ × ℝ => ((cF p.1 p.2).2 - cp) / δ)
        (Set.Icc 0 π ×ˢ Set.Icc 0 1) :=
      ((continuous_snd.comp_continuousOn hcF_cont).sub continuousOn_const).div_const δ
    exact (Complex.continuous_ofReal.comp_continuousOn h1).add
      ((Complex.continuous_ofReal.comp_continuousOn h2).mul continuousOn_const)
  have hH_ne : ∀ p ∈ Set.Icc 0 π ×ˢ Set.Icc 0 1, H p ≠ 0 := by
    intro p hp h0
    obtain ⟨_, _, _, hv_sq, hc, hc0, hcv, _, _⟩ := hspec p.1
    have hne := (hgeo_confined p.1 (cF p.1) hc hc0 (by rwa [hcv]) p.2 hp.2).2
    have hre : (cF p.1 p.2).1 / δ = 0 := by simpa [H] using congrArg Complex.re h0
    have him : ((cF p.1 p.2).2 - cp) / δ = 0 := by simpa [H] using congrArg Complex.im h0
    have hdne : δ ≠ 0 := ne_of_gt hδ_pos
    have hx1 : (cF p.1 p.2).1 = 0 := (div_eq_zero_iff.1 hre).resolve_right hdne
    have hx2 : (cF p.1 p.2).2 = cp := sub_eq_zero.1 ((div_eq_zero_iff.1 him).resolve_right hdne)
    exact hne (Prod.ext hx1 hx2)
  have hdne : δ ≠ 0 := ne_of_gt hδ_pos
  have hH_bot : ∀ s ∈ Set.Icc (0 : ℝ) π,
      H (s, 0) = (waistR : ℂ) * Complex.exp ((s : ℂ) * Complex.I) := by
    intro s _
    dsimp [H]; rw [(hspec s).2.2.2.2.2.1]; dsimp [P, waistP]
    rw [show δ * waistR * Real.cos s / δ = waistR * Real.cos s by field_simp,
      show (cp + δ * waistR * Real.sin s - cp) / δ = waistR * Real.sin s by
        rw [add_sub_cancel_left]; field_simp,
      Complex.exp_mul_I]
    push_cast; ring
  have hH_top : ∀ s ∈ Set.Icc (0 : ℝ) π,
      H (s, 1) = -((waistR : ℂ) * Complex.exp ((s : ℂ) * Complex.I)) := by
    intro s _
    dsimp [H]; rw [(hspec s).2.2.2.2.2.2.2.1]; dsimp [Q, waistQ]
    rw [show -(δ * waistR * Real.cos s) / δ = -(waistR * Real.cos s) by field_simp,
      show (cp - δ * waistR * Real.sin s - cp) / δ = -(waistR * Real.sin s) by
        rw [sub_right_comm, sub_self, zero_sub]; field_simp,
      Complex.exp_mul_I]
    push_cast; ring
  have hH_sym : ∀ u ∈ Set.Icc (0 : ℝ) 1, H (Real.pi, u) = H (0, 1 - u) := by
    intro u hu
    obtain ⟨_, _, _, hv0_sq, hc0, hc00, hc0v, hc01, _⟩ := hspec 0
    obtain ⟨hrsπ, hinjπ, _, hvπ_sq, hcπ, hcπ0, hcπv, _, hexpπ⟩ := hspec Real.pi
    obtain ⟨hcrev, hcrevv⟩ := satisfiesEL_reverse G hc0
    have hPπ : waistP δ cp Real.pi = waistQ δ cp 0 := by
      dsimp [waistP, waistQ]; ext <;> simp
    have hQπ : waistQ δ cp Real.pi = waistP δ cp 0 := by
      dsimp [waistP, waistQ]; ext <;> simp
    have hrev0 : cF 0 (1 - 0) = waistP δ cp Real.pi := by rw [sub_zero, hc01, hPπ]
    have hrev1 : cF 0 (1 - 1) = waistQ δ cp Real.pi := by rw [sub_self, hc00, hQπ]
    have hrev_sq :
        fQuad G (waistP δ cp Real.pi) (cvel (fun t => cF 0 (1 - t)) 0) ≤ ((1 / 100) * δ) ^ 2 := by
      rw [hcrevv, hPπ, ← hc01]
      have hneg : fQuad G (cF 0 1) (-cvel (cF 0) 1) = fQuad G (cF 0 1) (cvel (cF 0) 1) := by
        rw [fQuad_eq, fQuad_eq]; change _ * (-(cvel (cF 0) 1).1) ^ 2 +
          2 * _ * (-(cvel (cF 0) 1).1) * (-(cvel (cF 0) 1).2) +
          _ * (-(cvel (cF 0) 1).2) ^ 2 = _; ring
      rw [hneg, satisfiesEL_const_speed G hc0 ⟨zero_le_one, le_rfl⟩, hc00, hc0v]; exact hv0_sq
    have hrev_lt : fQuad G (waistP δ cp Real.pi) (cvel (fun t => cF 0 (1 - t)) 0) <
        rsF Real.pi ^ 2 :=
      lt_of_le_of_lt hrev_sq (pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num))
    obtain ⟨cr', hcr', hcr'0, hcr'v, hexpr'⟩ :=
      (hspec Real.pi).2.2.1 (cvel (fun t => cF 0 (1 - t)) 0) hrev_lt
    have hcr'1 : cr' 1 = waistQ δ cp Real.pi := by
      have := (satisfiesEL_unique G hcr' hcrev (hcr'0.trans hrev0.symm) hcr'v
        1 ⟨zero_le_one, le_rfl⟩).1
      rw [this, hrev1]
    rw [hcr'1] at hexpr'
    have hvπ_lt : fQuad G (waistP δ cp Real.pi) (vF Real.pi) < rsF Real.pi ^ 2 :=
      lt_of_le_of_lt hvπ_sq (pow_lt_pow_left₀ (by linarith) (by positivity) (by norm_num))
    have htv_eq : toTanN (cvel (fun t => cF 0 (1 - t)) 0) = toTanN (vF Real.pi) := hinjπ
      (by change g _ _ _ < _; rwa [hg_cov])
      (by change g _ _ _ < _; rwa [hg_cov])
      (hexpr'.trans hexpπ.symm)
    have hv_eq : cvel (fun t => cF 0 (1 - t)) 0 = vF Real.pi := by
      simpa [fromTanN_toTanN] using congrArg fromTanN htv_eq
    have hcu_eq : cF Real.pi u = cF 0 (1 - u) :=
      (satisfiesEL_unique G hcπ hcrev (hcπ0.trans hrev0.symm) (hcπv.trans hv_eq.symm) u hu).1
    dsimp [H]; rw [hcu_eq]
  exact no_antipodal_punctured_homotopy hwR.1 hH_cont hH_ne hH_bot hH_top hH_sym

/-- Any `ω`-compatible `J' ∈ J` with `supDist J' J₀ < 1 / (4 * Mh)` has `t = 0` metric `g`
satisfying `injectivityRadius IN g = 0` (hence `¬ (0 < injectivityRadius IN g)`). -/
private lemma not_pos_injRad_near_J0 (Mh : ℝ) (hMh_ge : 2 ≤ Mh)
    (hMh : ∀ y u : ℝ × ℝ,
      Mh⁻¹ * (u.1 ^ 2 + u.2 ^ 2) ≤ hQuad y u ∧ hQuad y u ≤ Mh * (u.1 ^ 2 + u.2 ^ 2))
    {J' : TimeDepEndField IN N1}
    (hJ' : J' ∈ compatibleACSSpace 1 M1 circleSasaki)
    (hclose : supDist IN canGHat J' J0 < 1 / (4 * Mh))
    (hpos : 0 < injectivityRadius IN (associatedMetric 1 M1 canOmega J' 0)) : False := by
  let g : TensorField2 IN N1 := associatedMetric 1 M1 canOmega J' 0
  have hbilip := bilip_near_J0 Mh hMh_ge hMh hJ' hclose
  obtain ⟨G, hg_cov⟩ := exists_pullback_flatMetric hJ'
  obtain ⟨ρ, hρ0, hρlt⟩ := exists_between hpos
  have hρ_ne_top : ρ ≠ ⊤ := ne_top_of_lt hρlt
  set r₀ : ℝ := ρ.toReal
  have hr₀_pos : 0 < r₀ := ENNReal.toReal_pos (ne_of_gt hρ0) hρ_ne_top
  have hnormal : ∀ z : N1, ∃ rz : ℝ, r₀ < rz ∧ IsNormalGeodesicBall IN g z rz := fun z => by
    have hltz : ENNReal.ofReal r₀ < pointwiseInjRad IN g z := by
      rw [ENNReal.ofReal_toReal hρ_ne_top]; exact lt_of_lt_of_le hρlt (iInf_le _ z)
    obtain ⟨σ, hσ_mem, hσ_lt⟩ := lt_sSup_iff.1 hltz
    rcases hσ_mem with rfl | ⟨rz, hrz_pos, hrz_nb, rfl⟩
    · exact absurd hσ_lt not_lt_zero
    · exact ⟨rz, (ENNReal.ofReal_lt_ofReal_iff hrz_pos).1 hσ_lt, hrz_nb⟩
  obtain ⟨k, hk_small⟩ : ∃ k : ℕ, (1 / 50 : ℝ) * scaleD k < r₀ := by
    have h0 : Filter.Tendsto (fun k : ℕ => (1 / 2 : ℝ) ^ (k + 1)) Filter.atTop (nhds 0) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).comp
        (Filter.tendsto_add_atTop_nat 1)
    have htend : Filter.Tendsto (fun k : ℕ => (1 / 50 : ℝ) * scaleD k) Filter.atTop (nhds 0) := by
      unfold scaleD; simpa only [mul_zero] using h0.const_mul (1 / 50 : ℝ)
    exact (htend.eventually (isOpen_Iio.mem_nhds hr₀_pos)).exists
  have hg0_patch : ∀ x u : ℝ × ℝ, |x.1| < 2 → |x.2 - centerP k| < 3 / 2 →
      (1 / 2 : ℝ) * hQuad (x.1 / scaleD k, (x.2 - centerP k) / scaleD k) u ≤ fQuad G x u ∧
      fQuad G x u ≤ 2 * hQuad (x.1 / scaleD k, (x.2 - centerP k) / scaleD k) u :=
    fun x u hx1 hx2 => by
      have hb := hbilip (covN x) (toTanN u)
      rw [g0_patch_quad k u hx1 hx2, hg_cov x u u] at hb; exact hb
  have hG_lo : ∀ x u : ℝ × ℝ, (2 * Mh)⁻¹ * (u.1 ^ 2 + u.2 ^ 2) ≤ fQuad G x u := fun x u => by
    have hb := (hbilip (covN x) (toTanN u)).1
    rw [hg_cov x u u] at hb
    calc (2 * Mh)⁻¹ * (u.1 ^ 2 + u.2 ^ 2) = (1 / 2) * (Mh⁻¹ * (u.1 ^ 2 + u.2 ^ 2)) := by ring
      _ ≤ (1 / 2) * associatedMetric 1 M1 canOmega J0 0 (covN x) (toTanN u) (toTanN u) :=
          mul_le_mul_of_nonneg_left (g0_global_lower hMh x u) (by norm_num)
      _ ≤ fQuad G x u := hb
  have hdist := waist_riemDist_lt G hg_cov (scaleD_pos k) (scaleD_le_half k) hg0_patch
  have hconf := short_el_confined G (scaleD_pos k) (scaleD_le_half k) hg0_patch
  have hshort := exists_short_waist_geo G hg_cov hr₀_pos (scaleD_pos k) (scaleD_le_half k)
    hk_small hnormal hdist hconf
  have hspec := fun s => (hshort s).choose_spec.choose_spec.choose_spec.choose_spec
  exact antipodal_geo_contradiction G hg_cov (scaleD_pos k) hk_small hconf hspec
    (short_geo_joint_cont G hg_cov hMh_ge hr₀_pos (scaleD_pos k) (scaleD_le_half k)
      hk_small hG_lo hconf hspec)

end MO410200Disproof

theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_410200.main) := by
  intro hmain
  obtain ⟨Mh, hMh_ge, hMh⟩ := MO410200Disproof.h_uniform_bounds
  have hJ0 := MO410200Disproof.J0_mem_space Mh hMh_ge hMh
  have hdense := hmain 1 le_rfl MO410200Disproof.M1 MO410200Disproof.roundG
    MO410200Disproof.isRiemannian_roundG MO410200Disproof.circleSasaki MO410200Disproof.circleExh
  have heps : (0 : ℝ) < 1 / (4 * Mh) := by positivity
  obtain ⟨J', ⟨hJ', hinj⟩, hdist⟩ := hdense.2 MO410200Disproof.J0 hJ0 (1 / (4 * Mh)) heps
  have hloc_nn := MO410200Disproof.cInftyLocDist_nonneg J' MO410200Disproof.J0
  have hsup : OMA.S_mo_410200.supDist MO410200Disproof.IN MO410200Disproof.canGHat
      J' MO410200Disproof.J0 < 1 / (4 * Mh) := by
    unfold OMA.S_mo_410200.compatibleACSDist at hdist
    change OMA.S_mo_410200.supDist MO410200Disproof.IN MO410200Disproof.canGHat
      J' MO410200Disproof.J0 + _ < _ at hdist
    linarith
  exact MO410200Disproof.not_pos_injRad_near_J0 Mh hMh_ge hMh hJ' hsup (hinj 0)
