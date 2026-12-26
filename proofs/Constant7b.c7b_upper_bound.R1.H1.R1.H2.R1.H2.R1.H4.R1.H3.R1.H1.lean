import OMAReductions.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy
/-! Binomial series convergence and a telescoping tail bound. -/

namespace OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1

open Filter MeasureTheory Polynomial OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1
open scoped Topology

private def omegaCoeff (n : ℕ) : ℚ :=
  (∏ j ∈ Finset.range n, (1 / 2 + j : ℚ)) / n.factorial

private def omegaRat (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, omegaCoeff i / (4 * i + 1)

private def piQuarterRat (n : ℕ) : ℚ :=
  ∑ i ∈ Finset.range n, (-1 : ℚ) ^ i / (2 * i + 1)

private noncomputable def omega : ℝ :=
  ∫ t in Set.Ioo (0 : ℝ) 1, 1 / Real.sqrt (1 - t ^ 4)

private lemma integrableOn_rpow_one_sub {p : ℝ} (hp : -1 < p) :
    IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioo (0 : ℝ) 1) volume := by
  have hint : IntervalIntegrable (fun x : ℝ => x ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' hp
  have hint' : IntervalIntegrable (fun t : ℝ => (1 - t) ^ p) volume 0 1 := by
    simpa [sub_zero, sub_self] using (hint.comp_sub_left 1).symm
  have hIoc : IntegrableOn (fun t : ℝ => (1 - t) ^ p) (Set.Ioc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one).mp hint'
  exact hIoc.mono_set Set.Ioo_subset_Ioc_self

private lemma integrableOn_lemniscate :
    IntegrableOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) volume := by
  have hg : IntegrableOn (fun t : ℝ => (1 - t) ^ (-(1 : ℝ) / 2)) (Set.Ioo (0 : ℝ) 1) volume :=
    integrableOn_rpow_one_sub (by norm_num)
  have hcont : ContinuousOn (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4)) (Set.Ioo (0 : ℝ) 1) := by
    refine ContinuousOn.div continuousOn_const ?_ ?_
    · exact Continuous.continuousOn (by fun_prop)
    · intro t ht
      have ht0 : 0 < t := ht.1
      have ht1 : t < 1 := ht.2
      have ht2 : t ^ 2 < 1 := by nlinarith
      have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
      exact (Real.sqrt_pos.mpr (by linarith)).ne'
  refine hg.mono' (hcont.aestronglyMeasurable measurableSet_Ioo) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  have ht0 : 0 < t := ht.1
  have ht1 : t < 1 := ht.2
  have ht2 : t ^ 2 < 1 := by nlinarith
  have ht4 : t ^ 4 < 1 := by nlinarith [sq_nonneg t]
  have h1mt : 0 < 1 - t := by linarith
  have h1mt4 : 0 < 1 - t ^ 4 := by linarith
  have hle : 1 - t ≤ 1 - t ^ 4 := by
    have : t ^ 4 ≤ t := by nlinarith [sq_nonneg t]
    linarith
  have hsqrt_le : Real.sqrt (1 - t) ≤ Real.sqrt (1 - t ^ 4) := Real.sqrt_le_sqrt hle
  have hdiv : 1 / Real.sqrt (1 - t ^ 4) ≤ 1 / Real.sqrt (1 - t) :=
    one_div_le_one_div_of_le (Real.sqrt_pos.mpr h1mt) hsqrt_le
  have hrpow : 1 / Real.sqrt (1 - t) = (1 - t) ^ (-(1 : ℝ) / 2) := by
    rw [show -(1 : ℝ) / 2 = -(1 / 2 : ℝ) by ring, Real.rpow_neg h1mt.le, ← Real.sqrt_eq_rpow,
      ← one_div]
  rw [Real.norm_eq_abs, abs_of_pos (div_pos zero_lt_one (Real.sqrt_pos.mpr h1mt4)), ← hrpow]
  exact hdiv

private lemma asc_eq_prod (n : ℕ) (x : ℝ) :
    (ascPochhammer ℤ n).smeval x = ∏ j ∈ Finset.range n, (x + j) := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, smeval_mul, smeval_add, smeval_X,
      smeval_natCast, ih, Finset.prod_range_succ]
    simp [nsmul_eq_mul]

private lemma multichoose_eq_prod (i : ℕ) :
    Ring.multichoose (1 / 2 : ℝ) i = (∏ j ∈ Finset.range i, (1 / 2 + j : ℝ)) / i.factorial := by
  have h := Ring.factorial_nsmul_multichoose_eq_ascPochhammer (1 / 2 : ℝ) i
  rw [nsmul_eq_mul, ← Ring.smeval_ascPochhammer_int_ofNat, asc_eq_prod] at h
  exact (eq_div_iff (by exact_mod_cast Nat.factorial_ne_zero i)).mpr (by rwa [mul_comm])

private lemma multichoose_nonneg (n : ℕ) :
    0 ≤ Ring.multichoose (1 / 2 : ℝ) n := by
  rw [multichoose_eq_prod]
  exact div_nonneg (Finset.prod_nonneg fun i _ => by positivity) (by positivity)

private lemma series_hasSum {t : ℝ} (ht : t ∈ Set.Ioo (0 : ℝ) 1) :
    HasSum (fun i => Ring.multichoose (1 / 2 : ℝ) i * t ^ (4 * i))
      (1 / Real.sqrt (1 - t ^ 4)) := by
  have ht4 : t ^ 4 < 1 := by
    simpa using pow_lt_pow_left₀ ht.2 ht.1.le (by decide : (4 : ℕ) ≠ 0)
  have hm : t ^ 4 ∈ Metric.eball (0 : ℝ) 1 := by
    simpa only [Metric.mem_eball, edist_dist, Real.dist_eq, sub_zero,
      abs_of_nonneg (pow_nonneg ht.1.le 4), ENNReal.ofReal_lt_one]
      using ht4
  have hs := (Real.one_div_one_sub_rpow_hasFPowerSeriesOnBall_zero (1 / 2)).hasSum hm
  simpa only [Real.sqrt_eq_rpow, zero_add, FormalMultilinearSeries.ofScalars_apply_eq,
    smul_eq_mul, ← pow_mul, ← Ring.multichoose_eq] using hs

private theorem series_limit :
    Tendsto (fun n => (omegaRat n : ℝ)) atTop (𝓝 omega) := by
  let F (n : ℕ) (t : ℝ) : ℝ :=
    ∑ i ∈ Finset.range n, Ring.multichoose (1 / 2 : ℝ) i * t ^ (4 * i)
  let μ := volume.restrict (Set.Ioo (0 : ℝ) 1)
  have hcont (i : ℕ) : Continuous fun t : ℝ =>
      Ring.multichoose (1 / 2 : ℝ) i * t ^ (4 * i) := by fun_prop
  have hconv : Tendsto (fun n => ∫ t, F n t ∂μ) atTop (𝓝 omega) := by
    apply tendsto_integral_of_dominated_convergence
      (fun t : ℝ => 1 / Real.sqrt (1 - t ^ 4))
    · intro n
      exact (continuous_finsetSum _ (fun i _ => hcont i)).aestronglyMeasurable
    · exact integrableOn_lemniscate
    · intro n
      filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      have hnonneg (i : ℕ) :
          0 ≤ Ring.multichoose (1 / 2 : ℝ) i * t ^ (4 * i) :=
        mul_nonneg (multichoose_nonneg i) (pow_nonneg ht.1.le _)
      rw [Real.norm_eq_abs, abs_of_nonneg (Finset.sum_nonneg (fun i _ => hnonneg i))]
      exact sum_le_hasSum _ (fun i _ => hnonneg i) (series_hasSum ht)
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with t ht
      exact (series_hasSum ht).tendsto_sum_nat
  convert hconv using 1
  ext n
  symm
  have hi (i : ℕ) :
      Integrable (fun t : ℝ => Ring.multichoose (1 / 2 : ℝ) i * t ^ (4 * i)) μ := by
    change IntegrableOn _ (Set.Ioo (0 : ℝ) 1)
    exact ((hcont i).integrableOn_Icc).mono_set Set.Ioo_subset_Icc_self
  rw [show F n = (fun t => ∑ i ∈ Finset.range n,
      Ring.multichoose (1 / 2 : ℝ) i * t ^ (4 * i)) by rfl,
    integral_finsetSum _ (fun i _ => hi i)]
  simp only [omegaRat, Rat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_const_mul]
  have hpow : (∫ t, t ^ (4 * i) ∂μ) = 1 / (4 * (i : ℝ) + 1) := by
    change (∫ t in Set.Ioo (0 : ℝ) 1, t ^ (4 * i)) = _
    rw [← integral_Ioc_eq_integral_Ioo, ← intervalIntegral.integral_of_le zero_le_one,
      integral_pow]
    simp [Nat.cast_mul]
  rw [hpow, multichoose_eq_prod, omegaCoeff]
  push_cast
  simp [div_eq_mul_inv]

private lemma coeff_nonneg (n : ℕ) : 0 ≤ (omegaCoeff n : ℝ) := by
  unfold omegaCoeff
  push_cast
  positivity

private lemma coeff_step (n : ℕ) :
    (omegaCoeff (n + 1) : ℝ) =
      (omegaCoeff n : ℝ) * ((n : ℝ) + 1 / 2) / ((n : ℝ) + 1) := by
  unfold omegaCoeff
  rw [Finset.prod_range_succ, Nat.factorial_succ]
  push_cast
  have h1 : (n : ℝ) + 1 ≠ 0 := by positivity
  have h2 : (n.factorial : ℝ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  field_simp
  ring

private lemma sum_le_sum_add_coeff {n N : ℕ} (hn : 1 ≤ n) (hN : n ≤ N) :
    (omegaRat N : ℝ) + (omegaCoeff N : ℝ) ≤ (omegaRat n : ℝ) + (omegaCoeff n : ℝ) := by
  have hstep (k : ℕ) (hk : n ≤ k) :
      (omegaRat (k+1) : ℝ) + (omegaCoeff (k+1) : ℝ) ≤
        (omegaRat k : ℝ) + (omegaCoeff k : ℝ) := by
    have hkR : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hn.trans hk
    have hcmp :
        (omegaCoeff k : ℝ) / (4 * (k : ℝ) + 1) ≤
          (omegaCoeff k : ℝ) / (2 * ((k : ℝ) + 1)) :=
      div_le_div_of_nonneg_left (coeff_nonneg k) (by positivity) (by linarith)
    have hωstep : (omegaRat (k + 1) : ℝ) =
        (omegaRat k : ℝ) + (omegaCoeff k : ℝ) / (4 * (k : ℝ) + 1) := by
      simp [omegaRat, Finset.sum_range_succ]
    rw [hωstep, coeff_step]
    have heq :
        (omegaCoeff k : ℝ) / (2 * ((k : ℝ) + 1)) +
            (omegaCoeff k : ℝ) * ((k : ℝ) + 1 / 2) / ((k : ℝ) + 1) =
          (omegaCoeff k : ℝ) := by
      have hden : (k : ℝ) + 1 ≠ 0 := by positivity
      field_simp
      ring
    linarith
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ k hk ih => exact (hstep k hk).trans ih

private lemma sum_mono : Monotone fun n => (omegaRat n : ℝ) := by
  apply monotone_nat_of_le_succ
  intro n
  simp only [omegaRat, Finset.sum_range_succ, Rat.cast_add, Rat.cast_div, Rat.cast_mul,
    Rat.cast_natCast, Rat.cast_one, Rat.cast_ofNat]
  exact le_add_of_nonneg_right (div_nonneg (coeff_nonneg n) (by positivity))

/-- Integrate the binomial expansion, then bound its tail by telescoping. -/
theorem series_verified : H1 := by
  have hlim := series_limit
  have hone : (omegaRat 1 : ℝ) = 1 := by norm_num [omegaRat, omegaCoeff]
  have hpos : (0 : ℝ) < omega := by
    have hle : (omegaRat 1 : ℝ) ≤ omega := by
      apply ge_of_tendsto hlim
      filter_upwards [eventually_ge_atTop 1] with n hn using sum_mono hn
    linarith
  refine ⟨hpos, hlim, ?_⟩
  intro n hn
  have hlo : (omegaRat n : ℝ) ≤ omega := by
    apply ge_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n] with N hN
    exact sum_mono hN
  have hhi : omega ≤ (omegaRat n : ℝ) + (omegaCoeff n : ℝ) := by
    apply le_of_tendsto hlim
    filter_upwards [eventually_ge_atTop n] with N hN
    exact (le_add_of_nonneg_right (coeff_nonneg N)).trans (sum_le_sum_add_coeff hn hN)
  change |omega - (omegaRat n : ℝ)| ≤ (omegaCoeff n : ℝ)
  rw [abs_of_nonneg (sub_nonneg.mpr hlo)]
  linarith

end OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1

theorem OMA.solution : OMA.R_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 :=
  OMA.P_Constant7b_c7b_upper_bound_R1_H1_R1_H2_R1_H2_R1_H4_R1_H3_R1_H1.series_verified
