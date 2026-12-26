import OMAReductions.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1
import Mathlib
-- Credit: @MonMothma1ABY

/-!
# Exponential decay of sampled Laplace integrals excludes mass in an open band

This estimate works on any finite measure space with a measurable real coordinate.
The integral comparison adapts @ururk's weighted_lower to the unshifted weight.
-/

-- Source: https://github.com/lefttosolve2/open-math-agents/blob/e9a87f1a96ae16600e6be59e8dbe95193c8b77c2/reductions/wpc-yang-mills-existence-and-mass-gap.R1.H2.R1.H2.R3.lean#L184-L202 (via LTS Wiki)

open MeasureTheory Filter Set
open scoped Topology

namespace LaplaceBand

lemma null_of_decay {X : Type*} [MeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ]
    (u : X → ℝ) (hu : Measurable u) (a τ q A : ℝ)
    (hτ : 0 < τ) (hq : 0 ≤ q) (hstrict : q < Real.exp (-τ * a))
    (h : ∀ n : ℕ, (∫ p in {p | 0 < u p}, Real.exp (-(n : ℝ) * τ * u p) ∂μ) ≤ A * q ^ n) :
    μ {p | 0 < u p ∧ u p < a} = 0 := by
  let S := {p | 0 < u p}
  let B := {p | 0 < u p ∧ u p < a}
  let r := Real.exp (-τ * a)
  have hr : 0 < r := Real.exp_pos _
  have hs : MeasurableSet S := measurableSet_lt measurable_const hu
  have hb : MeasurableSet B := hs.inter (measurableSet_lt hu measurable_const)
  have hsub : B ⊆ S := fun _ hp => hp.1
  have bound (n : ℕ) : μ.real B ≤ A * (q / r) ^ n := by
    let f := fun p => Real.exp (-(n : ℝ) * τ * u p)
    have hi : IntegrableOn f S μ := by
      have hm : Measurable f := (measurable_const.mul hu).exp
      apply (integrable_const (1 : ℝ)).mono' hm.aestronglyMeasurable
      filter_upwards [ae_restrict_mem (μ := μ) hs] with p hp
      change 0 < u p at hp
      rw [Real.norm_of_nonneg (Real.exp_pos _).le]
      exact Real.exp_le_one_iff.mpr (by rw [neg_mul, neg_mul]; exact neg_nonpos.mpr (by positivity))
    rw [div_pow, ← mul_div_assoc, le_div_iff₀ (pow_pos hr n)]
    calc
      _ = ∫ _ in B, r ^ n ∂μ := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ p in B, f p ∂μ := by
        refine setIntegral_mono_on integrableOn_const (hi.mono_set hsub) hb ?_
        intro p hp
        dsimp [r, f]
        rw [← Real.exp_nat_mul, Real.exp_le_exp]
        calc
          _ = -(n : ℝ) * τ * a := by ring
          _ ≤ _ := mul_le_mul_of_nonpos_left hp.2.le
            (mul_nonpos_of_nonpos_of_nonneg (by simp) hτ.le)
      _ ≤ ∫ p in S, f p ∂μ :=
        setIntegral_mono_set hi (Eventually.of_forall fun _ => (Real.exp_pos _).le)
          (Eventually.of_forall fun _ hp => hsub hp)
      _ ≤ A * q ^ n := h n
  have ht : Tendsto (fun n : ℕ => A * (q / r) ^ n) atTop (𝓝 0) := by
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (div_nonneg hq hr.le)
        ((div_lt_one hr).mpr hstrict)).const_mul A
  exact (measureReal_eq_zero_iff (μ := μ) (s := B)).mp
    (le_antisymm (ge_of_tendsto ht (Eventually.of_forall bound)) measureReal_nonneg)

end LaplaceBand


open OMA.S_wpc_yang_mills_existence_and_mass_gap YangMills

theorem OMA.solution : OMA.R_wpc_yang_mills_existence_and_mass_gap_R1_H2_R1_H2_R1_H1_R1.H2 := by
  intro μ _ a τ q A _ hτ hq hstrict h
  have ht : Continuous time := (EuclideanSpace.proj timeAxis).continuous
  exact LaplaceBand.null_of_decay μ time ht.measurable a τ q A hτ hq hstrict h

