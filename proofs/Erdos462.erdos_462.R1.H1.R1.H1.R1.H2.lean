import OMAReductions.R_Erdos462_erdos_462_R1_H1_R1_H1_R1
import Mathlib.NumberTheory.LSeries.SumCoeff
import Mathlib.Analysis.MellinTransform
/-! Analytic continuation by the Mellin transform of partial sums. -/

open Filter Topology MeasureTheory Asymptotics Finset

theorem OMA.solution : OMA.R_Erdos462_erdos_462_R1_H1_R1_H1_R1.H2 := by
  intro a ha hsum
  let A : ℝ → ℂ := fun t => ∑ k ∈ Icc 1 ⌊t⌋₊, a k
  have hzero (t : ℝ) (ht : t < 1) : A t = 0 := by
    simp [A, Nat.floor_eq_zero.mpr ht, Icc_eq_empty_of_lt]
  have hloc : LocallyIntegrableOn A (Set.Ioi 0) := by
    have h := locallyIntegrableOn_mul_sum_Icc a (m := 1) (le_refl (0 : ℝ))
      (locallyIntegrableOn_const (1 : ℂ))
    simpa [A] using h.mono_set Set.Ioi_subset_Ici_self
  refine ⟨fun s => s * mellin A (-s), ?_, ?_⟩
  · apply DifferentiableOn.analyticOnNhd _ (isOpen_lt continuous_const Complex.continuous_re)
    intro s hs
    change 1 / 2 < s.re at hs
    obtain ⟨r, hr, hrs⟩ := exists_between hs
    obtain ⟨C, hC⟩ := hsum r hr
    have hr0 : 0 ≤ r := by linarith
    have htop : A =O[atTop] fun t : ℝ => t ^ (-(-r)) := by
      rw [neg_neg, isBigO_iff]
      refine ⟨|C| + 2, ?_⟩
      filter_upwards [eventually_ge_atTop (1 : ℝ)] with t ht
      have ht0 : 0 ≤ t := zero_le_one.trans ht
      let n := ⌊t⌋₊
      have he : A t = (∑ k ∈ range n, a k) + a n - a 0 := by
        have hi : Icc 1 n = Ico 1 (n + 1) := by
          ext k
          simp
        change (∑ k ∈ Icc 1 n, a k) = _
        rw [hi, sum_Ico_eq_sub a (by omega), sum_range_succ, sum_range_one]
      have hb : ‖∑ k ∈ range n, a k‖ ≤ |C| * t ^ r :=
        (hC n).trans (mul_le_mul (le_abs_self C)
          (Real.rpow_le_rpow (by positivity) (Nat.floor_le ht0) hr0)
          (by positivity) (abs_nonneg _))
      rw [he, Real.norm_of_nonneg (Real.rpow_nonneg ht0 r)]
      refine (norm_sub_le _ _).trans ?_
      linarith [norm_add_le (∑ k ∈ range n, a k) (a n), ha n, ha 0, Real.one_le_rpow ht hr0]
    have hbot : A =O[𝓝[>] 0] fun t : ℝ => t ^ (-((-s).re - 1)) := by
      refine isBigO_iff.mpr ⟨0, ?_⟩
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (zero_lt_one : (0 : ℝ) < 1))]
        with t ht
      simp [hzero t ht]
    have hd := mellin_differentiableAt_of_isBigO_rpow (s := -s) hloc htop
      (by simpa using hrs) hbot (by linarith)
    exact (differentiableAt_id.mul (hd.comp s differentiableAt_id.neg)).differentiableWithinAt
  · intro s hs
    rw [LSeries_eq_mul_integral' a zero_le_one hs]
    · apply congrArg (fun z : ℂ => s * z)
      unfold mellin
      simp only [smul_eq_mul, neg_add, sub_eq_add_neg, mul_comm _ (A _)]
      change (∫ t in Set.Ioi (0 : ℝ), A t * (t : ℂ) ^ (-s + -1)) =
        ∫ t in Set.Ioi (1 : ℝ), A t * (t : ℂ) ^ (-s + -1)
      rw [setIntegral_congr_set (Ioi_ae_eq_Ici (a := (1 : ℝ)))]
      apply Eq.trans (setIntegral_eq_integral_of_forall_compl_eq_zero ?_)
      · symm
        apply setIntegral_eq_integral_of_forall_compl_eq_zero
        intro t ht
        rw [hzero t (lt_of_not_ge ht), zero_mul]
      · intro t ht
        rw [hzero t ((le_of_not_gt ht).trans_lt zero_lt_one), zero_mul]
    · refine isBigO_iff.mpr ⟨1, Eventually.of_forall fun n => ?_⟩
      rw [one_mul, Real.rpow_one, Real.norm_of_nonneg (by positivity : 0 ≤ (n : ℝ))]
      refine (norm_sum_le _ _).trans ?_
      simpa [Nat.card_Icc] using
        (sum_le_sum (s := Icc 1 n) (fun k _ => (ha k)))
