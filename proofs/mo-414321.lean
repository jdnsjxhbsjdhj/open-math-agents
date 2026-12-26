import OMAStatements.S_mo_414321
import Mathlib.MeasureTheory.Function.LpSpace.InfiniteSum

open Filter MeasureTheory ProbabilityTheory OMA.S_mo_414321
open scoped ENNReal Topology

theorem OMA.solution : type_of% @OMA.S_mo_414321.main := by
  intro Ω _ P _ ξ lam p hl hp hm hind hprob hi he
  refine ⟨?_, ?_, ?_⟩
  · let A := fun n => {ω | 1 ≤ (ξ n ω)^2}
    have hs : (∑' n, P (A n)) = ∞ := by
      simp only [A, hprob]
      exact ENNReal.tsum_const_eq_top_of_ne_zero hp
    have hb : P (limsup A atTop) = 1 := measure_limsup_eq_one hm hind hs
    refine le_antisymm prob_le_one (hb.ge.trans ?_)
    apply measure_mono
    intro ω hw h
    exact (mem_limsup_iff_frequently_mem.mp hw)
      ((h.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)).mono
        fun _ hlt => not_le.mpr hlt)
  · intro ω u
    constructor
    · intro h
      funext i
      have hi' := h {i} (fun _ => 1)
      simp only [Finset.sum_singleton, one_mul] at hi'
      exact (eq_div_iff (hl i).ne').mpr ((mul_comm _ _).trans hi')
    · rintro rfl s c
      apply Finset.sum_congr rfl
      intro i _
      rw [mul_assoc, mul_div_cancel₀ _ (hl i).ne']
  · intro hsum
    let f := fun n ω => (ξ n ω / lam n)^2
    have hf (n : ℕ) : Integrable (f n) P := by
      simp only [f,div_pow]
      exact (hi n).div_const _
    have absSq (x : ℝ) : |x^2| = x^2 := abs_of_nonneg (sq_nonneg x)
    have hav (n : ℕ) : eLpNorm (f n) 1 P = ENNReal.ofReal (1 / (lam n)^2) := by
      rw [eLpNorm_one_eq_lintegral_enorm, ← ofReal_integral_norm_eq_lintegral_enorm (hf n)]
      simp only [f, Real.norm_eq_abs, absSq]
      simp only [div_pow, integral_div, he]
    have hn : (∑' n, eLpNorm (f n) 1 P) ≠ ∞ := by
      simp_rw [hav]
      rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => div_nonneg zero_le_one (sq_nonneg _)) hsum]
      exact ENNReal.ofReal_ne_top
    filter_upwards [summable_norm_of_tsum_eLpNorm_ne_top le_rfl
      (fun n => (hf n).aestronglyMeasurable) hn] with ω hw
    simpa only [f, Real.norm_eq_abs, absSq] using hw
