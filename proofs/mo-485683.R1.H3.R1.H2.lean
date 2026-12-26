import OMAReductions.R_mo_485683_R1_H3_R1
import Mathlib

-- Credit: @bigdegenenergy

open Filter
open scoped ENNReal Topology

theorem OMA.solution : OMA.R_mo_485683_R1_H3_R1.H2 := by
  intro f c hc hq t ht
  obtain ⟨q, _, _, hqLim⟩ := Real.exists_seq_rat_strictAnti_tendsto t
  have hqMem : ∀ᶠ n in atTop, (q n : ℝ) ∈ Set.Ioo 0 2 :=
    hqLim.eventually (isOpen_Ioo.mem_nhds ht)
  have hqWithin : Tendsto (fun n => (q n : ℝ)) atTop (𝓝[Set.Ioo 0 2] t) :=
    tendsto_nhdsWithin_iff.mpr ⟨hqLim, hqMem⟩
  have hscale : Tendsto (fun n => ENNReal.ofReal (Real.exp (q n)) * c) atTop
      (𝓝 (ENNReal.ofReal (Real.exp t) * c)) :=
    ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal (Real.continuous_exp.continuousAt.tendsto.comp hqLim))
      (Or.inl (ENNReal.ofReal_pos.mpr (Real.exp_pos t)).ne')
  rw [ENNReal.tsum_eq_iSup_sum]
  refine iSup_le fun s => le_of_tendsto_of_tendsto
    (f := fun n => ∑ i ∈ s, ENNReal.ofReal (f (q n) i).re) ?_ hscale ?_
  · refine tendsto_finsetSum s fun i _ => ?_
    exact ENNReal.tendsto_ofReal
      (Complex.continuous_re.continuousAt.tendsto.comp ((hc i t ht).tendsto.comp hqWithin))
  · filter_upwards [hqMem] with n hn
    exact (ENNReal.sum_le_tsum s).trans (hq (q n) hn)

