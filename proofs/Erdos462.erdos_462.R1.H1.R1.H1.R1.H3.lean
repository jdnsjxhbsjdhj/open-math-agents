import OMAReductions.R_Erdos462_erdos_462_R1_H1_R1_H1_R1
import Mathlib.Analysis.Complex.RemovableSingularity

open Filter Topology

theorem OMA.solution : OMA.R_Erdos462_erdos_462_R1_H1_R1_H1_R1.H3 := by
  let G := Function.update (fun s : ℂ => (s - 1) * riemannZeta s) 1 1
  have hreg : ∀ s : ℂ, s ≠ 1 → G s = (s - 1) * riemannZeta s :=
    fun _ hs => Function.update_of_ne hs _ _
  refine ⟨G, ?_, hreg⟩
  have hd : DifferentiableOn ℂ G Set.univ := by
    apply (Complex.differentiableOn_compl_singleton_and_continuousAt_iff
      (c := 1) univ_mem).mp
    constructor
    · intro s hs
      have hn : s ≠ 1 := hs.2
      have he : G =ᶠ[𝓝 s] (fun z => (z - 1) * riemannZeta z) := by
        filter_upwards [eventually_ne_nhds hn] with z hz using hreg z hz
      exact (((differentiableAt_id.sub_const 1).mul
        (differentiableAt_riemannZeta hn)).congr_of_eventuallyEq he).differentiableWithinAt
    · simpa only [G, continuousAt_update_same] using riemannZeta_residue_one
  exact fun s _ => hd.analyticAt (by simp)
