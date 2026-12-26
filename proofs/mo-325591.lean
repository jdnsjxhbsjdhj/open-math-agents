import OMAStatements.S_mo_325591
import Mathlib.Tactic.Linarith

open Filter MeasureTheory ProbabilityTheory Set OMA.S_mo_325591
open scoped Topology

theorem OMA.solution : type_of% @OMA.S_mo_325591.main := by
  intro M Ω _ _ m T hT D x P _ ℱ X τ σ A tests hX he hσ ht hm u φ g hu hc hp hi hb
  let a : Icc (0:ℝ) T := ⟨0, le_rfl, hT⟩
  let b : Icc (0:ℝ) T := ⟨T, hT, le_rfl⟩
  let Y := fun n => testProcess T X A (σ n) u
  have mart (n : ℕ) : Martingale (Y n) ℱ P := hm n u hu
  have rep (n : ℕ) (t : Icc (0:ℝ) T) (ω : Ω) :
      Y n t ω = u (T - min t.val (σ n ω), X ω (min t.val (σ n ω))) := by
    have hz : (∫ s in Ioo (0:ℝ) (min t.val (σ n ω)),
        (A (fun y => u (T-s,y)) (X ω s) - deriv (fun r => u (r, X ω s)) (T-s)) ∂volume) = 0 := by
      apply setIntegral_eq_zero_of_forall_eq_zero
      intro s hs
      have h := (lt_min_iff.mp hs.2)
      have hd := (he ω).2.2 s ⟨hs.1, h.2.trans_le (hσ n ω).2⟩
      have hst : T-s ∈ Ioo (0:ℝ) T :=
        ⟨sub_pos.mpr (h.1.trans_le t.property.2), sub_lt_self _ hs.1⟩
      rw [(hp _ hst _ hd).deriv, sub_self]
    simp only [Y, testProcess, hz, sub_zero]
  have finish (n : ℕ) (ω : Ω) : Y n b ω = u (T-σ n ω, X ω (σ n ω)) := by
    rw [rep, min_eq_right (show σ n ω ≤ b.val from (hσ n ω).2.trans (he ω).1.2)]
  have mean (n : ℕ) : (∫ ω, Y n b ω ∂P) = u (T,x) := by
    have start : Y n a = fun _ => u (T,x) := by
      funext ω
      rw [rep, min_eq_left (show a.val ≤ σ n ω from (hσ n ω).1)]
      simp [a, (hX ω).2]
    have eq := (mart n).setIntegral_eq (show a ≤ b from hT) MeasurableSet.univ
    simpa [start] using eq.symm
  have mem (ω : Ω) (r : ℝ) (hr : r ∈ Icc 0 (τ ω)) :
      (T-r, X ω r) ∈ (Icc 0 T ×ˢ (univ : Set M)) :=
    ⟨⟨sub_nonneg.mpr (hr.2.trans (he ω).1.2), sub_le_self _ hr.1⟩, mem_univ _⟩
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod isCompact_univ).exists_bound_of_continuousOn hc
  suffices hh : Tendsto (fun n => ∫ ω, Y n b ω ∂P) atTop
      (𝓝 (∫ ω, if τ ω < T then g (T-τ ω) (X ω (τ ω)) else φ (X ω T) ∂P)) from
    tendsto_nhds_unique (by simp_rw [mean]; exact tendsto_const_nhds) hh
  refine tendsto_integral_of_dominated_convergence (fun _ => C)
    (fun n => ((mart n).integrable b).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · intro n
    exact ae_of_all _ fun ω => by
      rw [finish]
      exact hC _ (mem ω _ (hσ n ω))
  · apply ae_of_all
    intro ω
    have hlim : Tendsto (fun n => (T-σ n ω, X ω (σ n ω))) atTop
        (𝓝[Icc 0 T ×ˢ (univ : Set M)] (T-τ ω, X ω (τ ω))) := by
      apply tendsto_nhdsWithin_iff.mpr
      exact ⟨(tendsto_const_nhds.sub (ht ω)).prodMk_nhds
        (((hX ω).1.tendsto _).comp (ht ω)), Eventually.of_forall fun n => mem ω _ (hσ n ω)⟩
    have htau := mem ω (τ ω) ⟨(he ω).1.1, le_rfl⟩
    have hd : (if τ ω < T then g (T-τ ω) (X ω (τ ω)) else φ (X ω T)) =
        u (T-τ ω, X ω (τ ω)) := by
      split
      next h => exact (hb _ htau.1 _ ((he ω).2.1 h)).symm
      next h =>
        rw [le_antisymm (he ω).1.2 (le_of_not_gt h), sub_self, hi]
    simp_rw [finish, hd]
    exact (hc _ htau).tendsto.comp hlim
