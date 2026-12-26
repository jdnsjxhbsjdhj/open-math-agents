import OMAStatements.S_mo_258462
import Mathlib

open MeasureTheory Metric in
theorem OMA.solution : type_of% @OMA.S_mo_258462.main := by
  refine ⟨?_, ?_⟩
  · intro V _ _ _ ω hω
    ext v
    by_contra hv
    have hopen : IsOpen {w : ℕ → V | ω w ≠ 0} := isOpen_ne_fun hω continuous_const
    obtain ⟨I, u, hu, hsub⟩ := isOpen_pi_iff.1 hopen v (by simpa using hv)
    obtain ⟨n, hn⟩ := Infinite.exists_notMem_finset I
    have hmem : Function.update v n 0 ∈ {w : ℕ → V | ω w ≠ 0} := by
      apply hsub
      intro i hi
      have hne : i ≠ n := fun h => hn (h ▸ hi)
      rw [Function.update_of_ne hne]
      exact (hu i hi).2
    exact hmem (ω.map_update_zero v n)
  · intro E _ _ _ _ _ hE μ hμ ⟨r, hr, hfin⟩
    obtain ⟨R, f, hR, hf, hsep⟩ := exists_seq_norm_le_one_le_norm_sub (𝕜 := ℝ) hE
    have hR0 : 0 < R + 1 := by linarith
    set d : ℝ := r / (R + 1) with hd
    have hd0 : 0 < d := div_pos hr hR0
    have hdr : d * R + d = r := by rw [hd]; field_simp
    have htrans : ∀ x : E, μ (ball x (d / 2)) = μ (ball 0 (d / 2)) := by
      intro x
      have h := measure_preimage_add μ x (ball x (d / 2))
      rw [preimage_add_ball, sub_self] at h
      exact h.symm
    have hdisj : Pairwise (Function.onFun Disjoint fun n => ball (d • f n) (d / 2)) := by
      intro m n hmn
      apply ball_disjoint_ball
      rw [dist_eq_norm, ← smul_sub, norm_smul, Real.norm_of_nonneg hd0.le]
      have := hsep hmn
      nlinarith
    have hsub : (⋃ n, ball (d • f n) (d / 2)) ⊆ ball 0 r := by
      refine Set.iUnion_subset fun n => ball_subset_ball' ?_
      rw [dist_zero_right, norm_smul, Real.norm_of_nonneg hd0.le]
      have := mul_le_mul_of_nonneg_left (hf n) hd0.le
      linarith
    have hzero : μ (ball 0 (d / 2)) = 0 := by
      by_contra hne
      have h1 := measure_iUnion (μ := μ) hdisj fun n => measurableSet_ball
      simp only [htrans] at h1
      rw [ENNReal.tsum_const_eq_top_of_ne_zero hne] at h1
      have h2 := measure_mono (μ := μ) hsub
      rw [h1] at h2
      exact absurd hfin (not_lt.2 h2)
    rw [← Measure.measure_univ_eq_zero]
    have hcov : (⋃ n, ball (TopologicalSpace.denseSeq E n) (d / 2)) = Set.univ := by
      refine Set.eq_univ_of_forall fun x => ?_
      obtain ⟨n, hn⟩ := (TopologicalSpace.denseRange_denseSeq E).exists_dist_lt x (half_pos hd0)
      exact Set.mem_iUnion.2 ⟨n, hn⟩
    rw [← hcov]
    exact measure_iUnion_null fun n => (htrans _).trans hzero
