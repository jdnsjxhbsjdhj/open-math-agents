import OMAReductions.R_Erdos120_erdos_120_R1_H2_R2_H1_R1

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R1_H2_R2_H1_R1.H1 := by
  classical
  rintro a ⟨B, hB⟩ k r hr
  have hB0 : 0 ≤ B := (abs_nonneg _).trans (hB 0)
  let δ := r / (B + 1)
  have hpos : 0 < B + 1 := by positivity
  have hδ : 0 < δ := div_pos hr hpos
  let S := {p : ℝ × ℝ | |p.1| ≤ k ∧ 1 ≤ (k : ℝ) * |p.1| ∧ |p.2| ≤ k}
  have hS : TotallyBounded S := by
    have hsub : S ⊆ Set.Icc (-(k : ℝ)) k ×ˢ Set.Icc (-(k : ℝ)) k :=
      fun _ hp => ⟨abs_le.mp hp.1, abs_le.mp hp.2.2⟩
    exact (isCompact_Icc.prod isCompact_Icc).totallyBounded.subset hsub
  obtain ⟨T, hTS, hfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hS δ hδ
  refine ⟨hfin.toFinset, by simpa using hTS, ?_⟩
  intro p hp
  obtain ⟨q, hq, hd⟩ := Set.mem_iUnion₂.mp (hcover hp)
  refine ⟨q, hfin.mem_toFinset.mpr hq, fun n => ?_⟩
  rw [Metric.mem_ball, Prod.dist_eq, Real.dist_eq, Real.dist_eq] at hd
  obtain ⟨hx, hy⟩ := max_lt_iff.mp hd
  calc
    _ = |(p.1 - q.1) * a n + (p.2 - q.2)| := by congr 1; ring
    _ ≤ |(p.1 - q.1) * a n| + |p.2 - q.2| := abs_add_le _ _
    _ ≤ δ * B + δ := by
      rw [abs_mul]
      exact add_le_add (mul_le_mul hx.le (hB n) (abs_nonneg _) hδ.le) hy.le
    _ = r := by simpa only [mul_add, mul_one] using div_mul_cancel₀ r hpos.ne'
