import OMAReductions.R_Erdos120_erdos_120_R2_H2_R1_H2_R1

open MeasureTheory

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R2_H2_R1_H2_R1.H1 := by
  intro Q S hQ hsize
  let I (m : ℕ) (k : ℤ) := Set.Icc (((k : ℝ) - 3) / Q m) ((k + 3 : ℝ) / Q m)
  let D (m : ℕ) := ⋃ k ∈ S m, I m k
  let B := ⋃ m, D m
  have hB : MeasurableSet B :=
    MeasurableSet.iUnion fun m => MeasurableSet.biUnion (S m).countable_toSet
      fun k _ => measurableSet_Icc
  have bound (m : ℕ) : volume (D m) ≤ ENNReal.ofReal ((3 / 4 : ℝ) / 2 / 2 ^ m) := by
    have hq : 0 < (Q m : ℝ) := by exact_mod_cast hQ m
    have hs : 16 * (2 : ℝ) ^ m * (S m).card ≤ Q m := by exact_mod_cast hsize m
    refine (measure_biUnion_finset_le (S m) (I m)).trans ?_
    have len (k : ℤ) : volume (I m k) = ENNReal.ofReal (6 / (Q m : ℝ)) := by
      unfold I
      rw [Real.volume_Icc]
      congr 1
      ring
    simp only [len]
    rw [← ENNReal.ofReal_sum_of_nonneg (fun _ _ => by positivity), Finset.sum_const,
      nsmul_eq_mul]
    apply ENNReal.ofReal_le_ofReal
    field_simp
    linarith
  have small : volume B < volume (Set.Icc (0 : ℝ) 1) := by
    refine (measure_iUnion_le D).trans_lt ((ENNReal.tsum_le_tsum bound).trans_lt ?_)
    have h := hasSum_geometric_two' (3 / 4)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun n => by positivity) h.summable,
      h.tsum_eq, Real.volume_Icc]
    exact ENNReal.ofReal_lt_ofReal_iff (by norm_num) |>.mpr (by norm_num)
  refine ⟨Set.Icc 0 1 \ B, measurableSet_Icc.diff hB, ?_, Set.diff_subset, ?_⟩
  · exact (tsub_pos_of_lt small).trans_le le_measure_sdiff
  · intro x hx m k hk
    have hq : 0 < (Q m : ℝ) := by exact_mod_cast hQ m
    by_contra! h
    rw [abs_le] at h
    apply hx.2
    refine Set.mem_iUnion.mpr ⟨m, Set.mem_iUnion₂.mpr ⟨k, hk, ?_⟩⟩
    exact ⟨(div_le_iff₀ hq).mpr (by linarith), (le_div_iff₀ hq).mpr (by linarith)⟩
