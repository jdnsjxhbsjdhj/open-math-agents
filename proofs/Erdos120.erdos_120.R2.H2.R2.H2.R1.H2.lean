import OMAReductions.R_Erdos120_erdos_120_R2_H2_R2_H2_R1

open Set MeasureTheory
open scoped ENNReal

theorem OMA.solution : OMA.R_Erdos120_erdos_120_R2_H2_R2_H2_R1.H2 := by
  obtain ⟨a, ha, hsum⟩ := ENNReal.exists_pos_sum_of_countable
    (one_ne_zero : (1 : ℝ≥0∞) ≠ 0) (ℕ × ℕ)
  refine ⟨fun i => (a i : ℝ) / 4, fun i => div_pos (by exact_mod_cast ha i) (by norm_num), ?_⟩
  intro d S hd hS
  let cell (i : ℕ × ℕ) (j : ℤ) :=
    Ioo (j * d i - d i) (j * d i + d i) ∪
    Ioo (1 - j * d i - d i) (1 - j * d i + d i)
  let U (i : ℕ × ℕ) := ⋃ j ∈ S i, cell i j
  have ho : IsOpen (⋃ i, U i) :=
    isOpen_iUnion fun i => isOpen_iUnion fun j => isOpen_iUnion fun _ =>
      isOpen_Ioo.union isOpen_Ioo
  have cost (i : ℕ × ℕ) (j : ℤ) : volume (cell i j) ≤ ENNReal.ofReal (4 * d i) := by
    unfold cell
    refine (measure_union_le _ _).trans ?_
    rw [Real.volume_Ioo, Real.volume_Ioo, ← ENNReal.ofReal_add (by linarith [hd i])
      (by linarith [hd i])]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))
  have bound (i : ℕ × ℕ) : volume (U i) ≤ (a i : ℝ≥0∞) := by
    refine (measure_biUnion_finset_le (S i) (cell i)).trans
      ((Finset.sum_le_sum fun j _ => cost i j).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul, ← ENNReal.ofReal_coe_nnreal,
      ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    dsimp at hS
    linarith [hS i]
  refine ⟨Icc 0 1 \ ⋃ i, U i, isCompact_Icc.diff ho, sdiff_subset, ?_, ?_⟩
  · refine lt_of_lt_of_le (tsub_pos_iff_lt.mpr ?_) le_measure_sdiff
    rw [Real.volume_Icc, sub_zero, ENNReal.ofReal_one]
    exact (measure_iUnion_le U).trans_lt ((ENNReal.tsum_le_tsum bound).trans_lt hsum)
  · intro i z hz
    have avoid (j : ℤ) (hj : j ∈ S i) : z ∉ cell i j :=
      fun h => hz.2 (mem_iUnion.mpr ⟨i, mem_iUnion₂.mpr ⟨j, hj, h⟩⟩)
    have inside (x : ℝ) : (⌊x / d i⌋ : ℝ) * d i - d i < x ∧
        x < (⌊x / d i⌋ : ℝ) * d i + d i := by
      constructor
      · exact (sub_lt_self _ (hd i)).trans_le ((le_div_iff₀ (hd i)).mp (Int.floor_le _))
      · simpa [add_mul] using (div_lt_iff₀ (hd i)).mp (Int.lt_floor_add_one (x / d i))
    constructor
    · exact fun h => avoid _ h (Or.inl (inside z))
    · intro h
      apply avoid _ h
      right
      constructor <;> linarith [inside (1 - z)]
