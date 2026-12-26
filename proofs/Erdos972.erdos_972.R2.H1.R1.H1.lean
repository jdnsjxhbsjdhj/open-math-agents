import OMAReductions.R_Erdos972_erdos_972_R2_H1_R1

open Set

theorem OMA.solution : OMA.R_Erdos972_erdos_972_R2_H1_R1.H1 := by
  intro α ha hi N
  obtain ⟨M, hM⟩ := exists_nat_gt (1 / (α - 1))
  let S := ⋃ d ∈ Iic (max N M), (fun z : ℤ => (z : ℚ) / d) ''
    Icc ⌈(α - 1) * (d : ℝ)⌉ ⌊(α + 1) * (d : ℝ)⌋
  have hf : S.Finite := (finite_Iic _).biUnion fun d _ =>
    (finite_Icc _ _).image _
  obtain ⟨r, hr, hout⟩ :=
    (Real.infinite_rat_abs_sub_lt_one_div_den_sq_of_irrational hi).exists_notMem_finite hf
  change |α - (r : ℝ)| < 1 / (r.den : ℝ)^2 at hr
  have hd : (1 : ℝ) ≤ r.den := by exact_mod_cast r.pos
  have hp : (0 : ℝ) < r.den := by linarith
  have hs : (r.den : ℝ) ≤ (r.den : ℝ)^2 := by nlinarith
  have he := hr.trans_le (one_div_le_one_div_of_le hp hs)
  have hb := abs_lt.mp (he.trans_le (by simpa using one_div_le_one_div_of_le zero_lt_one hd :
    1 / (r.den : ℝ) ≤ 1))
  have hlarge : max N M < r.den := by
    by_contra! h
    apply hout
    refine mem_iUnion₂.mpr ⟨r.den, mem_Iic.mpr h, r.num, mem_Icc.mpr ?_, Rat.num_div_den r⟩
    rw [Int.ceil_le, Int.le_floor, ← le_div_iff₀ hp, ← div_le_iff₀ hp, ← Rat.cast_def]
    constructor <;> linarith [hb.1, hb.2]
  have hm : (M : ℝ) < r.den := by exact_mod_cast (le_max_right N M).trans_lt hlarge
  have ht := (one_div_lt hp (by linarith : 0 < α - 1)).mpr (hM.trans hm)
  refine ⟨r, (le_max_left N M).trans_lt hlarge, ?_, ?_, hr⟩
  · linarith [(abs_lt.mp (he.trans ht)).2]
  · linarith [hb.1]
