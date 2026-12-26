import OMAStatements.S_mo_331284

open OMA.S_mo_331284

theorem OMA.solution : type_of% @OMA.S_mo_331284.main := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro a b
    simp only [cubicDisc, delta]
    ring
  · intro a b x y
    simp only [F, rot3]
    ring
  · intro x y
    ext <;> simp only [rot3] <;> ring
  · intro a b
    simp only [delta]
    ring
  · intro a b
    have h4 : 4 * delta a b = (2 * b - 3 * a) ^ 2 + 27 * a ^ 2 := by
      simp only [delta]; ring
    constructor
    · nlinarith [sq_nonneg (2 * b - 3 * a), sq_nonneg a]
    · constructor
      · intro h
        have ha : a = 0 := by nlinarith [sq_nonneg (2 * b - 3 * a), sq_nonneg a]
        have hb : b = 0 := by nlinarith [sq_nonneg (2 * b - 3 * a), ha]
        exact ⟨ha, hb⟩
      · rintro ⟨rfl, rfl⟩
        simp [delta]
  · intro a b x y
    simp only [F]
    ring
  · intro a b ha
    refine ⟨Int.natAbs_pos.mpr ha, ?_⟩
    by_cases hpos : 0 ≤ a
    · refine ⟨1, 0, ?_⟩
      simp [F, Int.natAbs_of_nonneg hpos]
    · refine ⟨-1, 0, ?_⟩
      have hneg : a < 0 := lt_of_not_ge hpos
      simp [F, Int.ofNat_natAbs_of_nonpos (le_of_lt hneg)]
  · intro a b hba
    refine ⟨Int.natAbs_pos.mpr hba, ?_⟩
    by_cases hpos : 0 ≤ 2 * b - 3 * a
    · refine ⟨1, 1, ?_⟩
      simp only [F, Int.ofNat_natAbs_of_nonneg hpos]
      ring
    · refine ⟨-1, -1, ?_⟩
      have hneg : 2 * b - 3 * a ≤ 0 := le_of_not_ge hpos
      simp only [F, Int.ofNat_natAbs_of_nonpos hneg]
      ring
