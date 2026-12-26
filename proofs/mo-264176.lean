import OMAStatements.S_mo_264176

open OMA.S_mo_264176

theorem OMA.solution : type_of% @OMA.S_mo_264176.main := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro h n
    have hneg : chiDisk h n < 0 ↔ 3 ≤ 2 * h + n := by
      have hcast : (2 * (h : ℝ) + (n : ℝ) : ℝ) = ((2 * h + n : ℕ) : ℝ) := by
        push_cast
        rfl
      have hlt : (2 : ℝ) < ((2 * h + n : ℕ) : ℝ) ↔ 2 < 2 * h + n := by
        exact_mod_cast (Iff.rfl : (2 < 2 * h + n) ↔ (2 < 2 * h + n))
      unfold chiDisk
      constructor
      · intro hchi
        have hreal : (2 : ℝ) < ((2 * h + n : ℕ) : ℝ) := by
          rw [← hcast]
          linarith
        have := hlt.mp hreal
        omega
      · intro hsum
        have hreal := hlt.mpr (show 2 < 2 * h + n by omega)
        rw [← hcast] at hreal
        linarith
    refine ⟨?_, hneg, ?_⟩
    · unfold chiDisk chiSurf
      ring
    · rw [hneg]
      omega
  · intro h n hsum
    unfold dimTeichDisk
    have hsumInt : (3 : ℤ) ≤ 2 * (h : ℤ) + (n : ℤ) := by
      exact_mod_cast hsum
    refine ⟨by ring, ?_, ?_⟩ <;> omega
  · norm_num [dimTeichDisk]
  · intro h n g m hh
    have hsub : ((h - 1 : ℕ) : ℝ) = (h : ℝ) - 1 := by
      rw [Nat.cast_sub hh, Nat.cast_one]
    constructor
    · unfold chiDisk
      rw [hsub]
      ring
    · unfold chiDisk chiSurf
      push_cast
      rw [hsub]
      ring
