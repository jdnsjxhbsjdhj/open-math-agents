import OMAReductions.R_oeis_a391205_R2_H2_R2_H2_R1

theorem OMA.solution : OMA.R_oeis_a391205_R2_H2_R2_H2_R1.H1 := by
  intro m hlo hhi hunit htwo hthree
  exfalso
  have hu : m % 10 ∈ Finset.Icc 1 9 := Finset.mem_Icc.mpr (by omega)
  by_cases h : m < 100
  · apply htwo
    exact ⟨m / 10, m % 10, 1, Finset.mem_Icc.mpr (by omega), hu, by decide, by omega⟩
  have hh : m / 100 ∈ Finset.Icc 1 9 := Finset.mem_Icc.mpr (by omega)
  by_cases ht : m / 10 % 10 = 0
  · apply htwo
    exact ⟨m / 100, m % 10, 2, hh, hu, by decide, by omega⟩
  · apply hthree
    exact ⟨m / 100, m / 10 % 10, m % 10, 1, 1, hh, Finset.mem_Icc.mpr (by omega), hu,
      by decide, by decide, by omega⟩
