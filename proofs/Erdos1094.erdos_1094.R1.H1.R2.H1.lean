import OMAReductions.R_Erdos1094_erdos_1094_R1_H1_R2

theorem OMA.solution : OMA.R_Erdos1094_erdos_1094_R1_H1_R2.H1 := by
  intro n k p i hkn hp hi hcarry
  apply Nat.dvd_of_factorization_pos
  -- Kummer's formula allows any upper bound exceeding the logarithm.
  rw [Nat.factorization_choose hp hkn (b := max (Nat.log p n) i + 1) (by omega)]
  exact (Finset.card_pos.mpr ⟨i, Finset.mem_filter.mpr
    ⟨Finset.mem_Ico.mpr ⟨hi, by omega⟩, hcarry⟩⟩).ne'
