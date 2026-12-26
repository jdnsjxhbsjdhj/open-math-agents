import OMAReductions.R_oeis_a394227_R3

-- A 68-digit witness split at 49 decimal places. Nat.digits returns units first.
-- This same pair works for all cutoffs through 67.
theorem OMA.solution : OMA.R_oeis_a394227_R3.H1 := by
  intro n h
  exact ⟨Nat.digits 10 2226232262333223266226326232226236223236222222336,
    Nat.digits 10 3232323362232626322, h.trans_lt (by decide +kernel), by decide +kernel⟩
