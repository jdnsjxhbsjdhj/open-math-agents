import OMAReductions.R_oeis_a322341_R1_H1_R1

open OMA.S_oeis_a322341

private lemma next_nil : next [] = 1 := by
  unfold next
  apply le_antisymm
  · apply Nat.sInf_le
    exact ⟨by decide, by simp, one_dvd _⟩
  · apply le_csInf
    · exact ⟨1, by decide, by simp, one_dvd _⟩
    · rintro m ⟨hm0, -, -⟩
      exact hm0

theorem OMA.solution : OMA.R_oeis_a322341_R1_H1_R1.H1 := by
  refine ⟨?_, fun N => ⟨N, le_rfl, one_dvd _⟩⟩
  simp [pre, next_nil]
