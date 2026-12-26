import OMAReductions.R_oeis_a391205_R1_H2_R1_H1_R1_H2_R1

open OMA.R_oeis_a391205_R1

theorem OMA.solution : OMA.R_oeis_a391205_R1_H2_R1_H1_R1_H2_R1.H1 := by
  intro m hlo hhi hres hne _
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hres
  have hm : m = 1000000102 ∨ m = 1000000222 ∨ m = 1000000502 ∨ m = 1000000602 := by
    omega
  rcases hm with rfl | rfl | rfl | rfl
  · exact ⟨7, by decide, mem7 5 _ (by decide +kernel)⟩
  · exact ⟨3, by decide, mem7 12 _ (by decide +kernel)⟩
  · exact ⟨3, by decide, mem7 14 _ (by decide +kernel)⟩
  · exact ⟨3, by decide, mem7 3 _ (by decide +kernel)⟩
