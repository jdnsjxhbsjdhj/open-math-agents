import OMAReductions.R_oeis_a000079_R1_H1_R1_H2_R1_H2_R1

/-!
Proof of `OMA.R_oeis_a000079_R1_H1_R1_H2_R1_H2_R1.H1`: only `n ∈ {27, 91, 155, 251, 283}`
satisfy `2 ≤ n ≤ 302` and `n % 256 ∈ {27, 91, 155, 251}`, and each drops below `n`
under `hailstoneStep` in at most 96 steps.
-/

theorem OMA.solution : OMA.R_oeis_a000079_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hhi hmod _
  have hn : n = 27 ∨ n = 91 ∨ n = 155 ∨ n = 251 ∨ n = 283 := by omega
  rcases hn with rfl | rfl | rfl | rfl | rfl
  · exact ⟨96, by decide +kernel⟩
  · exact ⟨73, by decide +kernel⟩
  · exact ⟨65, by decide +kernel⟩
  · exact ⟨44, by decide +kernel⟩
  · exact ⟨39, by decide +kernel⟩
