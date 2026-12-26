import OMAReductions.R_oeis_a000079_R1_H2_R1_H2_R1
import Mathlib

-- Among these four residues, 231 is already covered by the lift modulo 8192.
theorem OMA.solution : OMA.R_oeis_a000079_R1_H2_R1_H2_R1.H1 := by
  intro n _ hmax hres hexcluded
  have cases : n = 71 ∨ n = 103 ∨ n = 167 ∨ n = 231 := by omega
  rcases cases with rfl | rfl | rfl | rfl
  · exact ⟨83, by decide +kernel⟩
  · exact ⟨68, by decide +kernel⟩
  · exact ⟨47, by decide +kernel⟩
  · exact (hexcluded (by decide)).elim
