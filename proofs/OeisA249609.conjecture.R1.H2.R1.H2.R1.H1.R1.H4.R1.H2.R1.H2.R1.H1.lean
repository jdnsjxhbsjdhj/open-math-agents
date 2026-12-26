import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1

-- Step OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H2.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ q : ℕ, q ≤ 300 → q % 9450 ∈ ([1389, 3699, 3909, 5589, 5799, 7059, 8949, 9369] : List ℕ) →     ∃ k ∈ List.range' 1 (2 ^ (3240*q+2801)),       OeisA249609.isEvil ((2 ^ (3240*q+2801)).choose k) = true

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H2_R1_H2_R1.H1 := by
  intro q hq hResidue
  exfalso
  have hlt : q < 9450 := by omega
  rw [Nat.mod_eq_of_lt hlt] at hResidue
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hResidue
  omega
