import OMAReductions.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1

-- Step OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1.H1: hypothesis H1 of reduction OeisA249609.conjecture.R1.H2.R1.H2.R1.H1.R1.H4.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H1 := ∀ q : ℕ, q ≤ 300 → q % 9450 ∈ ([1536, 2796, 3004, 4894, 5316, 6576, 6784, 8466, 8674,    9096] : List ℕ) →     ∃ k ∈ List.range' 1 (2 ^ (3240*q+2801)),       OeisA249609.isEvil ((2 ^ (3240*q+2801)).choose k) = true

theorem OMA.solution : OMA.R_OeisA249609_conjecture_R1_H2_R1_H2_R1_H1_R1_H4_R1_H1_R1_H2_R1.H1 := by
  intro q hq hres
  -- 上限より剰余は q 自身なので、リストのどの値にも一致しない。
  rw [Nat.mod_eq_of_lt (show q < 9450 by omega)] at hres
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hres
  omega
