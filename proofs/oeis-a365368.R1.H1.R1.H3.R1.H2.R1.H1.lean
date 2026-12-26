import OMAReductions.R_oeis_a365368_R1_H1_R1_H3_R1_H2_R1

-- Step oeis-a365368.R1.H1.R1.H3.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a365368.R1.H1.R1.H3.R1.H2.R1
-- Credit: @wholien
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 301 → n % 81 = 10 →     n % 6561 ∉ ({10, 91, 172, 253, 334, 496, 577, 658,       739, 982, 1144, 1225, 1306, 1387, 1468, 1549,       1630, 1711, 1792, 1873, 1954, 2035, 2116, 2197,       2278, 2440, 2683, 2764, 2845, 2926, 3088, 3169,       3250, 3331, 3412, 3493, 3574, 3655, 3817, 3898,       3979, 4141, 4222, 4303, 4384, 4465, 4627, 4789,       4870, 4951, 5032, 5113, 5194, 5356, 5518, 5599,       5680, 5761, 5842, 6004, 6085, 6166, 6328, 6409,       6490} : Finset ℕ) →     ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m

theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H3_R1_H2_R1.H1 := by
  intro n _ hn hr hex
  have h : n = 10 ∨ n = 91 ∨ n = 172 ∨ n = 253 := by omega
  rcases h with rfl | rfl | rfl | rfl <;> exact (hex (by decide +kernel)).elim
