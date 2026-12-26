import OMAReductions.R_oeis_a365368_R1_H1_R1_H2_R1_H2_R1

-- Step oeis-a365368.R1.H1.R1.H2.R1.H2.R1.H1: hypothesis H1 of reduction oeis-a365368.R1.H1.R1.H2.R1.H2.R1
-- Credit: @wholien
-- H1 := ∀ n : ℕ, 1 ≤ n → n ≤ 301 → n % 81 = 8 →     n % 6561 ∉ ({89, 170, 251, 332, 413, 575, 737, 818,       899, 980, 1061, 1142, 1304, 1466, 1547, 1628,       1709, 1790, 1952, 2033, 2114, 2276, 2357, 2438,       2519, 2600, 2681, 2762, 2843, 3005, 3086, 3167,       3248, 3491, 3653, 3734, 3815, 3896, 3977, 4058,       4139, 4220, 4301, 4382, 4463, 4544, 4625, 4706,       4787, 4949, 5192, 5273, 5354, 5435, 5597, 5678,       5759, 5840, 5921, 6002, 6083, 6164, 6326, 6407,       6488} : Finset ℕ) →     ∃ k : ℕ, 1 ≤ k ∧ ∃ m : ℤ, orb n k = m ∧ (n : ℤ) < m

theorem OMA.solution : OMA.R_oeis_a365368_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro n _ hn hr hex
  have h : n = 8 ∨ n = 89 ∨ n = 170 ∨ n = 251 := by omega
  rcases h with rfl | rfl | rfl | rfl
  · exact ⟨14, by decide, 10245, by decide +kernel⟩
  all_goals exact (hex (by decide +kernel)).elim
