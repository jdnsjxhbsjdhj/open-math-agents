import OMAReductions.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1

-- Step CollatzConjecture.collatz_conjecture.R1.H1.R2.H2.R2.H1.R1.H1
-- Credit: @TurtlesMaster1

open Function CollatzConjecture

private lemma filt_c1 :
    ∀ x ∈ ([31, 91, 103, 127, 283, 415, 511, 559, 583, 667, 679, 703,
      751, 763, 799, 859, 871, 1051, 1135, 1183, 1255, 1279, 1327, 1351,
      1447, 1471, 1519, 1531, 1567, 1627, 1639, 1663, 1819, 1951, 2047, 2095,
      2119, 2203, 2215, 2239, 2287, 2299, 2335, 2395, 2407, 2587, 2671, 2719,
      2791, 2815, 2863, 2887, 2983, 3007, 3055, 3067, 3103, 3163, 3175, 3199,
      3355, 3487, 3583, 3631, 3655, 3739, 3751, 3775, 3823, 3835, 3871, 3931,
      3943, 4123, 4207, 4255, 4327, 4351, 4399, 4423, 4519, 4543, 4591, 4603] : List ℕ),
      300 < x ∨ x = 31 ∨ x = 91 ∨ x = 103 ∨ x = 127 ∨ x = 283 := by decide +kernel

theorem OMA.solution : OMA.R_CollatzConjecture_collatz_conjecture_R1_H1_R2_H2_R2_H1_R1.H1 := by
  intro n hle hmem
  rw [Nat.mod_eq_of_lt (by omega : n < 4608)] at hmem
  rcases filt_c1 n hmem with hgt | rfl | rfl | rfl | rfl | rfl
  · omega
  · exact Or.inr ⟨1, 106, 0, by omega, by omega, by omega, by decide +kernel⟩
  · exact Or.inr ⟨1, 92, 0, by omega, by omega, by omega, by decide +kernel⟩
  · exact Or.inr ⟨1, 87, 0, by omega, by omega, by omega, by decide +kernel⟩
  · exact Or.inr ⟨1, 46, 0, by omega, by omega, by omega, by decide +kernel⟩
  · exact Or.inr ⟨1, 60, 0, by omega, by omega, by omega, by decide +kernel⟩
