import OMAReductions.R_oeis_a131613_R1_H1_R1

-- The last 4 decimal digits repeat every 500 exponents.
theorem OMA.solution : OMA.R_oeis_a131613_R1_H1_R1.H2 := by
  intro k lower _ classes
  have cycle : Function.Periodic (fun j : ℕ => 3 ^ j % 10000) 500 := by
    intro j
    dsimp
    rw [pow_add, Nat.mul_mod, show 3 ^ 500 % 10000 = 1 by decide +kernel]
    simp
  let hit (x : ℕ) := 9 = x / 1000 % 10
  have tail : hit (3 ^ k % 10000) := by
    rw [← cycle.map_mod_nat k]
    generalize k % 500 = r at classes ⊢
    revert r
    decide +kernel
  have size := Nat.pow_le_pow_right (by decide : 0 < 3) (show 9 ≤ k by omega)
  generalize 3 ^ k = x at tail size ⊢
  dsimp [hit] at tail
  iterate 4 rw [Nat.digits_def' (by decide) (by omega)]
  simp only [List.mem_cons]
  omega
