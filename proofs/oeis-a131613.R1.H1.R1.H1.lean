import OMAReductions.R_oeis_a131613_R1_H1_R1

-- The last 3 decimal digits repeat every 100 exponents.
theorem OMA.solution : OMA.R_oeis_a131613_R1_H1_R1.H1 := by
  intro k lower _ classes
  have cycle : Function.Periodic (fun j : ℕ => 3 ^ j % 1000) 100 := by
    intro j
    dsimp
    rw [pow_add, Nat.mul_mod, show 3 ^ 100 % 1000 = 1 by decide]
    simp
  let hit (x : ℕ) := 9 = x % 10 ∨ 9 = x / 10 % 10 ∨ 9 = x / 100 % 10
  have tail : hit (3 ^ k % 1000) := by
    rw [← cycle.map_mod_nat k]
    generalize k % 100 = r at classes ⊢
    revert r
    decide +kernel
  have size := Nat.pow_le_pow_right (by decide : 0 < 3) (show 7 ≤ k by omega)
  generalize 3 ^ k = x at tail size ⊢
  dsimp [hit] at tail
  iterate 3 rw [Nat.digits_def' (by decide) (by omega)]
  simp only [List.mem_cons]
  omega
