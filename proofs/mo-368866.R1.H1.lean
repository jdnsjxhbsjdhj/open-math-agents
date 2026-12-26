import OMAReductions.R_mo_368866_R1

-- Credit: @vavo

theorem OMA.solution : OMA.R_mo_368866_R1.H1 := by
  intro x y z hz hy eq
  rcases hy with h | h
  · have zero := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by decide : 0 < 3) (by omega : 3 ≤ z))
    rw [← eq, Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y, h] at zero
    have bad : ∀ r : Fin 3, (r.val ^ 2 % 3 + 1 ^ 3 % 3) % 3 ≠ 0 := by decide
    exact bad ⟨x % 3, by omega⟩ zero
  · have zero := Nat.mod_eq_zero_of_dvd (Nat.dvd_factorial (by decide : 0 < 4) (by omega : 4 ≤ z))
    rw [← eq, Nat.add_mod, Nat.pow_mod x, Nat.pow_mod y, h] at zero
    have bad : ∀ r : Fin 4, (r.val ^ 2 % 4 + 1 ^ 3 % 4) % 4 ≠ 0 := by decide
    exact bad ⟨x % 4, by omega⟩ zero
