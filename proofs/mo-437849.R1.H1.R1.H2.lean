import OMAReductions.R_mo_437849_R1_H1_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_437849_R1_H1_R1.H2 := by
  intro k hk r hr hedge
  obtain ⟨s, hs⟩ : ∃ s, 3 * k ^ 2 + 3 * k + 1 = r + s := ⟨_, (Nat.add_sub_cancel' hr).symm⟩
  refine ⟨1, s, le_refl 1, hk, ?_, ?_⟩
  · rw [hs] at hedge
    exact (Nat.lt_of_add_lt_add_left hedge).le
  refine ⟨3 * (k : ℤ), ?_⟩
  have hs' : (3 * (k : ℤ) ^ 2 + 3 * k + 1) = r + s := by exact_mod_cast hs
  push_cast
  linear_combination (-1 : ℤ) * hs'
