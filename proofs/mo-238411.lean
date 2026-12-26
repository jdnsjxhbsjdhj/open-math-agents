import OMAStatements.S_mo_238411

open OMA.S_mo_238411

theorem OMA.solution : type_of% @OMA.S_mo_238411.main := by
  intro p hp h5
  dsimp only
  have h2 : p % 2 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with he | he <;> omega
  have h3 : p % 3 ≠ 0 := by
    intro h
    rcases (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero h) with he | he <;> omega
  have hr : p % 12 = 1 ∨ p % 12 = 5 ∨ p % 12 = 7 ∨ p % 12 = 11 := by
    omega
  have mass (a b c : ℕ) (h : 4 * a + 6 * b + 12 * c = p - 1) :
      (a : ℚ) / 6 + (b : ℚ) / 4 + (c : ℚ) / 2 = ((p - 1 : ℕ) : ℚ) / 24 := by
    have hq : 4 * (a : ℚ) + 6 * (b : ℚ) + 12 * (c : ℚ) =
        ((p - 1 : ℕ) : ℚ) := by exact_mod_cast h
    linarith
  rcases hr with hr | hr | hr | hr <;>
    have hm3 : p % 3 = (p % 12) % 3 := by omega
  all_goals have hm4 : p % 4 = (p % 12) % 4 := by omega
  all_goals
    simp only [hm3, hm4, hr, Nat.reduceMod, Nat.reduceEqDiff, eq_self, if_true, if_false]
    refine ⟨by omega, Nat.dvd_of_mod_eq_zero (by omega), by omega, mass _ _ _ (by omega)⟩
