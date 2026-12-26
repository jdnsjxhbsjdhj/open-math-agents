import OMAReductions.R_oeis_a267861_R1_H2_R1
import Mathlib

-- Credit: @chaselario
-- If both unit-weight slots vanish, take the first nonzero weighted
-- slot and split its coefficient using only the vacant earlier slots:
-- 2 = 1+1, 3 = 1+2, 4 = 1+3, and 6 = 1+2+3.
theorem OMA.solution : OMA.R_oeis_a267861_R1_H2_R1.H2 := by
  rintro n hn ⟨u, v, w, x, y, z, rfl⟩
  dsimp only at hn ⊢
  by_cases hu : u = 0
  · subst u
    by_cases hv : v = 0
    · subst v
      by_cases hw : w = 0
      · subst w
        by_cases hx : x = 0
        · subst x
          by_cases hy : y = 0
          · subst y
            have hz : z ≠ 0 := by
              rintro rfl
              norm_num at hn
            exact ⟨0, z, z, z, 0, 0, by omega, by omega, by ring⟩
          exact ⟨0, y, 0, y, 0, z, by omega, by omega, by ring⟩
        exact ⟨0, x, x, 0, y, z, by omega, by omega, by ring⟩
      exact ⟨w, w, 0, x, y, z, le_rfl, by omega, by ring⟩
    exact ⟨0, v, w, x, y, z, by omega, by omega, rfl⟩
  rcases le_total u v with h | h
  · exact ⟨u, v, w, x, y, z, h, (by omega), rfl⟩
  · exact ⟨v, u, w, x, y, z, h, by omega, by ring⟩
