import OMAReductions.R_mo_446506_R1
import Mathlib.NumberTheory.SumTwoSquares

/- Credit: @bigdegenenergy. -/

theorem OMA.solution : OMA.R_mo_446506_R1.H1 := by
  intro a hp
  letI : Fact (Nat.Prime (4 * a + 1)) := ⟨hp⟩
  have hmod : (4 * a + 1) % 4 ≠ 3 := by omega
  obtain ⟨u, v, huv⟩ := Nat.Prime.sq_add_sq hmod
  refine ⟨2 * u, 2 * v, ?_⟩
  calc
    16 * a + 5 = 4 * (4 * a + 1) + 1 := by ring
    _ = 4 * (u ^ 2 + v ^ 2) + 1 := by rw [huv]
    _ = (2 * u) ^ 2 + (2 * v) ^ 2 + 1 := by ring
