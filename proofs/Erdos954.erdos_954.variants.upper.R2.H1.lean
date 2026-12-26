import OMAReductions.R_Erdos954_erdos_954_variants_upper_R2
import Mathlib

/-
Use the integer estimate with j = m + 1. After multiplying the goal by
this positive j, it suffices to compare j + 1 and j * (1 + ε).
-/
theorem OMA.solution : OMA.R_Erdos954_erdos_954_variants_upper_R2.H1 := by
  intro h ε hε
  obtain ⟨m, hm⟩ := exists_nat_one_div_lt hε
  filter_upwards [h (m + 1) (Nat.succ_pos m)] with x hx
  have hp : (0 : ℝ) < m + 1 := by positivity
  refine le_of_mul_le_mul_left ?_ hp
  calc
    _ ≤ ((m : ℝ) + 1 + 1) * x := by exact_mod_cast hx
    _ ≤ _ := by
      rw [← mul_assoc]
      gcongr
      linarith [(div_lt_iff₀ hp).mp hm]
