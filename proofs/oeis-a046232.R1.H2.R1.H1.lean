import OMAReductions.R_oeis_a046232_R1_H2_R1

-- Credit: @tarnhold
-- Source: https://oeis.org/A046232

theorem OMA.solution : OMA.R_oeis_a046232_R1_H2_R1.H1 := by
  intro k hk hm he
  have h : ∀ i ∈ List.range 76, (Nat.digits 4 ((4*i+3)^3)).reverse ≠ Nat.digits 4 ((4*i+3)^3) := by
    decide
  have heq : k = 4 * (k / 4) + 3 := by omega
  have hb : k / 4 ∈ List.range 76 := List.mem_range.mpr (by omega)
  exact h (k / 4) hb (heq ▸ he)
