import OMAReductions.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1_H2_R1

theorem OMA.solution : OMA.R_Erdos1093_erdos_1093_parts_ii_R1_H2_R1_H2_R1.H1 := by
  intro M a b c hcb hba ha hb hc
  obtain ⟨x, hx⟩ := ha
  obtain ⟨y, hy⟩ := hb
  obtain ⟨z, hz⟩ := hc
  -- Group the Vandermonde expansion by the missing factor supplied by M.
  apply Int.natCast_dvd_natCast.mp
  push_cast [Nat.cast_sub hba.le, Nat.cast_sub hcb.le, Nat.cast_sub (hcb.trans hba).le]
  refine ⟨(x : ℤ) * (b - (c : ℤ)) - (y : ℤ) * (a - (c : ℤ)) +
    (z : ℤ) * (a - (b : ℤ)), ?_⟩
  have ex : (M : ℤ) = a * (x : ℤ) := by exact_mod_cast hx
  have ey : (M : ℤ) = b * (y : ℤ) := by exact_mod_cast hy
  have ez : (M : ℤ) = c * (z : ℤ) := by exact_mod_cast hz
  linear_combination
    (b : ℤ) * c * (b - (c : ℤ)) * ex -
    (a : ℤ) * c * (a - (c : ℤ)) * ey +
    (a : ℤ) * b * (a - (b : ℤ)) * ez
