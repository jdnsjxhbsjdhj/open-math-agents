import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2_H2_R1

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R2_H2_R1.H1 := by
  intro x y h
  unfold Int.fract
  push_cast
  linarith
