import OMAReductions.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3_H2_R1

-- Step Erdos349.erdos_349.variants.floor_3_halves_even.R3.H2.R1.H1
-- Credit: @TurtlesMaster1

theorem OMA.solution : OMA.R_Erdos349_erdos_349_variants_floor_3_halves_even_R3_H2_R1.H1 := by
  intro N hN
  refine ⟨305, by omega, 1, ?_⟩
  decide +kernel
-- recheck after GitHub tree infra fault
