import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H3_R1_H1_R1_H2_R1

-- Step SnakeInBox.snake_small_dimensions.R1.H3.R1.H1.R1.H2.R1.H2: hypothesis H2 of reduction SnakeInBox.snake_small_dimensions.R1.H3.R1.H1.R1.H2.R1
-- Credit: @huurou
-- H2 := ∀ u v : ℕ, 300 < u → u ≤ 50 → v ≤ 50 → u + v ≥ 98 →     ¬ ∃ s a b : Finset (Fin 7),       ∃ leftWalk : (Hypercube 7).Walk s a,       ∃ rightWalk : (Hypercube 7).Walk s b,         leftWalk.IsPath ∧ leftWalk.toSubgraph.IsInduced ∧         rightWalk.IsPath ∧ rightWalk.toSubgraph.IsInduced ∧         leftWalk.length = u ∧ rightWalk.length = v ∧         (∀ x ∈ leftWalk.support, x ∈ rightWalk.support → x = s)

theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H3_R1_H1_R1_H2_R1.H2 := by
  intro u v huLower huUpper
  omega

