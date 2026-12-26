import OMAReductions.R_bb6_integer_map_96_R1

open OMA.S_bb6_integer_map_96 in
theorem OMA.solution : OMA.R_bb6_integer_map_96_R1.H1 := by
  intro c hc a b d i j
  have h b L I R :
      (·.bind step)^[4 * b + 5]
        (some ⟨.A, (List.replicate b [.s0, .s1]).flatten ++ .s1 :: .s1 :: .s1 :: L ++ I, .s1, R⟩) =
        some ⟨.A, (List.replicate (b + 2) [.s0, .s1]).flatten ++ L ++ I, R.headD .s0, R.tail⟩ := by
    induction b generalizing R
    rfl
    next _ ih =>
      rw [Function.iterate_succ', Function.iterate_succ']
      exact congrArg (·.bind step)^[2] (ih _)
  rw [hc, hc]
  exact ⟨_, by omega, h b _ _ _⟩
