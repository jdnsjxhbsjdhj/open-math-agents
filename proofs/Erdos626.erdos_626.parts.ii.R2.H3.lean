import OMAReductions.R_Erdos626_erdos_626_parts_ii_R2

/-! Every natural number is even or odd, so the odd and even cases together cover all `m`. -/

theorem OMA.solution : OMA.R_Erdos626_erdos_626_parts_ii_R2.H3 := by
  intro h1 h2 m
  exact (Nat.even_or_odd m).elim (h2 m) (h1 m)
