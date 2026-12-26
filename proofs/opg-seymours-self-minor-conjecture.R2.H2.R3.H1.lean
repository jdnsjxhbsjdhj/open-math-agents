import OMAReductions.R_opg_seymours_self_minor_conjecture_R2_H2_R3

-- Credit: @openai1226
-- Shortening: @abbiy-bemo
-- Reserve branch zero. Every edge can be routed between the two corresponding
-- positive-index branches, and a vertex in branch zero witnesses properness.
theorem OMA.solution : OMA.R_opg_seymours_self_minor_conjecture_R2_H2_R3.H1 := by
  rintro V _ G ⟨C, c, d, l⟩
  obtain ⟨e, h⟩ := Countable.exists_injective_nat V
  obtain ⟨w, p⟩ := (c 0).nonempty.some
  exact ⟨fun v => C (e v + 1), ⟨fun _ => c _, fun u v q => d fun r => q (h (by omega)),
    fun u v a => l _ _ fun r => a.ne (h (by omega))⟩,
    .inl ⟨w, fun v => Set.disjoint_left.mp (d (by omega : 0 ≠ e v + 1)) p⟩⟩
