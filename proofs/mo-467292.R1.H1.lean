import OMAReductions.R_mo_467292_R1

-- Credit: @bigdegenenergy

theorem OMA.solution : OMA.R_mo_467292_R1.H1 := by
  intro A B hA hB hdis X hXA hXB
  have hxA := (A.mem_normalizer_iff X).2 hXA
  have hxB := (B.mem_normalizer_iff X).2 hXB
  rw [hA.self_normalizing] at hxA
  rw [hB.self_normalizing] at hxB
  simpa [hdis.eq_bot] using
    (show X ∈ A.toSubmodule ⊓ B.toSubmodule from ⟨hxA, hxB⟩)
