import OMAStatements.S_mo_110169
open OMA.S_mo_110169
theorem OMA.solution : type_of% @OMA.S_mo_110169.main := by
  intro n c _ _
  have h : coneFaces n c = shape n c := by
    ext
    simp only [coneFaces, shape, level, dist₁, abs_eq_max_neg, Set.mem_setOf_eq]
    omega
  exact ⟨h, h ▸ rfl⟩
