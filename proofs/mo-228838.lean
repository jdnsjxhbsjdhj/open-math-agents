import OMAStatements.S_mo_228838

open OMA.S_mo_228838

theorem OMA.solution : type_of% @OMA.S_mo_228838.main := by
  rintro ⟨x,y⟩
  refine ⟨?_,?_,?_,?_,?_,?_,?_⟩
  · simp [a,ai]
  · simp [a,ai]
  · simp [b,bi]
  · simp [b,bi]
  · ext <;> simp [a,b] <;> ring
  · ext <;> simp [a,b] <;> ring
  · rintro ⟨u,v⟩
    simp [pairing,a,b] <;> constructor <;> ring
