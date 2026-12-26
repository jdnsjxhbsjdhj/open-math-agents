import OMAStatements.S_mo_355315

/-!
Source: https://mathoverflow.net/questions/355315
Credit: @Kay0k1

Group type symmetric pairs over any group, including p-adic matrix groups: swap fixes the diagonal and the ratio parametrizes right diagonal orbits bijectively. No irreducibility classification.
-/

theorem OMA.solution : type_of% @OMA.S_mo_355315.main := by
  intro G _
  refine ⟨?_, ?_, ?_⟩
  · rintro ⟨a,b⟩
    simp [Prod.ext_iff, eq_comm]
  · intro g
    exact ⟨(g,1), by simp⟩
  · intro a b c d
    constructor
    · intro h
      refine ⟨b⁻¹ * d, ?_, by group⟩
      rw [← mul_assoc, h]
      group
    · rintro ⟨k,rfl,rfl⟩
      group
