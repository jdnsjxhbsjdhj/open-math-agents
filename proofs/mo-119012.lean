import OMAStatements.S_mo_119012

/- Conditional Moore associator detection in additive stable mapping groups. Three exact cofiber segments keep a sphere class nonzero after bottom inclusion and two quotient pullbacks, even with either sign. The stable stem input, splitting and identification with the actual associator are hypotheses or outside this lemma. -/
open OMA.S_mo_119012

theorem OMA.solution : type_of% @OMA.S_mo_119012.main := by
  intro A B C D _ _ _ _ i q r hi hq hr hb hc α ha l t e eq
  subst t
  have z : r (q (i α)) = 0 := by
    rcases e with e | e <;> exact e.symm.trans (sub_self _)
  obtain ⟨c,h⟩ := (hr _).mp z
  obtain ⟨b,g⟩ := (hq _).mp (h.trans (hc c))
  exact ha ((hi _).mp (g.trans (hb b)))
