import OMAStatements.S_mo_81302

open OMA.S_mo_81302 in
theorem OMA.solution : type_of% @OMA.S_mo_81302.main := by
  have hdatum : ∀ r t m, LocalDatum r t m ↔ m = datum t := by
    intro r t m
    constructor
    · rcases m with ⟨m1, m2⟩
      intro h
      have h1 := h (0, if t then 1 else 0)
      have h2 := h (-m1, -m2)
      cases r <;> cases t <;>
        simp [topIdeal, regular, pair, horiz, vert, datum] at h1 h2 ⊢ <;>
        omega
    · rintro rfl ⟨a1, a2⟩
      cases r <;> cases t <;>
        simp [topIdeal, regular, pair, horiz, vert, datum] <;>
        omega
  refine ⟨hdatum, ⟨by omega, rfl⟩, ?_⟩
  intro m m' u hm hm' hu
  rw [(hdatum true true m).mp hm, (hdatum true false m').mp hm']
  rcases hu with ⟨_, hu2⟩
  simp [datum, pair, hu2]
