import OMAStatements.S_mo_512375

open OMA.S_mo_512375

theorem OMA.solution : type_of% @OMA.S_mo_512375.main := by
  intro C D q models iso cover inv one two a b c
  simp only [Finset.mem_filter, one, two]
  constructor
  · rintro ⟨d, ⟨_, h, k⟩, e⟩
    obtain ⟨u,v⟩ := inv c d e
    have ha : D.a d = a := by omega
    rw [ha] at k
    omega
  · rintro ⟨ha,hb⟩
    obtain ⟨d,hd,e⟩ := cover c
    obtain ⟨u,v⟩ := inv c d e
    exact ⟨d, ⟨hd, by rw [← u, ha], by rw [← u, ← v, ha, hb]⟩, e⟩
