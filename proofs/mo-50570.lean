import OMAStatements.S_mo_50570

open OMA.S_mo_50570

theorem OMA.solution : type_of% @OMA.S_mo_50570.main := by
  intro G X _ _ _ _ _ D Q hd hs ho
  constructor
  · intro h x
    obtain ⟨_, hq, g, rfl⟩ := h.exists_mem_open (ho x) ⟨_, 1, rfl⟩
    exact ⟨g, hq⟩
  · intro hit
    apply dense_iff_inter_open.mpr
    rintro U hu ⟨x, hx⟩
    obtain ⟨g, hg⟩ := hit x
    have hc : Continuous (fun k : G => k • (g • x)) := continuous_id.smul continuous_const
    obtain ⟨k, hk, hu'⟩ := hd.exists_mem_open (hu.preimage hc)
      ⟨g⁻¹, by simpa using hx⟩
    exact ⟨_, hu', hs k hk _ hg⟩
