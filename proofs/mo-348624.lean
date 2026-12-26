import OMAStatements.S_mo_348624

open OMA.S_mo_348624

theorem OMA.solution : type_of% @OMA.S_mo_348624.main := by
  intro d c χ rr
  constructor
  · intro hc
    subst c
    have h := rr 1
    norm_num at h
    have hd : d = 6 * (χ 1 - 3) := by linarith
    refine ⟨χ 1 - 3, hd, ?_⟩
    intro m
    have hm := rr m
    rw [hd] at hm
    linarith
  · rintro ⟨k, hd, hk⟩
    have h := rr 1
    rw [hk, hd] at h
    linarith
