import OMAStatements.S_mo_258071

open OMA.S_mo_258071

theorem OMA.solution : type_of% @OMA.S_mo_258071.main := by
  intro k
  constructor
  · intro h
    have e := h (fun x => x.1 ^ k) (by
      intro z x
      simp [mul_pow]) (1, 0)
    rcases Nat.even_or_odd k with hk | hk
    · exact hk
    · simp [hk.neg_one_pow] at e
      norm_num at e
  · intro hk P h x
    simpa [hk.neg_one_pow] using h (-1) x
