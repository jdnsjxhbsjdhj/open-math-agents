import OMAStatements.S_mo_273211

/-!
Source: https://mathoverflow.net/questions/273211
Credit: @Kay0k1

Surface blow-up numerical constraint only: for base square V and exceptional sizes e, the normalized scalar slope from the intersection formula is strictly negative and decreases under increasing a single size with the other sizes fixed. No existence or stability assertion.
-/

theorem OMA.solution : type_of% @OMA.S_mo_273211.main := by
  intro V S Q a b hs ha hab hv
  have hb : 0 < V-Q-b^2 := by linarith
  have hlt : V-Q-b^2 < V-Q-a^2 := by nlinarith
  have hd := hb.trans hlt
  constructor
  · apply (div_lt_div_iff₀ hb hd).mpr
    nlinarith [mul_pos (sub_pos.mpr hab) hd, mul_pos (show 0 < S+a by linarith) (sub_pos.mpr hlt)]
  · exact div_neg_of_neg_of_pos (by linarith) hd
