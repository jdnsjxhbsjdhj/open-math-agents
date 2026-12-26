import OMAStatements.S_mo_474414

/-!
Source: https://mathoverflow.net/questions/474414
Credit: @Kay0k1
-/

open OMA.S_mo_474414

theorem OMA.solution : type_of% @OMA.S_mo_474414.main := fun A B C _ _ _ d e chain hb hc =>
  ⟨fun ⟨z, _, hn, a, ha⟩ => ⟨a, ⟨z, ha⟩, fun t ht => hn ⟨t, (hb (by simpa [ha, sub_eq_zero] using ht)).symm⟩⟩,
   fun ⟨a, ⟨b, ha⟩, hn⟩ => ⟨b, hc (by simpa [ha] using chain a), fun ⟨t, h⟩ => hn t (by simp [ha, ← h]), a, ha⟩⟩
