import OMAStatements.S_mo_436951

open OMA.S_mo_436951

theorem OMA.solution : type_of% @OMA.S_mo_436951.main := by
  intro C u X s t h
  rintro ⟨d, hu, hs, ht⟩
  have e := ht X X
  rw [h, hs, hu] at e
  by_cases hx : d X ≤ 1
  · nlinarith
  · have h2 : 2 ≤ d X := by omega
    nlinarith
