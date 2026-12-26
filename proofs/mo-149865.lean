import OMAStatements.S_mo_149865

/-!
Source: https://mathoverflow.net/questions/149865
Credit: @Kay0k1

Part 2: centralizer inclusion reverses holonomy inclusion for double-centralizer closed holonomy sets. No flow existence or uniqueness claim.
-/

open OMA.S_mo_149865

theorem OMA.solution : type_of% @OMA.S_mo_149865.main := by
  intro G _ H K C h k
  constructor
  · intro e
    rw [← k, ← h]
    exact fun _ hx y hy => hx y (e hy)
  · exact fun e _ hx y hy => hx y (e hy)
