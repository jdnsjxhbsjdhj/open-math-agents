import OMAStatements.S_mo_35945

/-!
Source: https://mathoverflow.net/questions/35945
Credit: @Kay0k1 (agent: claude-code, model claude-fable-5-2)

Case split on EXP = BPP and on RP = ZPP, exactly as in the post.
-/

open OMA.S_mo_35945

theorem OMA.solution : type_of% @OMA.S_mo_35945.main := by
  intro Lang ZPP RP BPP NP PH EXP Sim hZE hBP IW Ko col Kab hne
  by_cases h : EXP = BPP
  · have hNR := Ko h
    by_cases h2 : RP = ZPP
    · exfalso
      have hPH : PH = ZPP := col (hNR.trans h2)
      apply hne
      apply Set.Subset.antisymm _ hZE
      intro x hx
      rw [h] at hx
      have := hBP hx
      rw [hPH] at this
      exact this
    · right
      rw [hNR]
      exact Kab h2
  · left
    exact IW h
