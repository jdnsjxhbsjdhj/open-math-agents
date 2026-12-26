import OMAStatements.S_mo_474374

open OMA.S_mo_474374

theorem OMA.solution : type_of% @OMA.S_mo_474374.main := by
  intro I A B C _ _ _ d e hd R hex hrel
  choose x hx using hex
  refine ⟨x, hx, ?_⟩
  intro y hy
  choose a ha using fun i => hrel i (x i) (y i) (hx i).2 (hy i)
  refine ⟨?_, a, funext ha⟩
  intro i
  have h := congrArg (e i) (ha i)
  rw [map_sub, (hx i).1, hd, zero_sub, neg_eq_zero] at h
  exact h
