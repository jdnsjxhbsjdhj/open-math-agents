import OMAStatements.S_mo_20990

-- Credit: @pankajarm

open OMA.S_mo_20990

theorem OMA.solution : type_of% @OMA.S_mo_20990.main := by
  intro F _ _ _ _ n h
  obtain ⟨Φ, hΦ⟩ := h 2
  let p : PairMat 2 := (0, 0)
  let q : PairMat 2 := (1, 0)
  have heq : Φ p = Φ q :=
    hΦ.2 0 (by intro S x; simp) p q (by simp)
  obtain ⟨S, hS⟩ := (hΦ.1 p q).mp heq
  have h01 := congrArg (fun x : PairMat 2 => x.1 0 0) hS
  simpa [p, q, conjPair] using h01
