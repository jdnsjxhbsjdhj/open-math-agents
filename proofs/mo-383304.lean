import OMAStatements.S_mo_383304

theorem OMA.solution : type_of% @OMA.S_mo_383304.main := by
  intro G _ _ _
  have key (a : ℕ → ℕ → G) : Filter.Tendsto a .atTop (nhds 0) ↔
      ∀ m, ∃ N, ∀ n, N ≤ n → a n m = 0 := by
    simp [tendsto_pi_nhds, nhds_discrete]
  choose N hN using fun a : OMA.S_mo_383304.nullSequences G => (key a.1).1 a.2
  classical
  exact ⟨
    { toFun a m := .onFinset (.range (N a m)) (fun n => a.1 n m) fun n hn =>
        Finset.mem_range.2 (not_le.1 fun h => hn (hN a m n h))
      invFun f := ⟨fun n m => f m n, (key _).2 fun m =>
        ⟨(f m).support.sup id + 1, fun n hn => by
          by_contra h
          have := Finset.le_sup (f := id) (Finsupp.mem_support_iff.2 h)
          simp at this; omega⟩⟩
      left_inv a := by ext n m; simp
      right_inv f := by ext m n; simp
      map_add' a b := by ext m n; simp }⟩
