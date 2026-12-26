import OMAStatements.S_mo_313838

open OMA.S_mo_313838 Set Filter Topology in
theorem OMA.solution : type_of% @OMA.S_mo_313838.main := by
  let t (n : ℕ) : ℝ := 1 / (n + 1)
  have T := tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)
  have E : comb = Icc 0 1 ×ˢ ({0} : Set ℝ) ∪ insert 0 (range t) ×ˢ Icc 0 1 := by
    ext
    simp [comb, t]
    aesop
  refine ⟨E ▸ (isCompact_Icc.prod isCompact_singleton).union (T.isCompact_insert_range.prod
    isCompact_Icc), ?_, ?H, ⟨fun e => ?H fun U u => ?_⟩⟩
  · have I := ((convex_Icc (0 : ℝ) 1).isPathConnected ⟨0, by simp⟩).joinedIn 0 (by simp)
    refine E ▸ ⟨0, by simp, ?_⟩
    rintro p (⟨a, b⟩ | ⟨a, b⟩)
    · exact ((I _ a).prod (b ▸ .refl rfl)).mono subset_union_left
    · refine (((I _ ?_).prod (.refl (by exact rfl))).mono subset_union_left).trans
        (((JoinedIn.refl a).prod (I _ b)).mono subset_union_right)
      rcases a with h | ⟨n, h⟩
      · simp [h]
      · exact h ▸ unitInterval.div_mem zero_le_one (by positivity) (by simp)
  · intro h
    have ⟨V, v, s, c⟩ :=
      h {p | p.1.2 ≠ 0} ((isOpen_ne_fun (by fun_prop) continuous_const).mem_nhds one_ne_zero)
    have ⟨n, k⟩ := ((tendsto_subtype_rng (f := fun n => ⟨(t n, 1), by simp [E]⟩)
      (x := basePt)).2 (T.prodMk_nhds tendsto_const_nhds) |>.eventually_mem v).exists
    have ⟨r, w, i, j⟩ := (((countable_range t).insert 0).dense_compl ℝ).exists_between
      (Nat.one_div_pos_of_nat (n := n))
    obtain ⟨⟨_, p⟩, q, rfl⟩ := c.2.intermediate_value (f := fun p => p.1.1)
      (mem_of_mem_nhds v) k (by fun_prop) ⟨i.le, j.le⟩
    exact Or.elim (E ▸ p) (s q ·.2) (w ·.1)
  · have := (convex_Icc (0 : ℝ) 1).locallyPathConnectedSpace
    have := e.locallyConnectedSpace
    exact ((LocallyConnectedSpace.open_connected_basis _).mem_iff.1 u).imp
      fun V ⟨⟨o, m, c⟩, s⟩ => ⟨o.mem_nhds m, s, c⟩
