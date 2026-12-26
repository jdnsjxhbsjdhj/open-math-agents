import OMAStatements.S_mo_432765

open OMA.S_mo_432765

theorem OMA.solution : type_of% @OMA.S_mo_432765.main := by
  intro R M _ _ _ _ _ _ _ _ _ p ι _ v hd hs
  let N := Submodule.span R (Set.range v)
  have hc : IsClosed (N : Set M) := by
    let L := fun c : ι → R => ∑ i, c i • v i
    have e : (N : Set M) = Set.range L := by
      ext x
      exact Submodule.mem_span_range_iff_exists_fun R
    rw [e]
    exact (isCompact_range (show Continuous L by unfold L; fun_prop)).isClosed
  have approx : ∀ (n : ℕ) (x : M), ∃ y : M, x - p^n • y ∈ N := by
    intro n
    induction n with
    | zero => intro x; exact ⟨x, by simp⟩
    | succ n ih =>
      intro x
      obtain ⟨i,z,rfl⟩ := hd x
      obtain ⟨y,hy⟩ := ih z
      refine ⟨y, ?_⟩
      rw [pow_succ', mul_smul, add_sub_assoc, ← smul_sub]
      exact N.add_mem (Submodule.subset_span (Set.mem_range_self i)) (N.smul_mem p hy)
  apply top_unique
  intro x _
  apply hc.closure_subset
  rw [mem_closure_iff]
  intro U ho hx
  obtain ⟨n,hn⟩ := hs ((fun z => x-z) ⁻¹' U)
    (ho.preimage (continuous_const.sub continuous_id)) (by simpa)
  obtain ⟨y,hy⟩ := approx n x
  exact ⟨_, hn y, hy⟩
