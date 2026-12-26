import OMAStatements.S_mo_321017

-- Zero load on the half line x < 0 in dimension one: the 1 x 1 adjugate is 1, so the unit normal would vanish.
open EuclideanSpace in
theorem OMA.disproof : ¬ (type_of% @OMA.S_mo_321017.main) := fun h => by
  have ⟨_, _, _, l⟩ := h 1 one_pos {x | x 0 < 0} (isOpen_lt (by fun_prop) (by fun_prop))
    ⟨-.single 0 1, by simp⟩ (convex_halfSpace_lt ⟨by simp, by simp⟩ _) (fun _ => .single 0 1)
    (fun x k => ⟨by simp, proj 0, by fun_prop,
      frontier_lt_subset_eq (by fun_prop) (by fun_prop) k, by simp, 1, by simp,
      by rw [ContinuousLinearMap.fderiv]; simp [inner_single_left]⟩)
    0 contDiffOn_const (by simp) (by simp) (by simp)
  simpa using congrFun (l _ (nonempty_frontier_iff.2 ⟨⟨-.single 0 1, by simp⟩,
    fun h => by simpa using h.ge (Set.mem_univ 0)⟩).choose_spec) 0
